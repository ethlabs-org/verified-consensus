module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.WrapStep
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.SettledCut
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance

/-! # New block wrappers are released in their event

A node's draining duty releases its queued forwards in queue order, each carrying parts of what
the engine has seen or wrappers released just before it, so every block forward passes the
release guard; the wrapper map entry of a block is that forward's signed object. A block forward
queued in an event is drained in it (`forwards_msg_atCut`), so every wrapper a node adds to its
map in an event is released, as that object, at that event (`new_wrapper_released`). -/

public section

namespace Consensus.EpbsGoldilocks.Family

open Wire Model

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

section Engine

variable (r : (epbsSystem ep V).Run) (v : V)

/-- The object that the engine signs for a candidate, in the candidate's role. -/
noncomputable abbrev signedObj (c : Candidate (pubOf r.1).n) : Object (pubOf r.1).n :=
  .mk (.signed (r.2.ownKey v) (Wire.signRole c.1)) c.1 c.2

private theorem signedObj_forward {f : Forward (pubOf r.1).n} (hf : f.2.1 = none) :
    signedObj r v (forwardCandidate f) = wobj (r.2.ownKey v) f := by
  obtain ⟨t, m, cs⟩ := f
  obtain rfl : m = none := hf
  rw [wobj_eq]
  rfl

variable {r v}

/-- The head of the in-flight forwards leaves: released, or not a block forward. -/
private theorem WQ.pop {W0 : List (Nat × Object (pubOf r.1).n)} {L : Local ep (pubOf r.1)}
    {k : Fin (pubOf r.1).n} {R S : List (Object (pubOf r.1).n)} {f : Forward (pubOf r.1).n}
    {Fs : List (Forward (pubOf r.1).n)} (h : WQ k W0 R S (f :: Fs) L)
    (hf : f.2.1 = none → wobj k f ∈ R) : WQ k W0 R S Fs L where
  key := h.key
  seen := h.seen
  queue := h.queue
  base := h.base
  rel := h.rel
  wrap e he := (h.wrap e he).imp_right fun h => h.elim .inl fun ⟨g, hg, hgn, hge⟩ =>
    (List.mem_cons.mp hg).elim (fun e => .inl (hge ▸ e ▸ hf (e ▸ hgn)))
      fun hg => .inr ⟨g, hg, hgn, hge⟩
  ord := by
    refine fwdOrd_iff.mpr fun pre g post he hg z hz => ?_
    rcases fwdOrd_iff.mp h.ord (f :: pre) g post (by simp only [List.cons_append, he]) hg z hz with
      h1 | ⟨g', hg', hgn, rfl⟩
    · exact .inl h1
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · exact .inl (h.rel _ (hf hgn))
      · exact .inr ⟨g', hg', hgn, rfl⟩

/-- An object whose carried objects are parts of the engine log passes the release guard. -/
theorem releasable_of_inCl {S : List (Object (pubOf r.1).n)}
    {o : Object (pubOf r.1).n} (h : ∀ z ∈ o.carried, InCl S z) :
    releasable (P := protoOf (epbsFamily ep) r.1) S o = true := by
  unfold releasable
  exact List.all_eq_true.mpr fun z hz => decide_eq_true
    (let ⟨y, hy, hc⟩ := inCl_iff.mp (h z hz); List.mem_flatMap.mpr ⟨y, hy, hc⟩)

/-- What the records of an event keep of the state, the released objects, the candidates and the
forwards still in flight. The own candidates are recorded before the forwards. -/
structure FlightInv (r : (epbsSystem ep V).Run) (v : V)
    (X : Local ep (pubOf r.1) → List (Object (pubOf r.1).n) → List (Candidate (pubOf r.1).n) →
      List (Forward (pubOf r.1).n) → Prop) : Prop where
  own : ∀ {L R c C F} ds, X L R (c :: C) F →
    X (recordOwn L (signedObj r v c) ds) (R ++ [signedObj r v c]) C F
  /-- An own candidate is not released: the key lacks its role, or it fails the release guard. -/
  drop : ∀ {L R S c C F}, (∀ z ∈ L.seen, InCl S z) → X L R (c :: C) F →
    (r.2.ownKey v ∈ r.2.sel (Wire.signRole c.1) →
      releasable (P := protoOf (epbsFamily ep) r.1) S (signedObj r v c) = false) → X L R C F
  forward : ∀ {L R f F} ds, X L R [] (f :: F) → let o := signedObj r v (forwardCandidate f)
    X (recordOwn L o ds) (R ++ [o]) [] F
  dropForward : ∀ {L R f F}, X L R [] (f :: F) → X L R [] F
  gossip : ∀ {L R} ds, X L R [] [] →
    X (recordOwn L (.mk .none (.data .forwarded) L.relay) ds)
      (R ++ [.mk .none (.data .forwarded) L.relay]) [] []

variable {X : Local ep (pubOf r.1) → List (Object (pubOf r.1).n) →
  List (Candidate (pubOf r.1).n) → List (Forward (pubOf r.1).n) → Prop}
  {W0 : List (Nat × Object (pubOf r.1).n)} {R : List (Object (pubOf r.1).n)}

/-- The wrapper invariant and `X` at an engine node, with what is in flight. -/
def InFlight (r : (epbsSystem ep V).Run) (v : V) (X : Local ep (pubOf r.1) →
      List (Object (pubOf r.1).n) → List (Candidate (pubOf r.1).n) →
      List (Forward (pubOf r.1).n) → Prop) (W0 : List (Nat × Object (pubOf r.1).n))
    (nd : Model.Node (protoOf (epbsFamily ep) r.1)) (R : List (Object (pubOf r.1).n))
    (C : List (Candidate (pubOf r.1).n)) (F : List (Forward (pubOf r.1).n)) : Prop :=
  WQ (r.2.ownKey v) W0 R nd.seen F nd.st ∧ X nd.st R C F

/-- What a part `u` of an event does: it keeps the invariant with nothing in flight, and its
releases join the engine log. -/
def Lands (r : (epbsSystem ep V).Run) (v : V) (X : Local ep (pubOf r.1) →
      List (Object (pubOf r.1).n) → List (Candidate (pubOf r.1).n) →
      List (Forward (pubOf r.1).n) → Prop) (W0 : List (Nat × Object (pubOf r.1).n))
    (R : List (Object (pubOf r.1).n))
    (u : Model.Node (protoOf (epbsFamily ep) r.1) × List (Object (pubOf r.1).n)) :
    Prop :=
  InFlight r v X W0 u.1 (R ++ u.2) [] []

private theorem Lands.nil {nd : Model.Node (protoOf (epbsFamily ep) r.1)}
    (h : InFlight r v X W0 nd R [] []) : Lands r v X W0 R (nd, []) := by
  unfold Lands
  rwa [List.append_nil]

private theorem Lands.append {nd : Model.Node (protoOf (epbsFamily ep) r.1)}
    {l l' : List (Object (pubOf r.1).n)} (h : Lands r v X W0 (R ++ l) (nd, l')) :
    Lands r v X W0 R (nd, l ++ l') := by
  unfold Lands at h ⊢
  rwa [← List.append_assoc]

theorem inFlight_iff {nd : Model.Node (protoOf (epbsFamily ep) r.1)} {C F} :
    InFlight r v X W0 nd R C F ↔ WQ (r.2.ownKey v) W0 R nd.seen F nd.st ∧ X nd.st R C F := Iff.rfl

/-- **The candidates in flight are released in order**; every block forward passes the guard. -/
private theorem InFlight.release (hX : FlightInv r v X) (hsel : r.2.ownKey v ∈ r.2.sel .localDuty)
    (g : Candidate (pubOf r.1).n → Option (protoOf (epbsFamily ep) r.1).Object)
    (hg : ∀ c, g c = if r.2.ownKey v ∈ r.2.sel (Wire.signRole c.1) then some (signedObj r v c)
      else none) (C : List (Candidate (pubOf r.1).n)) (F : List (Forward (pubOf r.1).n))
    {nd : Model.Node (protoOf (epbsFamily ep) r.1)} (h : InFlight r v X W0 nd R C F) :
    Lands r v X W0 R (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
      ((C ++ F.map forwardCandidate).filterMap g)) := by
  induction C generalizing nd R with
  | nil =>
    rw [List.nil_append]
    induction F generalizing nd R with
    | nil => exact .nil h
    | cons f F ih =>
      have hr : Wire.signRole (forwardCandidate f).1 = .localDuty := by
        obtain ⟨t, _ | m, cs⟩ := f <;> rfl
      rw [List.map_cons, List.filterMap_cons, hg, hr, ite_eq_left hsel]
      dsimp only
      unfold releaseAll
      split
      · refine Lands.append (l := [signedObj r v (forwardCandidate f)]) ?_
        exact ih ⟨(h.1.record _ _).pop fun hf => List.mem_append_right _
          (List.mem_singleton.mpr (signedObj_forward r v hf).symm), hX.forward _ h.2⟩
      · rename_i hb
        refine ih ⟨h.1.pop fun hf => (hb (releasable_of_inCl fun z hz => ?_)).elim,
          hX.dropForward h.2⟩
        rw [signedObj_forward r v hf, wobj_eq] at hz
        rcases fwdOrd_iff.mp h.1.ord [] f _ rfl hf z hz with h1 | ⟨g, hg, -⟩
        exacts [h1, by cases hg]
  | cons c C ih =>
    rw [List.cons_append, List.filterMap_cons, hg]
    by_cases hs : r.2.ownKey v ∈ r.2.sel (Wire.signRole c.1)
    · rw [ite_eq_left hs]
      dsimp only
      unfold releaseAll
      split
      · exact Lands.append (l := [signedObj r v c]) (ih ⟨h.1.record _ _, hX.own _ h.2⟩)
      · rename_i hb
        exact ih ⟨h.1, hX.drop h.1.seen h.2 fun _ => Bool.eq_false_iff.mpr hb⟩
    · rw [ite_eq_right hs]
      exact ih ⟨h.1, hX.drop h.1.seen h.2 fun h => (hs h).elim⟩

/-- What the act of duty `d` puts in flight. -/
abbrev Launches (r : (epbsSystem ep V).Run) (v : V) (X : Local ep (pubOf r.1) →
      List (Object (pubOf r.1).n) → List (Candidate (pubOf r.1).n) →
      List (Forward (pubOf r.1).n) → Prop) (W0 : List (Nat × Object (pubOf r.1).n))
    (L : Local ep (pubOf r.1)) (d : Duty) : Prop :=
  ∀ R S, WQ (r.2.ownKey v) W0 R S [] L → X L R [] [] → ∃ C F,
    (act L d).2 = C ++ F.map forwardCandidate ∧ WQ (r.2.ownKey v) W0 R S F (act L d).1 ∧
      X (act L d).1 R C F

private theorem InFlight.duty (hX : FlightInv r v X) (hsel : r.2.ownKey v ∈ r.2.sel .localDuty)
    {nd : Model.Node (protoOf (epbsFamily ep) r.1)} {d : Duty} (h : InFlight r v X W0 nd R [] [])
    (hd : Launches r v X W0 nd.st d) : Lands r v X W0 R (r.2.dutyStep v nd d) := by
  rw (config := { transparency := .default }) [r.2.dutyStep_msgs]
  split
  · rename_i hs
    obtain ⟨C, F, he, hU⟩ := hd _ _ h.1 h.2
    rw (config := { transparency := .default }) [he, Model.Run.signedMsgs_eq]
    rw [ite_eq_left hs]
    exact InFlight.release hX hsel _ (fun _ => rfl) C F (nd := ⟨_, nd.seen⟩) hU
  · exact .nil h

/-- **The duties `ds`** keep the invariant if each act, at the state that the duties before it
leave, puts only candidates and forwards with the invariant in flight. -/
theorem InFlight.duties (hX : FlightInv r v X) (hsel : r.2.ownKey v ∈ r.2.sel .localDuty)
    (ds : List Duty) {nd : Model.Node (protoOf (epbsFamily ep) r.1)}
    (h : InFlight r v X W0 nd R [] []) (hd : ∀ (ds₁ : List Duty) d ds₂, ds = ds₁ ++ d :: ds₂ →
      Launches r v X W0 (r.2.runDuties v nd ds₁).1.st d) :
    Lands r v X W0 R (r.2.runDuties v nd ds) := by
  induction ds generalizing nd R with
  | nil =>
    rw (config := { transparency := .default }) [r.2.runDuties_nil]
    exact .nil h
  | cons d ds ih =>
    rw (config := { transparency := .default }) [r.2.runDuties_cons]
    refine .append (ih (InFlight.duty hX hsel h (hd [] d ds rfl)) fun ds₁ d' ds₂ he => ?_)
    · have := hd (d :: ds₁) d' ds₂ (congrArg _ he)
      rw (config := { transparency := .default }) [r.2.runDuties_cons] at this
      exact this

private theorem InFlight.gossip (hX : FlightInv r v X)
    {nd : Model.Node (protoOf (epbsFamily ep) r.1)} (t : Time) (h : InFlight r v X W0 nd R [] []) :
    Lands r v X W0 R (releaseAll (protoOf (epbsFamily ep) r.1) r.2.hash (r.2.ownKey v) nd
      (gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t)) := by
  have hc : gossipCandidates (protoOf (epbsFamily ep) r.1) nd.st t =
      if nd.st.relay.isEmpty then [] else [.mk .none (.data .forwarded) nd.st.relay] := by
    change List.map _ (if nd.st.relay.isEmpty then [] else [(_, _)]) = _
    split <;> rfl
  rw [hc]
  split
  · exact .nil h
  · unfold releaseAll
    split
    · exact ⟨h.1.record _ _, hX.gossip _ h.2⟩
    · exact .nil h

/-- **A tick** keeps the invariant. -/
theorem InFlight.tick (hX : FlightInv r v X) (hsel : r.2.ownKey v ∈ r.2.sel .localDuty)
    {nd nd₀ : Model.Node (protoOf (epbsFamily ep) r.1)} {t : Time}
    (h₀ : nd₀ = ⟨(protoOf (epbsFamily ep) r.1).clock nd.st t (mempool r.2.inbox v t), nd.seen⟩)
    (h : InFlight r v X W0 nd₀ [] [] []) (hd : ∀ (ds₁ : List Duty) d ds₂,
      (protoOf (epbsFamily ep) r.1).duties t = ds₁ ++ d :: ds₂ →
        Launches r v X W0 (r.2.runDuties v nd₀ ds₁).1.st d) :
    Lands r v X W0 [] (r.2.tick nd v t) := by
  subst h₀
  cases hw : r.1.awake v t
  · rw [r.2.tick_of_asleep nd v t hw]
    exact h
  · rw [r.2.tick_of_awake nd v t hw]
    exact .append ((h.duties hX hsel _ hd).gossip hX t)

/-- **A delivery** keeps the invariant. -/
theorem InFlight.deliver (hX : FlightInv r v X) (hsel : r.2.ownKey v ∈ r.2.sel .localDuty)
    {nd nd₀ : Model.Node (protoOf (epbsFamily ep) r.1)}
    {o : (protoOf (epbsFamily ep) r.1).Object} {t : Time} (h₀ : nd₀ =
      ⟨(protoOf (epbsFamily ep) r.1).process nd.st o (digests r.2.hash o), nd.seen ++ [o]⟩)
    (h : InFlight r v X W0 nd₀ [] [] []) (hd : ∀ (ds₁ : List Duty) d ds₂,
      (protoOf (epbsFamily ep) r.1).deliverDuties t = ds₁ ++ d :: ds₂ →
        Launches r v X W0 (r.2.runDuties v nd₀ ds₁).1.st d) :
    Lands r v X W0 [] (r.2.deliver nd v o t) := by
  subst h₀
  rw (config := { transparency := .default }) [r.2.deliver_eq]
  exact .append ((h.duties hX hsel _ hd).gossip hX t)

end Engine

/-! ## Along the run -/

section Cut

variable {p : Model.Public}

/-- What a node holds at a cut, its wrappers included, is a part of its engine log `S`. -/
def WCut (L : Local ep p) (S : List (Object p.n)) : Prop :=
  (∀ z ∈ L.seen, InCl S z) ∧ (∀ e ∈ L.pending ++ L.inbox, InCl S e.1) ∧
    ∀ e ∈ L.wrappers, InCl S e.2

theorem wCut_iff {L : Local ep p} {S : List (Object p.n)} : WCut L S ↔
    (∀ z ∈ L.seen, InCl S z) ∧ (∀ e ∈ L.pending ++ L.inbox, InCl S e.1) ∧
      ∀ e ∈ L.wrappers, InCl S e.2 := Iff.rfl

theorem wq_of_cut {L : Local ep p} {S : List (Object p.n)} {k : Fin p.n} (hW : WCut L S)
    (hk : L.key = k) (hm : ∀ f ∈ L.forwards, f.2.1 ≠ none) : WQ k L.wrappers [] S [] L where
  key := hk
  seen := (wCut_iff.mp hW).1
  queue := (wCut_iff.mp hW).2.1
  base := (wCut_iff.mp hW).2.2
  rel c hc := by cases hc
  wrap e he := Or.inl he
  ord := fwdOrd_iff.mpr fun pre f post he hf => absurd hf (hm f (by
    rw [List.nil_append] at he; rw [he]; exact List.mem_append_right _ List.mem_cons_self))

/-- With no block forward left, every wrapper is an old one or released. -/
theorem wq_wrap {L : Local ep p} {S R : List (Object p.n)} {k : Fin p.n}
    {W0 : List (Nat × Object p.n)} (h : WQ k W0 R S [] L) (hm : ∀ f ∈ L.forwards, f.2.1 ≠ none)
    {e : Nat × Object p.n} (he : e ∈ L.wrappers) : e ∈ W0 ∨ e.2 ∈ R :=
  (h.wrap e he).imp_right fun h => h.resolve_right fun ⟨f, hf, hn, _⟩ => hm f (by simpa using hf) hn

end Cut

/-- **An event of a node** keeps the wrapper invariant and `X`, from the cut before it, if the acts
of its duties do. `S` is the engine log that the event starts with. -/
theorem event_lands {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat}
    {t : Time} (hs : r.2.SendsAt v i t) (hW : WCut (Reads.atCut r v i) (r.2.stateBefore i v).seen)
    {X} (hX : FlightInv r v X)
    (tick : r.2.events[i]? = some (.tick v t) →
      let nd := ⟨(protoOf (epbsFamily ep) r.1).clock (Reads.atCut r v i) t
        (mempool r.2.inbox v t), (r.2.stateBefore i v).seen⟩
      X nd.st [] [] [] ∧ ∀ (ds₁ : List Duty) d ds₂,
        (protoOf (epbsFamily ep) r.1).duties t = ds₁ ++ d :: ds₂ →
          Launches r v X (Reads.atCut r v i).wrappers (r.2.runDuties v nd ds₁).1.st d)
    (deliver : ∀ nd : Model.Node (protoOf (epbsFamily ep) r.1), (∃ o,
        r.2.events[i]? = some (.deliver v o t) ∧ nd.st =
          (protoOf (epbsFamily ep) r.1).process (Reads.atCut r v i) o (digests r.2.hash o)) →
      X nd.st [] [] [] ∧ ∀ (ds₁ : List Duty) d ds₂,
        ([.receive t, .release] : List Duty) = ds₁ ++ d :: ds₂ →
          Launches r v X (Reads.atCut r v i).wrappers (r.2.runDuties v nd ds₁).1.st d) :
    InFlight r v X (Reads.atCut r v i).wrappers (r.2.stateBefore (i + 1) v) (r.2.releasesAt i)
      [] [] := by
  have hsel : r.2.ownKey v ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hv.selValid .localDuty]
    exact Finset.mem_univ _
  have hi : i < r.2.events.length := by
    rcases hs with h | ⟨_, h⟩ <;> exact (List.getElem?_eq_some_iff.mp h).1
  have hW₀ := wq_of_cut hW (key_time_queuedHeads r hv v hi.le).1 (forwards_msg_atCut r hv v i)
  rcases hs with he | ⟨o, he⟩
  · rw [r.2.stateBefore_succ he]
    simp only [Model.Run.step, Function.update_self, Model.Run.releasesAt, he]
    obtain ⟨h, hd⟩ := tick he
    exact InFlight.tick hX hsel rfl ⟨hW₀.same rfl rfl rfl rfl rfl rfl, h⟩ hd
  · rw [r.2.stateBefore_succ he]
    simp only [Model.Run.step, Function.update_self, Model.Run.releasesAt, he]
    obtain ⟨h, hd⟩ := deliver ⟨_, (r.2.stateBefore i v).seen ++ [o]⟩ ⟨o, he, rfl⟩
    refine InFlight.deliver hX hsel rfl ⟨(hW₀.grow (List.subset_append_left _ _) (fun _ h => h)
      (List.forall_mem_nil _)).keep rfl (fun _ => .inl) (fun e he => ?_) rfl rfl, h⟩ hd
    rcases List.mem_append.mp he with he | he
    · exact .inl (List.mem_append_left _ he)
    · refine (List.mem_append.mp he).imp (List.mem_append_right _) fun he => ?_
      rw [List.mem_singleton.mp he]
      exact .of_mem (List.mem_append_right _ List.mem_cons_self)

/-- An event in which `v` sends nothing leaves its engine node as it is or restarts it. -/
theorem node_of_not_sends {r : (epbsSystem ep V).Run} {v : V} {i : Nat}
    (hs : ¬ ∃ t, r.2.SendsAt v i t) : r.2.stateBefore (i + 1) v = r.2.stateBefore i v ∨
      ∃ t, r.2.events[i]? = some (.restart v t) ∧ r.2.stateBefore (i + 1) v =
        ⟨(protoOf (epbsFamily ep) r.1).restart (r.2.ownKey v) (Reads.atCut r v i) t,
          (r.2.stateBefore i v).seen⟩ := by
  cases he : r.2.events[i]? with
  | none =>
    left
    simp [Model.Run.stateBefore, List.take_add_one, he]
  | some ev =>
    rw [r.2.stateBefore_succ he]
    by_cases hw : v = ev.node
    · cases ev <;> obtain rfl := hw
      · exact (hs ⟨_, .inl he⟩).elim
      · exact (hs ⟨_, .inr ⟨_, he⟩⟩).elim
      · exact .inr ⟨_, rfl, by simp only [Model.Run.step, Function.update_self]; rfl⟩
    · cases ev <;> exact .inl (Function.update_of_ne hw _ _)

/-- The wrapper invariant alone. -/
private theorem event_wq {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) {v : V}
    {i : Nat} {t : Time} (hs : r.2.SendsAt v i t)
    (hW : WCut (Reads.atCut r v i) (r.2.stateBefore i v).seen) :
    WQ (r.2.ownKey v) (Reads.atCut r v i).wrappers (r.2.releasesAt i)
      (r.2.stateBefore (i + 1) v).seen [] (Reads.atCut r v (i + 1)) :=
  have act L d : Launches r v (fun _ _ _ _ => True) (Reads.atCut r v i).wrappers L d :=
    fun _ _ h _ => by
      cases hd : drainedState L d with
      | some U =>
        rw [act_of_drained hd]
        exact ⟨_, _, rfl, ((h.act d).1 U hd).drain, trivial⟩
      | none => exact ⟨_, [], (List.append_nil _).symm, (h.act d).2 hd, trivial⟩
  (event_lands hv hs hW ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial,
    fun _ => trivial, fun _ _ => trivial⟩ (fun _ => ⟨trivial, fun _ _ _ _ => act _ _⟩)
      fun _ _ => ⟨trivial, fun _ _ _ _ => act _ _⟩).1

/-- **What a node holds at every cut** is a part of its engine log, its wrappers included. -/
theorem wcut_atCut (r : (epbsSystem ep V).Run) (hv : (epbsSystem ep V).Valid r) (v : V)
    (i : Nat) : WCut (Reads.atCut r v i) (r.2.stateBefore i v).seen := by
  induction i with
  | zero => exact wCut_iff.mpr ⟨List.forall_mem_nil _, List.forall_mem_nil _, List.forall_mem_nil _⟩
  | succ i ih =>
    by_cases hs : ∃ t, r.2.SendsAt v i t
    · obtain ⟨t, hs⟩ := hs
      have h := event_wq hv hs ih
      exact wCut_iff.mpr ⟨h.seen, h.queue, fun e he =>
        (wq_wrap h (forwards_msg_atCut r hv v (i + 1)) he).elim (h.base e) (h.rel _)⟩
    · unfold Reads.atCut at ih ⊢
      rcases node_of_not_sends hs with h | ⟨t, -, h⟩ <;> rw [h]
      · exact ih
      · exact wCut_iff.mpr ⟨(wCut_iff.mp ih).1, List.forall_mem_nil _, (wCut_iff.mp ih).2.2⟩

/-- **Every wrapper a node adds to its map in an event is released, as that object, at that
event.** -/
theorem new_wrapper_released {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r) :
    ∀ x i (e : Nat × Object (Fintype.card V)), r.2.point.HonestAt x (evtTime r i) →
      e ∈ (Reads.atCut r x (i + 1)).wrappers → e ∉ (Reads.atCut r x i).wrappers →
      r.2.SendsAt x i (evtTime r i) ∧ e.2 ∈ r.2.releasesAt i := by
  intro x i e _ hin hnot
  by_cases hs : ∃ t, r.2.SendsAt x i t
  · obtain ⟨t, hs⟩ := hs
    obtain rfl : evtTime r i = t := by
      rcases hs with he | ⟨_, he⟩ <;> simp only [evtTime, Model.Run.cutTime, he] <;> rfl
    exact ⟨hs, (wq_wrap (event_wq hv hs (wcut_atCut r hv x i)) (forwards_msg_atCut r hv x (i + 1))
      hin).resolve_left hnot⟩
  · unfold Reads.atCut at hin hnot
    rcases node_of_not_sends hs with h | ⟨t, -, h⟩ <;> rw [h] at hin <;> exact (hnot hin).elim

end Consensus.EpbsGoldilocks.Family

end
