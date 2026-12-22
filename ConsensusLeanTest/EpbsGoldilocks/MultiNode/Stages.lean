module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedMsgs
public import ConsensusLeanTest.EpbsGoldilocks.MultiNode.Engine
public import ConsensusLean.Lemmas.Model.View
public import ConsensusLean.Lemmas.Model.Canonical.Inject
public import ConsensusLean.Lemmas.Model.Credentials

@[expose] public section

/-! # The two-node run: its events

The run is built in stages, each delivered object computed from the run before its delivery:

* the ticks of times `0`, `1`, `2` (events `0`–`5`); at its tick of time `2` key `k1` bids `bid1`
  for slot `1` (`oBid`);
* `oBid` is delivered to key `k0` at time `2` (event `6`), then the ticks of time `3` (`7`, `8`);
* at its tick of time `4` (event `9`) key `k0` proposes the item `it2` (`oItem`), whose beacon
  `B2` builds on `bid1`; then key `k1` ticks (`10`);
* `oItem` is delivered to key `k1` at time `4` (event `11`), where `k1` releases its envelope.

`runE es` is the base run with schedule `es`. The events of the run are `evC0` followed by the
delivery of `k1`'s envelope and of an unsigned sample of `B2`'s payload to key `k0`, then the
ticks of time `5` (`MultiNode/Trace`). Lemmas about the first twelve cuts hold for every
continuation `ys` of `evC0`. -/

namespace Consensus.EpbsGoldilocks.MultiNode

open Goldilocks Kit Model

/-- Nodes accept every event of `es`. -/
def Accepted (es : List (Event V2 P2.Object)) : Prop := ∀ e ∈ es, base2.accepts e = true

/-- Then they act on all of it. -/
theorem Accepted.events {es : List (Event V2 P2.Object)} (h : Accepted es) :
    ({base2 with schedule := es} : Run F2 env2).events = es := by
  have h' := base2.withEvents_events h
  rwa [Run.withEvents_eq] at h'

theorem Accepted.append {xs ys : List (Event V2 P2.Object)} (h : Accepted xs) (h' : Accepted ys) :
    Accepted (xs ++ ys) := fun e he => (List.mem_append.1 he).elim (h e) (h' e)

theorem accepted_ticks (t : Nat) : Accepted (ticks t) := fun e he => by
  simp only [ticks, tk, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact base2.accepts_tick _ _

theorem accepted_deliver {w : V2} {o : P2.Object} {t : Time} (h : base2.Authorized o) :
    Accepted [.deliver w o t] := fun e he => by
  obtain rfl := List.mem_singleton.1 he
  exact base2.accepts_deliver_iff.2 h

/-- An object that carries nothing is authorized if its own signer is selected. -/
theorem authorized_leaf {o : P2.Object} (hc : o.carried = [])
    (h : ∀ k r, o.auth = .signed k r → k ∈ base2.sel r) : base2.Authorized o :=
  base2.authorized_iff.2 fun d hd => by
    rcases hd.cases with rfl | ⟨x, hx, -⟩
    · exact h
    · rw [hc] at hx; cases hx

/-- The ticks of times `0`, `1`, `2`. -/
noncomputable def evA : List (Event V2 P2.Object) := ticks 0 ++ ticks 1 ++ ticks 2

theorem accepted_A : Accepted evA := ((accepted_ticks 0).append (accepted_ticks 1)).append
  (accepted_ticks 2)

noncomputable abbrev runA : Run F2 env2 := {base2 with schedule := evA}

/-- Key `k1` after its clock at time `2`, and after its tick duty. -/
noncomputable def nd1c : Model.Node P2 :=
  ⟨P2.clock (runA.stateBefore 5 1).st ((2 : Nat) : Int) (mempool base2.inbox 1 ((2 : Nat) : Int)),
    (runA.stateBefore 5 1).seen⟩

noncomputable def L1t : Loc := (base2.dutyStep 1 nd1c (.tick ((2 : Nat) : Int))).1.st

/-- The bid of key `k1` for slot `1`. -/
noncomputable def bid1 : Bid pub2.n := ⟨1, L1t.key, L1t.node.ac.input, ep2.bidValue L1t.key.val⟩

noncomputable def oBid : Wire.Object pub2.n :=
  .mk (.signed k1 .builder) (.data (.ac (.bid bid1))) []

/-- `oBid` as an engine object. -/
noncomputable abbrev oBidE : P2.Object := oBid

noncomputable def evB : List (Event V2 P2.Object) :=
  evA ++ [.deliver 0 oBid ((2 : Nat) : Int)] ++ ticks 3

theorem accepted_B : Accepted evB := (accepted_A.append (accepted_deliver
  (authorized_leaf rfl fun k r h => by cases h; exact Finset.mem_univ _))).append (accepted_ticks 3)

/-- The events before the delivery of `oItem`. -/
theorem accepted_B4 : Accepted (evB ++ ticks 4) := accepted_B.append (accepted_ticks 4)

noncomputable abbrev runB : Run F2 env2 := {base2 with schedule := evB}

/-- Key `k0` after its clock at time `4`, and after its tick duty. -/
noncomputable def nd0c : Model.Node P2 :=
  ⟨P2.clock (runB.stateBefore 9 0).st ((4 : Nat) : Int) (mempool base2.inbox 0 ((4 : Nat) : Int)),
    (runB.stateBefore 9 0).seen⟩

noncomputable def L0t : Loc := (base2.dutyStep 0 nd0c (.tick ((4 : Nat) : Int))).1.st

/-- The proposed item, the objects it carries, and its object. -/
noncomputable def it2 : Wire.Item pub2.n := itemOf L0t 1

noncomputable def cs2 : List (Wire.Object pub2.n) := Wire.carried k0 it2 none

noncomputable def oItem : Wire.Object pub2.n := .mk (.signed k0 (.proposer 1)) (.item it2) cs2

noncomputable abbrev oItemE : P2.Object := oItem

/-- The proposed beacon. -/
noncomputable abbrev B2 : Blk := blk it2

/-- An unsigned sample of `B2`'s payload: inert, since receipt ignores observation messages. -/
noncomputable def oObs : Wire.Object pub2.n :=
  .mk .none (.data (.ac (.observation (payloadId B2)))) []

noncomputable abbrev oObsE : P2.Object := oObs

/-- The events through the delivery of `oItem` to `k1` (events `0`–`11`). -/
noncomputable def evC0 : List (Event V2 P2.Object) :=
  evB ++ ticks 4 ++ [.deliver 1 oItem ((4 : Nat) : Int)]

/-- The base run with events `es`. -/
noncomputable abbrev runE (es : List (Event V2 P2.Object)) : Run F2 env2 :=
  {base2 with schedule := es}

theorem evC0_eq : evC0 = [tk 0 0, tk 1 0, tk 0 1, tk 1 1, tk 0 2, tk 1 2,
    .deliver 0 oBid ((2 : Nat) : Int), tk 0 3, tk 1 3, tk 0 4, tk 1 4,
    .deliver 1 oItem ((4 : Nat) : Int)] := rfl

theorem evC0_length : evC0.length = 12 := by rw [evC0_eq]; rfl

/-- The run acts on the events before the delivery of `oItem`, whatever follows. -/
theorem evC0_get {ys : List (Event V2 P2.Object)} {i : Nat} (hi : i < 11) :
    (runE (evC0 ++ ys)).events[i]? = evC0[i]? := by
  have hl : (evB ++ ticks 4).length = 11 := rfl
  have e : (runE (evC0 ++ ys)).events = (evB ++ ticks 4) ++
      (runE (.deliver 1 oItem ((4 : Nat) : Int) :: ys)).events := by
    have h := base2.withEvents_events_append (evB ++ ticks 4)
      (.deliver 1 oItem ((4 : Nat) : Int) :: ys)
    rw [base2.withEvents_events accepted_B4] at h
    rw [show evC0 ++ ys = (evB ++ ticks 4) ++ (.deliver 1 oItem ((4 : Nat) : Int) :: ys) by
      simp only [evC0, List.append_assoc, List.singleton_append]]
    simp only [Run.withEvents_eq] at h
    exact h
  rw [e, List.getElem?_append_left (by rw [hl]; exact hi)]
  change _ = ((evB ++ ticks 4) ++ [.deliver 1 oItem ((4 : Nat) : Int)])[i]?
  rw [List.getElem?_append_left (i := i) (l₁ := evB ++ ticks 4) (by rw [hl]; exact hi)]

theorem stateBefore_E (xs ys : List (Event V2 P2.Object)) (ha : Accepted xs) {i : Nat}
    (hi : i ≤ xs.length) : (runE (xs ++ ys)).stateBefore i = (runE xs).stateBefore i := by
  have h := Run.stateBefore_append base2 xs ys (i := i)
    (by rw [base2.withEvents_events ha]; exact hi)
  simp only [Run.withEvents_eq] at h
  exact h

theorem releasesAt_E (xs ys : List (Event V2 P2.Object)) (ha : Accepted xs) {i : Nat}
    (hi : i < xs.length) : (runE (xs ++ ys)).releasesAt i = (runE xs).releasesAt i := by
  have h := Run.releasesAt_append base2 xs ys (i := i)
    (by rw [base2.withEvents_events ha]; exact hi)
  simp only [Run.withEvents_eq] at h
  exact h

theorem evC0_A : evC0 = evA ++ (.deliver 0 oBid ((2 : Nat) : Int) :: ticks 3 ++ ticks 4 ++
    [.deliver 1 oItem ((4 : Nat) : Int)]) := rfl

theorem evC0_B : evC0 = evB ++ (ticks 4 ++ [.deliver 1 oItem ((4 : Nat) : Int)]) := by
  simp only [evC0, List.append_assoc]

theorem stateBefore_A (ys : List (Event V2 P2.Object)) {i : Nat} (hi : i ≤ 6) :
    (runE (evC0 ++ ys)).stateBefore i = runA.stateBefore i := by
  rw [evC0_A, List.append_assoc]; exact stateBefore_E evA _ accepted_A hi

theorem stateBefore_B (ys : List (Event V2 P2.Object)) {i : Nat} (hi : i ≤ 9) :
    (runE (evC0 ++ ys)).stateBefore i = runB.stateBefore i := by
  rw [evC0_B, List.append_assoc]; exact stateBefore_E evB _ accepted_B hi

/-! ## Stepping the world -/

theorem itp {α : Sort _} {c : Prop} [Decidable c] (h : c) {a b : α} :
    (if c then a else b) = a := ite_eq_left_of_eq_true _ _ (eq_true h)

theorem itn {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} :
    (if c then a else b) = b := ite_eq_right_of_eq_false _ _ (eq_false h)

variable {es : List (Event V2 P2.Object)}

theorem stateBefore_tick {i : Nat} {w : V2} {t : Nat} (he : (runE es).events[i]? = some (tk w t))
    (v : V2) :
    (runE es).stateBefore (i + 1) v =
      if v = w then (base2.tick ((runE es).stateBefore i v) v t).1
      else (runE es).stateBefore i v := by
  rw [Run.stateBefore_succ (runE es) he]
  simp only [tk, Run.step, Function.update_apply]
  split <;> rename_i h
  · subst h; rfl
  · rfl

theorem stateBefore_deliver {i : Nat} {w : V2} {o : P2.Object} {t : Time}
    (he : (runE es).events[i]? = some (.deliver w o t)) (v : V2) :
    (runE es).stateBefore (i + 1) v =
      if v = w then (base2.deliver ((runE es).stateBefore i v) v o t).1
      else (runE es).stateBefore i v := by
  rw [Run.stateBefore_succ (runE es) he]
  simp only [Run.step, Function.update_apply]
  split <;> rename_i h
  · subst h; rfl
  · rfl

theorem releasesAt_tick {i : Nat} {w : V2} {t : Nat}
    (he : (runE es).events[i]? = some (tk w t)) :
    (runE es).releasesAt i = (base2.tick ((runE es).stateBefore i w) w t).2 := by
  unfold Run.releasesAt
  rw [he]
  rfl

theorem releasesAt_deliver {i : Nat} {w : V2} {o : P2.Object} {t : Time}
    (he : (runE es).events[i]? = some (.deliver w o t)) :
    (runE es).releasesAt i = (base2.deliver ((runE es).stateBefore i w) w o t).2 := by
  unfold Run.releasesAt
  rw [he]
  rfl

/-! ## Objects a node has not seen -/

/-- Every object a node releases is signed with its own key, or unsigned gossip. -/
theorem released_shape {i : Nat} {e : Event V2 P2.Object} (he : (runE es).events[i]? = some e)
    {o : P2.Object} (ho : o ∈ (runE es).releasesAt i) :
    (∃ r, o.auth = .signed (base2.ownKey e.node) r) ∨ o.msg = .data .forwarded := by
  cases e with
    | tick v t =>
      simp only [Run.releasesAt, he] at ho
      obtain ⟨cs, hcs, h2, -⟩ := (runE es).tick_flat ((runE es).stateBefore i v) v t
      rw [h2] at ho
      rcases hcs o (releaseAll_subset _ _ _ _ o ho) with hc | hc
      · obtain ⟨d, -, st, -, hc⟩ := (runE es).dutyCandidate_iff.mp hc
        obtain ⟨m, cs, -, -, -, rfl⟩ := (runE es).mem_signedCandidate_msgs.mp hc
        exact Or.inl ⟨_, rfl⟩
      · obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp hc
        right
        change mc ∈ (if (_ : Loc).relay.isEmpty then [] else
          ([(Msg.data Wire.Body.forwarded, _)] : List (Family.Candidate pub2.n))) at hmc
        split at hmc
        · cases hmc
        · rw [List.mem_singleton.1 hmc]; rfl
    | deliver v p t =>
      simp only [Run.releasesAt, he] at ho
      obtain ⟨cs, hcs, h2, -⟩ := (runE es).deliver_flat ((runE es).stateBefore i v) v p t
      rw [h2] at ho
      rcases hcs o (releaseAll_subset _ _ _ _ o ho) with hc | hc
      · obtain ⟨d, -, st, -, hc⟩ := (runE es).deliverCandidate_iff.mp hc
        obtain ⟨m, cs, -, -, -, rfl⟩ := (runE es).mem_signedCandidate_msgs.mp hc
        exact Or.inl ⟨_, rfl⟩
      · obtain ⟨mc, hmc, rfl⟩ := mem_gossipCandidates.mp hc
        right
        change mc ∈ (if (_ : Loc).relay.isEmpty then [] else
          ([(Msg.data Wire.Body.forwarded, _)] : List (Family.Candidate pub2.n))) at hmc
        split at hmc
        · cases hmc
        · rw [List.mem_singleton.1 hmc]; rfl
    | restart v t => simp only [Run.releasesAt, he] at ho; cases ho

/-- An object that is neither signed by `v` nor gossip, and that no delivery to `v` before cut `c`
carries, is not in `v`'s view at `c`. -/
theorem not_mem_view {c : Nat} {v : V2} {o : P2.Object}
    (hsig : ∀ r, o.auth ≠ .signed (base2.ownKey v) r) (hmsg : o.msg ≠ .data .forwarded)
    (hdel : ∀ i < c, ∀ p t, (runE es).events[i]? = some (.deliver v p t) →
      ∀ d, Obj.Contains p d → d ≠ o) :
    o ∉ closure ((runE es).stateBefore c v).seen := by
  let G : Nat → Prop := fun i => i < c ∧ ∃ e, (runE es).events[i]? = some e ∧ e.node = v
  have hcl := (runE es).closed_of_sources (fun _ d => d ≠ o) G (fun _ h => h)
    (by
      rintro i j ei ej ⟨hi, e, he, hn⟩ hji hei hej hnode
      rw [he] at hei; cases hei
      exact ⟨by omega, ej, hej, hnode.trans hn⟩)
    (by
      rintro i ⟨-, e, he, hn⟩ o' ho' rfl
      rcases released_shape he ho' with ⟨r, h⟩ | h
      · rw [hn] at h; exact hsig r h
      · exact hmsg h)
    (by
      rintro i w p t ⟨hi, e, he, hn⟩ hdi
      rw [hdi] at he; cases he
      change w = v at hn
      subst hn
      exact Or.inl (hdel i hi p t hdi))
  intro hm
  obtain ⟨root, hr, hc⟩ := (mem_closure_iff _ _).1 hm
  obtain ⟨k, hk, ⟨t, hs, hrel⟩ | ⟨t, hd⟩⟩ := (runE es).seen_source hr
  · obtain ⟨e, he, hn, -⟩ := hs.exists_event
    exact hcl k ⟨hk, e, he, hn⟩ root hrel o hc rfl
  · exact hdel k hk root t hd o hc rfl

/-! ## Where deliveries come from -/

/-- Every delivery is an earlier release, or an object without a signed part. -/
def DelivOk (es : List (Event V2 P2.Object)) : Prop :=
  ∀ (i : Nat) (w : V2) (o : P2.Object) (t : Time), (runE es).events[i]? = some (.deliver w o t) →
    (∀ d, Obj.Contains o d → d.auth = .none) ∨ ∃ j < i, o ∈ (runE es).releasesAt j

theorem unforgeable_of (hD : DelivOk es) : (runE es).Unforgeable := by
  refine (runE es).unforgeable_iff.mpr ?_
  intro i w o t hi o' hc u hu _
  let P : Nat → P2.Object → Prop := fun k d => ∀ u, (runE es).signerOf d = some u →
    ∃ j t', j < k ∧ (runE es).SendsAt u j t' ∧ d ∈ (runE es).releasesAt j
  have hcl := (runE es).closed_of_sources P (fun _ => True)
    (fun hle h u hs => let ⟨j, t', hj, h1, h2⟩ := h u hs; ⟨j, t', by omega, h1, h2⟩)
    (fun _ _ _ _ _ => trivial)
    (by
      rintro k - o ho u hsg
      cases he : (runE es).events[k]? with
      | none => simp [Run.releasesAt, he] at ho
      | some e =>
        cases e with
        | tick v τ =>
          simp only [Run.releasesAt, he] at ho
          rcases (runE es).tick_signerOf _ v τ ho with hn | hv
          · rw [hn] at hsg; cases hsg
          · obtain rfl := Option.some.inj (hsg.symm.trans hv)
            exact ⟨k, τ, Nat.lt_succ_self k, Or.inl he, by simpa only [Run.releasesAt, he] using ho⟩
        | deliver v p τ =>
          simp only [Run.releasesAt, he] at ho
          rcases (runE es).deliver_signerOf _ v p τ ho with hn | hv
          · rw [hn] at hsg; cases hsg
          · obtain rfl := Option.some.inj (hsg.symm.trans hv)
            exact ⟨k, τ, Nat.lt_succ_self k, Or.inr ⟨p, he⟩,
              by simpa only [Run.releasesAt, he] using ho⟩
        | restart v τ => simp [Run.releasesAt, he] at ho)
    (by
      rintro k w' p τ - hk
      rcases hD _ _ _ _ hk with h | ⟨j, hj, hr⟩
      · left
        intro d hd u hsg
        simp [Run.signerOf, Obj.signer?, h d hd] at hsg
      · exact Or.inr ⟨j, hj, trivial, hr⟩)
  rcases hD _ _ _ _ hi with h | ⟨j, hj, hr⟩
  · simp [Run.signerOf, Obj.signer?, h o' hc] at hu
  · obtain ⟨k, t', hk, hks, hko⟩ := hcl j trivial o hr o' hc u hu
    exact ⟨k, t', by omega, hks, hko⟩

end Consensus.EpbsGoldilocks.MultiNode
