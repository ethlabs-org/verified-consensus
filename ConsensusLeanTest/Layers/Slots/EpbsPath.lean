module
public import ConsensusLeanTest.Layers.Slots.EpbsRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Model.Objects

public section

/-! # One event of today's ePBS node, as a sequence of moves

A `Move` is what a node does with one component call, or without any: it notes receipts, takes an
attestation, takes or refuses a block, or makes another call of its chain. `event_path` says that
each event of a run is a sequence of moves (`Path`), whose calls are the log of the event. Proofs
about what a node has inside an event go by induction on it. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog

section
variable {ep : EpbsParams} {p : Model.Public} {hn : 0 < p.n}

/-- The same state but for proposal receipts and the input of the next proposal. -/
@[expose] def Quiet {n : Nat} (A A' : State n) : Prop := ∃ i s, A' = { A with proposalReceipts := i, input := s }

/-- The state with the votes that block `B` lists. -/
@[expose] noncomputable def listed {n : Nat} (A : State n) (B : Beacon n) : State n := { A with declarations := Function.update A.declarations B.root (declOf B) }

/-- **One move** of the node with key `k` at time `t`, and what it logs. `may` are the calls that it can make, beside those with a block. -/
inductive Move (may : (epbsAC (clock ep p hn)).Call → Prop) (k : Fin p.n) (t : Time) : NodeSt ep p hn → List (LogEntry (clock ep p hn)) → NodeSt ep p hn → Prop
  | quiet (N : NodeSt ep p hn) (A) (h : Quiet N.ac A) : Move may k t N [] { N with ac := A }
  | record (N : NodeSt ep p hn) (g B a Λ) (h : a = (N.fg.attest N.record k B).map Prod.fst) : Move may k t N [⟨g, .fg (.attest B a), N.ac, N.ac⟩] { N with record := Λ }
  | attestation (N : NodeSt ep p hn) (g a) (h : a.WellFormed) : Move may k t N [⟨g, .fg (.attestation a), N.ac, N.ac⟩] { N with fg := N.fg.onAttestation a }
  | refused (N : NodeSt ep p hn) (g B) (h : Admits N B) (hf : N.fg.onBlock B = none) : Move may k t N [⟨g, .fg (.block B false), listed N.ac B, listed N.ac B⟩] { N with ac := listed N.ac B }
  | block (N : NodeSt ep p hn) (g B) (fg) (h : Admits N B) (hs : B.slot ≤ (clock ep p hn).slot t) (hf : N.fg.onBlock B = some fg) :
      Move may k t N [⟨g, .fg (.block B true), listed N.ac B, listed N.ac B⟩, acEntry g k { N with ac := listed N.ac B, fg := fg } t (.block B)]
        (Goldilocks.Node.acCall k { N with ac := listed N.ac B, fg := fg } t (.block B)).1
  | call (N : NodeSt ep p hn) (g) (c : (epbsAC (clock ep p hn)).Call) (h : ∀ B, c ≠ .block B) (hc : may c) : Move may k t N [acEntry g k N t c] (Goldilocks.Node.acCall k N t c).1

/-- **Moves one after the other**, with their log. -/
inductive Path (may : (epbsAC (clock ep p hn)).Call → Prop) (k : Fin p.n) (t : Time) (N : NodeSt ep p hn) : List (LogEntry (clock ep p hn)) → NodeSt ep p hn → Prop
  | refl : Path may k t N [] N
  | tail {ℓ N₁ m N₂} (h : Path may k t N ℓ N₁) (s : Move may k t N₁ m N₂) : Path may k t N (ℓ ++ m) N₂

variable {may : (epbsAC (clock ep p hn)).Call → Prop} {k : Fin p.n} {t : Time} {N N' : NodeSt ep p hn} {ℓ : List (LogEntry (clock ep p hn))}

theorem Path.trans {ℓ' N₂} (h : Path may k t N ℓ N') (h' : Path may k t N' ℓ' N₂) : Path may k t N (ℓ ++ ℓ') N₂ := by
  induction h' with
  | refl => rw [List.append_nil]; exact h
  | tail _ s ih => rw [← List.append_assoc]; exact ih.tail s

theorem Path.one {m} (s : Move may k t N m N') : Path may k t N m N' := Path.refl.tail s

theorem Path.mono {may' : (epbsAC (clock ep p hn)).Call → Prop} (hm : ∀ c, may c → may' c) (h : Path may k t N ℓ N') : Path may' k t N ℓ N' := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (by cases s <;> constructor <;> first | assumption | (apply hm; assumption))

/-- A move is a step of the node, or changes nothing of it but what a block lists. -/
theorem Move.inv {I : NodeSt ep p hn → Prop} (hI : NodeInv k I) (hd : ∀ N, I N → ∀ d, I { N with ac := { N.ac with declarations := d } }) {m} (s : Move may k t N m N') (h : I N) : I N' := by
  cases s with
  | quiet A hA =>
    obtain ⟨i, x, rfl⟩ := hA
    exact hI _ _ (.input _ x) (hI _ _ (.receipts _ i) h)
  | record g B a Λ => exact hI _ _ (.record _ Λ) h
  | attestation g a => exact hI _ _ (.attestation _ a) h
  | refused g B => exact hd _ h _
  | block g B fg hB hs hf =>
    have := hI _ _ (.block N t B hB) h
    have hs' : ¬ (clock ep p hn).toParams.slotOf t < B.slot := not_lt.2 hs
    unfold Goldilocks.Node.onBlock at this
    rw [ite_eq_right hs'] at this
    dsimp only at this
    rw [hf] at this
    exact this
  | call g c hc => exact hI _ _ (.call N t c hc) h

theorem Path.inv {I : NodeSt ep p hn → Prop} (hI : NodeInv k I) (hd : ∀ N, I N → ∀ d, I { N with ac := { N.ac with declarations := d } }) (h : Path may k t N ℓ N') (h0 : I N) : I N' := by
  induction h with
  | refl => exact h0
  | tail _ s ih => exact s.inv hI hd ih

/-- **Each logged call belongs to a move.** -/
theorem Path.split (h : Path may k t N ℓ N') {j e} (he : ℓ[j]? = some e) : ∃ ℓ₁ N₁ m N₂ ℓ₂ i, Path may k t N ℓ₁ N₁ ∧ Move may k t N₁ m N₂ ∧ Path may k t N₂ ℓ₂ N' ∧ ℓ = ℓ₁ ++ m ++ ℓ₂ ∧ j = ℓ₁.length + i ∧ m[i]? = some e := by
  induction h generalizing j with
  | refl => simp at he
  | @tail ℓ N₁ m N₂ h s ih =>
    rcases lt_or_ge j ℓ.length with hj | hj
    · rw [List.getElem?_append_left hj] at he
      obtain ⟨ℓ₁, M₁, m', M₂, ℓ₂, i, h1, h2, h3, rfl, h5, h6⟩ := ih he
      exact ⟨ℓ₁, M₁, m', M₂, ℓ₂ ++ m, i, h1, h2, h3.tail s, by simp, h5, h6⟩
    · rw [List.getElem?_append_right hj] at he
      exact ⟨ℓ, N₁, m, N₂, [], j - ℓ.length, h, s, .refl, by simp, by omega, he⟩

theorem Move.stored {m} (s : Move may k t N m N') : m.foldl (fun st e => stored st e.cut) N.fg = N'.fg := by
  cases s with
  | block g B fg hB hs hf =>
    change ((N.fg.onBlock B).getD N.fg) = fg
    rw [hf]; rfl
  | _ => rfl

/-- **The log of a path replays the finality part.** -/
theorem Path.stored (h : Path may k t N ℓ N') : ℓ.foldl (fun st e => stored st e.cut) N.fg = N'.fg := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    refine List.foldl_append.trans ?_
    rw [ih]
    exact s.stored

/-! ## Events -/

/-- The calls of these duties at time `T`: no restart, and a tick only if a duty is one. -/
@[expose] def During (D : Duty → Prop) (T : Time) (c : (epbsAC (clock ep p hn)).Call) : Prop := c ≠ .restart ∧ (c = .tick → D (.tick T))

/-- Handling objects and duties makes such moves. -/
theorem path_inv (L₀ : Family.Local ep p) (D : Duty → Prop) (T : Time) (hD : ∀ d, D d → DutyAt T d) (N₀ : NodeSt ep p (Nat.zero_lt_of_lt L₀.key.isLt)) :
    LogDutyInv L₀ D AnyObj fun L ℓ => (L.key = L₀.key ∧ L.time = T) ∧
      Path (hn := Nat.zero_lt_of_lt L₀.key.isLt) (During D T) L₀.key T N₀ ℓ L.node where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain h := h
  start t hd h := ⟨⟨h.1.1, hD _ hd t (.inr rfl)⟩, h.2⟩
  step {L _ ℓ₀ _} s := by
    rintro ⟨⟨hk, ht⟩, h⟩
    refine ⟨⟨by cases s <;> exact hk, by cases s <;> exact ht⟩, ?_⟩
    rw [← hk, ← ht] at h ⊢
    cases s with
    | receipts r => exact h.tail (.quiet _ _ ⟨r, L.node.ac.input, rfl⟩)
    | message _ m _ g => exact h.tail (.call _ g (.message m) nofun ⟨nofun, nofun⟩)
    | attestation _ a _ _ _ hw _ g => exact h.tail (.attestation _ g a hw)
    | block o ds B d _ _ hc hr hs g =>
      obtain ⟨i, x, s, dg, hi, ha, -, rfl, hfresh, hs1, hs', ⟨P, env, hP, hbind, hE, hcar, hb⟩, hatt, rfl⟩ := hc
      subst hs1
      have hB : Admits (hn := Nat.zero_lt_of_lt L.key.isLt) L.node (i.beacon ep.genesisRoot dg x) :=
        ⟨hfresh, hs'.symm, rfl, hatt, _, P, rfl, hP, hbind, fun he => by
          by_contra hr'
          exact hr ⟨i, x, _, env, hi, ha, hE, hcar, by rw [hP]; exact ⟨hb, he, hr'⟩⟩⟩
      have key : ∀ d, d = declOf (i.beacon ep.genesisRoot dg x) → let S := Family.declared L (Function.update L.node.ac.declarations (i.beacon ep.genesisRoot dg x).root d)
          ∀ R, R = Goldilocks.Node.onBlock S.key S.node S.time (i.beacon ep.genesisRoot dg x) →
            Path (hn := Nat.zero_lt_of_lt L.key.isLt) (During D L.time) L.key L.time N₀ (ℓ₀ ++ entries S g R) R.1 := by
        rintro d rfl S R rfl
        rcases onBlock_cases (S := S) hs with ⟨hf, e⟩ | ⟨fg, hf, e⟩ <;> rw [e]
        · exact h.tail (.refused _ g _ hB hf)
        · exact h.tail (.block _ g _ fg hB (not_lt.1 hs) hf)
      exact key _ (declOf_eq _).symm _ rfl
    | _ => rw [List.append_nil]; exact h
  own {L _ _ _ _} s hd := by
    rintro ⟨⟨hk, ht⟩, h⟩
    refine ⟨⟨by cases s <;> exact hk, by cases s <;> exact ht⟩, ?_⟩
    rw [← hk, ← ht] at h ⊢
    cases s with
    | tick t =>
      obtain rfl : t = L.time := (hD _ hd t (.inl rfl)).trans ht.symm
      exact h.tail (.call _ _ .tick nofun ⟨nofun, fun _ => hd⟩)
    | proposal => exact h.tail (.call _ _ .proposal nofun ⟨nofun, nofun⟩)
    | toFG => exact h.tail (.call _ _ .toFG nofun ⟨nofun, nofun⟩)
    | record Λ B => exact h.tail (.record _ _ B _ Λ rfl)
    | offer => rw [List.append_nil]; exact h
end

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The key of a node. -/
theorem key_atCut (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) : (Reads.atCut r y i).key = r.2.ownKey y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    refine (path_inv (Reads.atCut r y i) _ (evtTime r i) (fun _ h => h) (Reads.atCut r y i).node).next_cut_valid hv ((digestsOk_iff _ _).mpr fun _ _ _ => trivial)
      (Q := fun L _ => L.key = r.2.ownKey y) (fun h => h.1.1.trans ih) ih (fun _ => ⟨⟨rfl, rfl⟩, .one (.quiet _ _ ⟨_, _, rfl⟩)⟩) (fun _ => ⟨⟨rfl, rfl⟩, .refl⟩) (fun _ _ _ _ _ => trivial) ih

/-- The number of validators is positive. -/
theorem card_pos {V : Type} [Fintype V] (y : V) : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨y⟩

/-- The state of a node with other transactions for its next proposal. -/
@[expose] def withInput {sp : Goldilocks.AC.ACParams} (N : Goldilocks.NodeState (epbsAC sp)) (x : Nat) : Goldilocks.NodeState (epbsAC sp) := { N with ac := { (N.ac : State sp.n) with input := x } }

/-- The node of a local state. -/
@[expose] def nodeOf {p : Model.Public} (hn : 0 < p.n) (L : Family.Local ep p) : NodeSt ep p hn := L.node

section Engine
variable {E : Env V} {ρ : Model.Run (epbsFamily ep) E} {y : V} {T : Time} {D : Duty → Prop}

omit [DecidableEq V] in
/-- What a node does when it sends objects: it handles them itself. -/
private theorem release_path (hD : ∀ d, D d → DutyAt T d) (nd : EngineNode ep E) (hT : nd.st.time = T) (d : Option Duty) (cs) :
    let u := releaseAllLog ρ y d nd cs
    (u.1.1.st.key = nd.st.key ∧ u.1.1.st.time = T) ∧ Path (hn := Nat.zero_lt_of_lt nd.st.key.isLt) (During D T) nd.st.key T nd.st.node u.2 u.1.1.st.node := by
  have ind : EventInd ρ y D nd _ := (path_inv nd.st D T hD nd.st.node).eventInd ((digestsOk_iff _ _).mpr fun _ _ _ => trivial)
  exact ind.releaseAll d cs nd [] [] ⟨⟨rfl, hT⟩, .refl⟩

omit [DecidableEq V] in
/-- What a node does when it runs duties. -/
private theorem duties_path (hD : ∀ d, D d → DutyAt T d) (nd : EngineNode ep E) (hT : nd.st.time = T) (ds : List Duty) (hds : ∀ d ∈ ds, D d) :
    let u := runDutiesLog ρ y nd ds
    (u.1.1.st.key = nd.st.key ∧ u.1.1.st.time = T) ∧ Path (hn := Nat.zero_lt_of_lt nd.st.key.isLt) (During D T) nd.st.key T nd.st.node u.2 u.1.1.st.node := by
  have ind : EventInd ρ y D nd _ := (path_inv nd.st D T hD nd.st.node).eventInd ((digestsOk_iff _ _).mpr fun _ _ _ => trivial)
  exact ind.duties ds hds ((nd, []), []) ⟨⟨rfl, hT⟩, .refl⟩
end Engine

/-- What a tick does: first the call of the tick, and then the other duties. -/
private theorem tick_path (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat} {t : Time} (he : r.2.events[i]? = some (.tick y t)) :
    let hn := card_pos y
    let N : NodeSt ep (Model.pubOf r.1) hn := (Reads.atCut r y i).node
    let N' : NodeSt ep (Model.pubOf r.1) hn := (Reads.atCut r y (i + 1)).node
    ∃ x ℓ, eventLog r y i = acEntry (.duty (.tick t)) (r.2.ownKey y) (withInput N x) t .tick :: ℓ ∧
        Path (hn := hn) (fun c => c ≠ .restart ∧ c ≠ .tick) (r.2.ownKey y) t (Goldilocks.Node.acCall (r.2.ownKey y) (withInput N x) t .tick).1 ℓ N' := by
  intro hn N N'
  have hx : r.2.StructuralValid := (show r.2.ExecutionValid from hv).toStructuralValid
  have hw : r.1.awake y t = true := hx.tick_awake _ _ (List.mem_of_getElem? he)
  have hkey := key_atCut hv y i
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hx.selValid .localDuty]; exact Finset.mem_univ _
  -- the state after the duty of the tick
  let nd := r.2.stateBefore i y
  let start : EngineNode ep r.1 := ⟨(Model.protoOf (epbsFamily ep) r.1).clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
  let nd₁ : EngineNode ep r.1 := ⟨(actLog start.st (.tick t)).1.1, start.seen⟩
  let rest := (if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then [Duty.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
      (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then [Duty.offer ((t / (4 * r.1.ΔAC)).toNat + 1)] else []) ++ [Duty.receive t, .release, .attest, .retry]
  let D : Duty → Prop := (· ∈ rest)
  have hD : ∀ d, D d → DutyAt t d ∧ ∀ u, d ≠ .tick u := by
    intro d hd
    simp only [D, rest, List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (⟨-, rfl⟩ | ⟨-, rfl⟩) | rfl | rfl | rfl | rfl
    all_goals exact ⟨fun u hu => by rcases hu with hu | hu <;> (first | (cases hu; rfl) | cases hu), nofun⟩
  have hD' := fun d hd => (hD d hd).1
  obtain ⟨⟨k1, t1⟩, p1⟩ := release_path (ρ := r.2) (y := y) hD' nd₁ rfl (some (.tick t)) (r.2.signedCandidate y (.tick t) ((actLog start.st (.tick t)).1.2.map Wire.withRole))
  generalize h1 : releaseAllLog r.2 y (some (.tick t)) nd₁ (r.2.signedCandidate y (.tick t) ((actLog start.st (.tick t)).1.2.map Wire.withRole)) = b at k1 t1 p1
  obtain ⟨⟨k2, t2⟩, p2⟩ := duties_path (ρ := r.2) (y := y) hD' b.1.1 t1 rest fun _ h => h
  generalize h2 : runDutiesLog r.2 y b.1.1 rest = u at k2 t2 p2
  obtain ⟨-, p3⟩ := release_path (ρ := r.2) (y := y) hD' u.1.1 t2 none (Model.gossipCandidates (Model.protoOf (epbsFamily ep) r.1) u.1.1.st t)
  generalize hg : releaseAllLog r.2 y none u.1.1 (Model.gossipCandidates (Model.protoOf (epbsFamily ep) r.1) u.1.1.st t) = g at p3
  have e1 : (Reads.atCut r y (i + 1)) = (tickLog r.2 nd y t).1.1.st := by
    unfold Reads.atCut
    rw [r.2.stateBefore_succ he, tickLog_state]
    simp only [Model.Run.step, Function.update_self]
    rfl
  have e2 : eventLog r y i = (tickLog r.2 nd y t).2 := by
    unfold eventLog
    simp only [he, ite_true]
    rfl
  have e3 : dutyStepLog r.2 y start (.tick t) = (b.1, (actLog start.st (.tick t)).2 ++ b.2) := by
    unfold dutyStepLog
    rw [← h1]
    exact ite_eq_left_of_eq_true _ _ (eq_true hsel)
  have e4 : tickLog r.2 nd y t =
      ((g.1.1, (b.1.2 ++ u.1.2) ++ g.1.2), ((actLog start.st (.tick t)).2 ++ b.2 ++ u.2) ++ g.2) := by
    unfold tickLog
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hw), show (Model.protoOf (epbsFamily ep) r.1).duties t = .tick t :: rest from rfl, runDutiesLog_cons]
    dsimp only
    rw [show dutyStepLog r.2 y (⟨(Model.protoOf (epbsFamily ep) r.1).clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩ : EngineNode ep r.1) (.tick t) = _ from e3]
    dsimp only
    rw [h2, ← hg]
  have k0 : nd₁.st.key = r.2.ownKey y := hkey
  rw [k1, k0] at p2
  rw [k2, k1, k0] at p3
  rw [k0] at p1
  have p : Path (hn := hn) (During D t) (r.2.ownKey y) t nd₁.st.node (b.2 ++ u.2 ++ g.2) N' := by
    have e : N' = g.1.1.st.node := congrArg (nodeOf hn) (e1.trans (congrArg (fun x => x.1.1.st) e4))
    rw [e]
    exact (p1.trans p2).trans p3
  have q := p.mono (may' := fun c => c ≠ .restart ∧ c ≠ .tick) fun _ hc => ⟨hc.1, fun h => (hD _ (hc.2 h)).2 t rfl⟩
  have e6 : (nd₁.st.node : NodeSt ep (Model.pubOf r.1) hn) = (Goldilocks.Node.acCall (r.2.ownKey y) (withInput N (Blocks.encodeTxs (Model.mempool r.2.inbox y t))) t .tick).1 := by
    rw [← hkey]; rfl
  refine ⟨Blocks.encodeTxs (Model.mempool r.2.inbox y t), _, ?_, e6 ▸ q⟩
  have e5 : (actLog start.st (.tick t)).2 = [acEntry (.duty (.tick t)) (r.2.ownKey y) (withInput N (Blocks.encodeTxs (Model.mempool r.2.inbox y t))) t .tick] := by
    rw [← hkey]; rfl
  rw [e2, e4]
  dsimp only
  rw [e5]
  simp only [List.append_assoc]
  rfl

/-- **What node `y` does in event `i`**, if it is an event of this node.
* At a tick it first makes the call of the tick.
* When something is delivered, it handles this.
* When it wakes up, it only makes the call of the restart. -/
theorem event_path (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat} {ev} (he : r.2.events[i]? = some ev) (hy : ev.node = y) :
    let hn := card_pos y
    let N : NodeSt ep (Model.pubOf r.1) hn := (Reads.atCut r y i).node
    let N' : NodeSt ep (Model.pubOf r.1) hn := (Reads.atCut r y (i + 1)).node
    match ev with
    | .tick _ t => ∃ x ℓ, eventLog r y i = acEntry (.duty (.tick t)) (r.2.ownKey y) (withInput N x) t .tick :: ℓ ∧
        Path (hn := hn) (fun c => c ≠ .restart ∧ c ≠ .tick) (r.2.ownKey y) t (Goldilocks.Node.acCall (r.2.ownKey y) (withInput N x) t .tick).1 ℓ N'
    | .deliver _ _ t => Path (hn := hn) (fun c => c ≠ .restart ∧ c ≠ .tick) (r.2.ownKey y) t N (eventLog r y i) N'
    | .restart _ t => eventLog r y i = [acEntry .restart (r.2.ownKey y) N t .restart] ∧ N' = (Goldilocks.Node.acCall (r.2.ownKey y) N t .restart).1 := by
  intro hn N N'
  have hkey := key_atCut hv y i
  cases ev with
  | tick w t =>
    obtain rfl : w = y := hy
    exact tick_path hv he
  | restart w t =>
    obtain rfl : w = y := hy
    refine ⟨?_, ?_⟩
    · unfold eventLog
      simp only [he, ite_true]
      rfl
    · have e : Reads.atCut r w (i + 1) = (Model.protoOf (epbsFamily ep) r.1).restart (r.2.ownKey w) (Reads.atCut r w i) t := by
        refine (congrArg (fun f => (f w).st) (r.2.stateBefore_succ he)).trans ?_
        simp only [Model.Run.step, Function.update_self]
        rfl
      exact congrArg (nodeOf hn) e
  | deliver w o t =>
    obtain rfl : w = y := hy
    let D : Duty → Prop := fun d => d = .receive t ∨ d = .release
    have hx : r.2.StructuralValid := (show r.2.ExecutionValid from hv).toStructuralValid
    have hD : ∀ d, D d → DutyAt t d ∧ ∀ u, d ≠ .tick u := by
      rintro d (rfl | rfl)
      all_goals exact ⟨fun u hu => by rcases hu with hu | hu <;> (first | (cases hu; rfl) | cases hu), nofun⟩
    have h := (path_inv (Reads.atCut r w i) D t (fun d hd => (hD d hd).1) N).deliver (ρ := r.2) (y := w) (nd₀ := r.2.stateBefore i w) ((digestsOk_iff _ _).mpr fun _ _ _ => trivial)
      (.inr rfl) o t (by
        change r.2.ownKey w ∈ r.2.sel .localDuty
        rw [show r.2.sel .localDuty = Finset.univ from hx.selValid .localDuty]
        exact Finset.mem_univ _) ⟨⟨⟨rfl, rfl⟩, .refl⟩, fun _ _ _ _ => trivial⟩
    have p := h.2
    rw [hkey] at p
    have e1 : (Reads.atCut r w (i + 1)) = (deliverLog r.2 (r.2.stateBefore i w) w o t).1.1.st := by
      unfold Reads.atCut
      rw [r.2.stateBefore_succ he, deliverLog_state]
      simp only [Model.Run.step, Function.update_self]
      rfl
    have e2 : eventLog r w i = (deliverLog r.2 (r.2.stateBefore i w) w o t).2 := by
      unfold eventLog
      simp only [he, ite_true]
    have e3 : N' = (deliverLog r.2 (r.2.stateBefore i w) w o t).1.1.st.node := congrArg (nodeOf hn) e1
    dsimp only
    rw [e2, e3]
    exact p.mono fun c hc => ⟨hc.1, fun h => (hD _ (hc.2 h)).2 t rfl⟩

/-- An event of another node changes nothing. -/
theorem event_other {y : V} {i : Nat} (h : ∀ ev, r.2.events[i]? = some ev → ev.node ≠ y) : eventLog r y i = [] ∧ Reads.atCut r y (i + 1) = Reads.atCut r y i := by
  unfold eventLog Reads.atCut
  cases he : r.2.events[i]? with
  | none =>
    refine ⟨rfl, ?_⟩
    unfold Model.Run.stateBefore
    rw [List.take_of_length_le (List.getElem?_eq_none_iff.1 he), List.take_of_length_le ((List.getElem?_eq_none_iff.1 he).trans (Nat.le_succ i))]
  | some ev =>
    have hy := h ev he
    rw [r.2.stateBefore_succ he]
    cases ev with
    | tick w t | deliver w o t | restart w t =>
      have hy : y ≠ w := fun e => hy e.symm
      exact ⟨ite_eq_right_of_eq_false _ _ (eq_false hy), congrArg Model.Node.st (Function.update_of_ne hy ..)⟩

end Consensus.Layers.Slots.EpbsRun
end
