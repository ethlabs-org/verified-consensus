module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.AC
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
public import ConsensusLean.Lemmas.Model.Truncate
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

/-- Availability evidence comes from the readiness gate at the recorded split, not the ballots. -/
private theorem recordedPtc_binds (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (s : Nat) (proposer : Bool) (a H : Node) {p : PtcCount sp.n}
    (hp : AC.recordedPtc sp A Φ s proposer a H = some p) {B : Beacon sp.n}
    (unique : ∀ C ∈ Φ.tree, C.root = B.root → C = B)
    (hm : p.participants.card < 2 * p.score (· = ⟨B.root, B.acPayload.bid.digest, true⟩)) :
    ∃ P, A.holds P ∧ P.Binds B id := by
  classical
  unfold AC.recordedPtc at hp
  dsimp only at hp
  split at hp
  · rename_i hcross
    split at hp
    · rename_i hready
      obtain rfl := Option.some.inj hp
      unfold PtcCount.score at hm
      split at hm
      · rename_i heq
        have hr : hcross.choose.root = B.root := congrArg Sample.root heq
        obtain ⟨P, hP, hb, _⟩ := hready.1
        exact ⟨P, hP, unique _ hcross.choose_spec.1 hr ▸ hb⟩
      · omega
    · cases hp
  · cases hp

private def PtcBacked {n : Nat} (q : Tally n) (A : State n) : Prop :=
  ∀ p, q.ptc = some p → ∀ B ∈ q.frame.tree,
    p.participants.card < 2*p.score (· = ⟨B.root, B.acPayload.bid.digest, true⟩) →
    ∃ P, A.holds P ∧ P.Binds B id

private theorem PtcBacked.mono {q : Tally n} {A U : State n}
    (h : PtcBacked q A) (mono : A.envelopes ⊆ U.envelopes) : PtcBacked q U := by
  intro p hp B hB hm
  obtain ⟨P, ⟨u, hu⟩, hb⟩ := h p hp B hB hm
  exact ⟨P, ⟨u, mono hu⟩, hb⟩

private def PtcAppend {n : Nat} (A U : State n) (t : Time) (tree : Set (Beacon n)) : Prop :=
  ∃ qs, U.tallies = qs ++ A.tallies ∧
    ∀ q ∈ qs, q.time = t ∧ PtcBacked q U ∧ q.frame.tree ⊆ tree

private theorem PtcAppend.of_eq {A U : State n} {t : Time} {tree : Set (Beacon n)}
    (h : U.tallies = A.tallies) : PtcAppend A U t tree := ⟨[], h, by simp⟩

private theorem PtcAppend.weaken {A U : State n} {t : Time} {tree tree' : Set (Beacon n)}
    (h : PtcAppend A U t tree) (ht : tree ⊆ tree') : PtcAppend A U t tree' := by
  obtain ⟨qs, he, hs⟩ := h
  exact ⟨qs, he, fun q hq => ⟨(hs q hq).1, (hs q hq).2.1, fun _ h => ht ((hs q hq).2.2 h)⟩⟩

private theorem PtcAppend.trans {A U W : State n} {t : Time} {tree : Set (Beacon n)}
    (h : PtcAppend A U t tree) (h' : PtcAppend U W t tree)
    (hm : U.envelopes ⊆ W.envelopes) : PtcAppend A W t tree := by
  obtain ⟨xs, hx, hx'⟩ := h
  obtain ⟨ys, hy, hy'⟩ := h'
  refine ⟨ys ++ xs, by rw [hy, hx, List.append_assoc], fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact hy' q hq
  · exact ⟨(hx' q hq).1, (hx' q hq).2.1.mono hm, (hx' q hq).2.2⟩

private theorem ptc_walk (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (proposer atPtc : Bool)
    (unique : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, C.root = B.root → C = B) :
    PtcAppend A (AC.walk sp A Φ t proposer atPtc).1 t Φ.tree := by
  refine ⟨[_], rfl, fun q hq => ?_⟩
  obtain rfl := List.mem_singleton.mp hq
  refine ⟨rfl, fun p hp B hB hm => ?_, fun _ h => h⟩
  exact recordedPtc_binds sp A Φ _ proposer _ _ hp (unique B hB) hm

private theorem ptc_optimistic (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) : PtcAppend A (AC.optimistic sp A Φ t) t Φ.tree := by
  have record (U : State sp.n) (x : Node) : (AC.record sp U Φ x).tallies = U.tallies := by
    unfold AC.record; split <;> rfl
  let a : Tally sp.n := ⟨.optimistic,Φ,t,sp.slot t,A.headView Φ (sp.slot t) ⊤,none,none,none⟩
  unfold AC.optimistic
  dsimp only
  split <;> split_ifs <;> first
    | exact .of_eq (by first | rfl | apply record)
    | refine ⟨[a], ?_, ?_⟩
      · first | rfl | rw [record]; rfl
      · intro q hq
        obtain rfl := List.mem_singleton.mp hq
        refine ⟨rfl, fun p h => ?_, fun _ h => h⟩
        cases h

private theorem ptc_regular (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (s : Nat) : PtcAppend A (AC.regular sp A Φ t s) t Φ.tree := by
  have record (U : State sp.n) (x : Node) : (AC.record sp U Φ x).tallies = U.tallies := by
    unfold AC.record; split <;> rfl
  unfold AC.regular
  dsimp only
  split <;> (try split_ifs) <;>
    refine ⟨[_], by first | rfl | rw [record]; rfl, ?_⟩ <;>
    intro q hq <;> obtain rfl := List.mem_singleton.mp hq <;>
    refine ⟨rfl, fun p h => ?_, fun _ h => h⟩ <;> cases h

private theorem ptc_tryHead (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (uniq : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, C.root = B.root → C = B) :
    PtcAppend A (AC.tryHead sp A Φ t k).1 t Φ.tree := by
  unfold AC.tryHead
  dsimp only
  split
  · exact .of_eq rfl
  split
  · exact .of_eq rfl
  have hw := ptc_walk sp A Φ t false false uniq
  split
  · exact hw
  · refine PtcAppend.trans (U := AC.receive sp _ t (.head _)) ?_
      (ptc_optimistic sp _ Φ t) (fun _ hx => (optimistic_envelopes ..).symm ▸ hx)
    -- The emitted ballot only updates the tally's `emittedHead` field.
    refine ⟨[_], by rw [AC.receive_tallies]; rfl, ?_⟩
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    refine ⟨rfl, fun p hp B hB hm => ?_, fun _ h => h⟩
    exact recordedPtc_binds sp A Φ _ false _ _ hp (uniq B hB) hm

private theorem ptc_tick (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (uniq : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, C.root = B.root → C = B) :
    PtcAppend A (AC.tick sp A Φ t k).1 t Φ.tree := by
  unfold AC.tick
  dsimp only
  split
  · exact .of_eq rfl
  split
  · exact ptc_tryHead sp A Φ t k uniq
  split
  · have hU : PtcAppend A (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) t
        Φ.tree := by
      split
      · exact .of_eq rfl
      · exact ptc_regular ..
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    split
    · exact hU.trans (ptc_walk sp U Φ t false true uniq) fun _ hx => hx
    · exact hU
  · exact .of_eq rfl

private theorem ptc_proposal (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (uniq : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, C.root = B.root → C = B) :
    PtcAppend A (AC.proposal sp A Φ t).1 t Φ.tree := by
  unfold AC.proposal
  dsimp only
  split
  · exact .of_eq rfl
  · exact ptc_walk sp A Φ t true false uniq

open Model Family CallLog

variable {ep : EpbsParams} {p : Public}

private def heldTree (L : Local ep p) : Set (Beacon p.n) := eraseBlock '' L.node.fg.tree

private theorem frame_subset_held (L : Local ep p) :
    (eraseFrame (Goldilocks.Node.frame L.node)).tree ⊆ heldTree L := by
  rintro _ ⟨B,hB,rfl⟩
  exact ⟨B,hB.1,rfl⟩

private abbrev LocalAppend (L U : Local ep p) (t : Time) :=
  PtcAppend L.node.ac U.node.ac t (heldTree U) ∧ heldTree L ⊆ heldTree U

private theorem localAppend_eq {L U : Local ep p} {t : Time}
    (ht : U.node.ac.tallies = L.node.ac.tallies)
    (hb : U.node.fg.blocks = L.node.fg.blocks) : LocalAppend L U t := by
  refine ⟨.of_eq ht, ?_⟩
  rintro _ ⟨B,hB,rfl⟩
  exact ⟨B, (congrFun hb B.root).trans (show L.node.fg.blocks B.root = some B from hB), rfl⟩

private theorem localAppend_trans {L U W : Local ep p} {t : Time}
    (h : LocalAppend L U t) (h' : LocalAppend U W t)
    (hm : U.node.ac.envelopes ⊆ W.node.ac.envelopes) : LocalAppend L W t :=
  ⟨(h.1.weaken h'.2).trans h'.1 hm, fun _ hx => h'.2 (h.2 hx)⟩

private theorem frame_unique (L : Local ep p) :
    let Φ := eraseFrame (Goldilocks.Node.frame L.node)
    ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, C.root = B.root → C = B := by
  intro Φ B hB C hC hr
  exact erased_frame_root_unique L C hC B hB hr

private theorem ptc_onMessage (L : Local ep p) (m : Message p.n) :
    LocalAppend L (Family.transition L (Goldilocks.Node.onMessage L.key L.node L.time m))
      L.time := by
  let sp := params L
  let Φ := eraseFrame (Goldilocks.Node.frame L.node)
  let A := AC.receive sp (eraseState L.node.ac) L.time m
  let U := AC.optimistic sp A Φ L.time
  refine ⟨?_, fun _ hx => hx⟩
  change PtcAppend L.node.ac (AC.tryHead sp U Φ L.time L.key).1 L.time (heldTree L)
  apply PtcAppend.weaken (tree := Φ.tree) _ (frame_subset_held L)
  refine PtcAppend.trans (U := U) ?_
    (ptc_tryHead sp U Φ L.time L.key (frame_unique L)) ?_
  · refine PtcAppend.trans (U := A) (.of_eq (AC.receive_tallies ..)) (ptc_optimistic ..) ?_
    exact fun _ hx => (optimistic_envelopes ..).symm ▸ hx
  · exact fun _ hx => (tryHead_envelopes ..).symm ▸ hx

private theorem ptc_onBlock (L : Local ep p) (B : Beacon p.n) :
    LocalAppend L (Family.transition L (Goldilocks.Node.onBlock L.key L.node L.time B)) L.time := by
  classical
  simp only [Goldilocks.Node.onBlock]
  split
  · exact localAppend_eq rfl rfl
  split
  · exact localAppend_eq rfl rfl
  · rename_i fg hfg
    let M := {L with node := {L.node with fg := fg}}
    let Φ := eraseFrame (Goldilocks.Node.frame M.node)
    let A := eraseState L.node.ac
    let C := eraseBlock B
    let U := if ∃ D u, (D,u) ∈ A.blocks ∧ D.root = C.root then A else
      {A with blocks := (C,L.time) :: A.blocks}
    let W := AC.optimistic (params L) U Φ L.time
    change PtcAppend L.node.ac (AC.tryHead (params L) W Φ L.time L.key).1 L.time
      (heldTree M) ∧ heldTree L ⊆ heldTree M
    refine ⟨?_, ?_⟩
    · apply PtcAppend.weaken (tree := Φ.tree) _ (frame_subset_held M)
      refine PtcAppend.trans (U := W) ?_ (ptc_tryHead (params L) W Φ L.time L.key
        (frame_unique M)) ?_
      · refine PtcAppend.trans (U := U) (.of_eq ?_) (ptc_optimistic ..) ?_
        · dsimp only [U]; split <;> rfl
        · exact fun _ hx => (optimistic_envelopes ..).symm ▸ hx
      · exact fun _ hx => (tryHead_envelopes ..).symm ▸ hx
    · rintro _ ⟨C,hC,rfl⟩
      obtain ⟨hn, he⟩ := store_onBlock_blocks hfg
      change L.node.fg.blocks C.root = some C at hC
      have hne : C.root ≠ B.root := by
        intro heq
        rw [heq, hn] at hC
        cases hC
      exact ⟨C, by
        change fg.blocks C.root = some C
        rw [he, Function.update_of_ne hne, hC], rfl⟩

/-- What an event at time `t` makes of `L`: its clock is at `t` and its tallies are appended. -/
private abbrev AtAppend (t : Time) (L U : Local ep p) : Prop := U.time = t ∧ LocalAppend L U t

/-- A state change at `t` that keeps the tallies and the blocks. -/
private theorem AtAppend.keep {L U W : Local ep p} {t : Time} (h : AtAppend t L U)
    (ht : W.node.ac.tallies = U.node.ac.tallies) (hb : W.node.fg.blocks = U.node.fg.blocks)
    (hm : U.node.ac.envelopes ⊆ W.node.ac.envelopes := by exact fun _ h => h)
    (hW : W.time = U.time := by rfl) : AtAppend t L W :=
  ⟨hW.trans h.1, localAppend_trans h.2 (localAppend_eq ht hb) hm⟩

/-- **Every step of a node at `t` appends backed tallies of time `t`**; its tick is at `t`. -/
private theorem ptc_log (t : Time) (L₀ L : Local ep p) :
    LogDutyInv L₀ (DutyAt t) AnyObj fun U _ => AtAppend t L U where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain h := h.keep rfl rfl
  start u hu h := h.keep rfl rfl (hW := (hu u (.inr rfl)).trans h.1.symm)
  step {M _ _ _} s h := by
    cases s with
    | message o m =>
      obtain ⟨rfl, h⟩ := h
      exact ⟨rfl, localAppend_trans h (ptc_onMessage M m) (receipts_message M o m).2.1⟩
    | attestation o a => exact h.keep rfl (Goldilocks.Store.onAttestation_fields M.node.fg a).1
    | block o ds B d =>
      obtain ⟨rfl, h⟩ := h
      exact ⟨rfl, localAppend_trans h (ptc_onBlock (declared M d) B)
        fun _ hx => (onBlock_envelopes (declared M d) B).symm ▸ hx⟩
    | _ => exact h.keep rfl rfl
  own {M _ _ _ _} s hd h := by
    have hF := frame_subset_held M
    cases s with
    | tick u =>
      obtain rfl := hd u (.inl rfl)
      have hT := ptc_tick (params M) (eraseState M.node.ac) _ u M.key (frame_unique M)
      exact ⟨h.1, localAppend_trans h.2 ⟨hT.weaken hF, fun _ hx => hx⟩
        fun _ hx => (tick_envelopes ..).symm ▸ hx⟩
    | proposal =>
      obtain ⟨rfl, h⟩ := h
      have hT := ptc_proposal (params M) (eraseState M.node.ac) _ M.time (frame_unique M)
      exact ⟨rfl, localAppend_trans h ⟨hT.weaken hF, fun _ hx => hx⟩
        (step_payload_mono (sp := params M) M.key M.node.ac _ M.time .proposal).1⟩
    | _ => exact h.keep rfl rfl

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}

private theorem ptc_event {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    (v : V) (i : Nat) :
    LocalAppend (Reads.atCut r v i) (Reads.atCut r v (i + 1)) (evtTime r i) :=
  (ptc_log (evtTime r i) (Reads.atCut r v i) (Reads.atCut r v i)).next_cut_valid hv
    (Q := fun U _ => LocalAppend (Reads.atCut r v i) U (evtTime r i))
    ((digestsOk_iff _ _).mpr fun _ _ _ => trivial) (fun h => h.2) (localAppend_eq rfl rfl)
    (fun _ => ⟨rfl, localAppend_eq rfl rfl⟩) (fun _ => ⟨rfl, localAppend_eq rfl rfl⟩)
    (fun _ _ _ _ _ => trivial) (localAppend_eq rfl rfl)

private theorem new_tally (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    (v : V) {i : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt ⟨E, ρ⟩ v i) :
    q.time = ρ.cutTime (i+1) ∧ PtcBacked q (Reads.atCut ⟨E, ρ⟩ v (i+1)).node.ac ∧
      q.frame.tree ⊆ heldTree (Reads.atCut ⟨E, ρ⟩ v (i+1)) := by
  obtain ⟨qs, heq, hnew⟩ := (ptc_event (r := ⟨E, ρ⟩) hv v i).1
  dsimp only [Reads.talliesAt] at hq
  rw [heq, List.length_append, Nat.add_sub_cancel, List.take_append_of_le_length (le_refl _),
    List.take_length] at hq
  exact hnew q (List.mem_reverse.mp hq)

-- Callers pass `hi`, which the proof does not need.
set_option linter.unusedVariables false in
/-- A tally's frame need not survive pruning, but its blocks stay in the local FG store. -/
theorem tally_frame_retained (ρ : Run (epbsFamily ep) E) (hv : ρ.ExecutionValid)
    (v : V) (i : Nat) (hi : i < ρ.events.length) (q : Tally (Fintype.card V))
    (hq : q ∈ Reads.talliesAt ⟨E, ρ⟩ v i) :
    q.time = ρ.cutTime (i+1) ∧
      q.frame.tree ⊆ eraseBlock '' (Reads.atCut ⟨E, ρ⟩ v (i+1)).node.fg.tree :=
  let h := new_tally ρ hv v hq
  ⟨h.1, h.2.2⟩

end Consensus.EpbsGoldilocks

end
