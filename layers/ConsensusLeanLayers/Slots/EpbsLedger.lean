module
public import ConsensusLeanLayers.Slots.EpbsAgree
public import ConsensusLeanLayers.Slots.EpbsShownObligations
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.ReadPoint
import ConsensusLeanLayers.Slots.EpbsClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Safety
public import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Chain
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.LocalReadPoint.Main

public section

/-! # From the place that a node shows to the ledger that a user reads

A user reads the chain of the place that is shown, at whatever node. The library says what this
means for the ledger, in terms of ancestry among the blocks that honest nodes held. `ancestry` says
that this is the order of places. So a higher place is a later tip (`extends_mono`) and gives a
longer ledger (`read_mono`), and the transactions of a block at or below the place are in it
(`mem_read`). Users who agree on tips read a safe ledger (`ReadsAgree.readySafe`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- The state of an honest node at a cut is in order. -/
private theorem good_honest (hc : Faithful r) {v : V} {i : Nat} (h : HonestCut r v i) : Good (r := r) (r.2.cutTime i) ⟨(Reads.atCut r v i).node.ac, (Reads.atCut r v i).node.fg⟩ :=
  good_atCut hc.exec h.1 (cutTime_pos hc.exec h.1) (fun k hk => cutTime_up hc.exec (i := k + 1) hk h.1) h.2

omit [Nonempty V] in
/-- **A later tip gives a longer ledger**, also at another node. -/
theorem read_extends (hc : Faithful r) {u v : V} {i j : Nat} (hu : HonestCut r u i) (hv : HonestCut r v j) (h : RunExtends r (confirmedReadAtCut r u i) (confirmedReadAtCut r v j)) :
    (reads r.2).read Output.confirmed u i <+: (reads r.2).read Output.confirmed v j :=
  (confirmed_ledger_prefix localReadPoint).prefix r hc.exec hc.digests u v i j hu hv h

omit [Nonempty V] in
/-- **Users who agree on tips read a safe ledger.** -/
theorem ReadsAgree.readySafe (hc : Faithful r) {t₀ : Time} (h : ReadsAgree r t₀) : (reads r.2).ReadySafe (catchUp r) .confirmed t₀ :=
  ⟨fun u v i j hi hj hu hv => (h.compatible u v i j hi.2 hj.2 ⟨hi.1, hu⟩ ⟨hj.1, hv⟩).imp (read_extends hc ⟨hi.1, hu.1⟩ ⟨hj.1, hv.1⟩) (read_extends hc ⟨hj.1, hv.1⟩ ⟨hi.1, hu.1⟩),
    fun v i j hi hij hj hu hv => read_extends hc ⟨hi.1, hu.1⟩ ⟨hj.1, hv.1⟩ (h.grows v i j hij hi.2 ⟨hi.1, hu⟩ ⟨hj.1, hv⟩)⟩

variable [Ordered r]

/-- **The order of places is ancestry** among the blocks that an honest node has, if the higher place is one of them. -/
theorem ancestry_in (hc : Faithful r) {v : V} {i : Nat} (hi : HonestCut r v i) {Ψ : Frame (Fintype.card V)} (hΨ : (Reads.atCut r v i).node.fg.tree ⊆ Ψ.tree) {x y : Node} (hy : ∃ B ∈ (Reads.atCut r v i).node.fg.tree, B.root = y.root) (hle : spot r x ≤ spot r y) : Extends Ψ x y := by
  have h := good_honest hc hi
  obtain ⟨D, hD, e⟩ := hy
  obtain ⟨b, q⟩ := y
  obtain rfl : D.root = b := e
  obtain ⟨a, p⟩ := x
  suffices key : ∀ n, ∀ B ∈ (Reads.atCut r v i).node.fg.tree, B.slot = n → ∀ q, spot r ⟨a, p⟩ ≤ spot r ⟨B.root, q⟩ → Extends Ψ ⟨a, p⟩ ⟨B.root, q⟩ from key _ D hD rfl q hle
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro B hB rfl q hle
  -- from the block to a side of its payload
  have split : ∀ q, Extends Ψ ⟨B.root, .pending⟩ ⟨B.root, q⟩ := fun q => by
    by_cases hq : q = .pending
    · rw [hq]
    · exact .single ⟨B, hΨ hB, rfl, .inl ⟨rfl, rfl, hq⟩⟩
  rcases hle with ⟨e, hp⟩ | ⟨hlt, hp⟩
  · obtain rfl : a = B.root := congrArg Slots.Name.root e
    by_cases hp0 : p = .pending
    · rw [hp0]; exact split q
    · have hp : payload p = .open ∨ payload p = payload q := hp
      have : p = q := by cases p <;> cases q <;> simp_all [payload]
      rw [this]
  -- the parent of the block
  have hlt : (⟨a⟩ : Name r) < ⟨B.root⟩ := hlt
  obtain ⟨A, hA, eA, hAB⟩ := (h.isStore.below_iff (sound hc) hB).1 hlt.le
  rcases hAB.cases_tail with e | ⟨P, hAP, hPB⟩
  · exact absurd (Slots.Name.ext (eA.symm.trans (congrArg (fun C : Beacon (Fintype.card V) => C.root) e.symm))) hlt.ne
  have hP := hPB.1
  have hcov : (⟨P.root⟩ : Name r) ⋖ ⟨B.root⟩ := (Reading.covBy_iff (sound hc) (h.honest hB)).2 hPB.2.2
  have hs : P.slot < B.slot := Reading.slot_lt (sound hc) (h.honest hP) (h.honest hB) hcov.1
  obtain ⟨s, hon, hs0, hb⟩ : ∃ s : Status, (onPayload (⟨B.root⟩ : Name r) ↔ payload s = .paid) ∧ payload s ≠ .open ∧ ChildBinds P B s := by
    rcases h.fine.pays P hP B hB hPB.2.2 with e | e
    · refine ⟨.empty, ?_, nofun, hPB.2.2, hs, e⟩
      rw [onPayload_iff hc (h.is hB), e]
      exact iff_of_false (by simp) nofun
    · refine ⟨.full, ?_, nofun, hPB.2.2, hs, e⟩
      rw [onPayload_iff hc (h.is hB), e]
      exact iff_of_true rfl rfl
  refine ((ih P.slot hs P hP rfl s ?_).tail ⟨P, hΨ hP, rfl, .inr ⟨rfl, B, hΨ hB, rfl, hb⟩⟩).trans (split q)
  have hp : payload p = .open ∨ ∃ d, (⟨a⟩ : Name r) ⋖ d ∧ d ≤ ⟨B.root⟩ ∧ (onPayload d ↔ payload p = .paid) := hp
  have hle : (⟨a⟩ : Name r) ≤ ⟨P.root⟩ := (h.isStore.below_iff (sound hc) hP).2 ⟨A, hA, eA, hAP⟩
  rcases hle.eq_or_lt with e | hlt'
  · refine .inl ⟨e, ?_⟩
    by_cases hp0 : payload p = .open
    · exact .inl hp0
    obtain ⟨d, h1, h2, h3⟩ := hp.resolve_left hp0
    obtain rfl : d = ⟨B.root⟩ := h2.eq_or_lt.resolve_right (hcov.2 (e ▸ h1.1))
    rw [hon] at h3
    refine .inr ?_
    change payload p = payload s
    cases p <;> cases s <;> simp_all [payload]
  · refine .inr ⟨hlt', hp.imp_right fun ⟨d, h1, h2, h3⟩ => ⟨d, h1, ?_, h3⟩⟩
    refine (Reading.tree (sound hc) d ⟨P.root⟩ ⟨B.root⟩ h2 hcov.le).elim id fun h4 => ?_
    rcases h4.eq_or_lt with h5 | h5
    · exact h5.ge
    · exact absurd (h2.eq_or_lt.resolve_right (hcov.2 h5) ▸ hcov.1) (h1.2 hlt')

/-- Ancestry among the blocks that honest nodes held. -/
theorem ancestry (hc : Faithful r) {v : V} {i : Nat} (hi : HonestCut r v i) {x y : Node} (hy : ∃ B ∈ (Reads.atCut r v i).node.fg.tree, B.root = y.root) (hle : spot r x ≤ spot r y) : RunExtends r x y :=
  let ⟨D, hD, _⟩ := hy
  ⟨D, (good_honest hc hi).honest hD, ancestry_in hc hi (Ψ := ⟨HonestBlocks r, D, ∅⟩) (good_honest hc hi).honest hy hle⟩

/-- **A higher place is a later tip**, also at another node. -/
theorem extends_mono (hc : Faithful r) {u v : V} {i j : Nat} (hv : HonestCut r v j) (h : shown r u i ≤ shown r v j) : RunExtends r (confirmedReadAtCut r u i) (confirmedReadAtCut r v j) :=
  ancestry hc hv (localReadPoint.held r hc.exec v j hv) h

/-- **A higher place gives a longer ledger**, also at another node. -/
theorem read_mono (hc : Faithful r) {u v : V} {i j : Nat} (hu : HonestCut r u i) (hv : HonestCut r v j) (h : shown r u i ≤ shown r v j) : (reads r.2).read Output.confirmed u i <+: (reads r.2).read Output.confirmed v j :=
  read_extends hc hu hv (extends_mono hc hv h)

/-- **The ledger follows the place that is shown.** -/
theorem ledgerRead : LedgerRead r := fun hc _ _ _ _ hi hj hu hv => read_mono hc ⟨hi, hu⟩ ⟨hj, hv⟩

/-- **What a good builder's payload brings is in the ledger** of every ready reader whose place is at this payload or above it: all transactions that were available for its slot. -/
theorem mem_read (hc : Faithful r) {B : Beacon (Fintype.card V)} (hB : B ∈ HonestBlocks r) (h0 : B.slot ≠ 0) (hP : ∃ P : Envelope (Fintype.card V), P.Binds B id) (good : GoodBuilder r.2 B) {v : V} {t : Time} (hv : ReadyRead ep r v t)
    (h : (⟨⟨B.root⟩, .paid⟩ : Spot r) ≤ shown r v ((reads r.2).endCut t)) {x : Tx} (hx : Available r.2 x B.slot) : x ∈ (reads r.2).readAt Output.confirmed v t := by
  have hi : HonestCut r v (((epbsSystem ep V).trace r).endCut t) := hv.honestEndCut
  obtain ⟨A, hA, hA0, -, hxA, hAt⟩ := good.full ⟨hc.exec, hc.digests⟩ hB h0 hP hx (ancestry (x := ⟨B.root, .full⟩) hc hi (localReadPoint.held r hc.exec v _ hi) h)
  exact mem_confirmed_of_payload ⟨hc.exec, hc.digests⟩ hA hA0 hv hAt hxA

end Consensus.Layers.Slots.EpbsRun
end
