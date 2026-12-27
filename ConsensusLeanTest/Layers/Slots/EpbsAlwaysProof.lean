module
public import ConsensusLeanTest.Layers.Slots.EpbsAlways
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Check.Small
import ConsensusLeanTest.Layers.Finality.Glue
import ConsensusLeanTest.Layers.Slots.EpbsBlocks
import ConsensusLeanTest.Layers.Slots.EpbsClock
import ConsensusLeanTest.Layers.Slots.EpbsLedger
import ConsensusLeanTest.Layers.Slots.EpbsShows
import ConsensusLeanTest.Layers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LedgerPrefix
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Reductions.Safety
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.LocalReadPoint.Main
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # What today's ePBS engine guarantees on every run: the proof

* **Nested:** what a node shows is the common part of the record that counts and of the head, and
  both extend the root (`shownRead`).
* **Monotone:** the root of a node only climbs (`later_cuts`).
* **Accountable:** two roots that conflict were finalized on chains that the two readers have. By
  the finality level a third of the validators has offended on these chains (`accountable_on`), and
  the readers have seen all votes on them (`attestation_in_view`). -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

section
variable [Nonempty V]

/-- The state of an honest node at a cut is in order. -/
private theorem good_now (hc : Clean r) {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hh : r.2.point.HonestAt v (r.2.cutTime i)) : Good (r := r) (r.2.cutTime i) (cutAt r v i) :=
  good_atCut hc.exec hi (cutTime_pos hc.exec hi) (fun _ hk => (event_side hc.exec hi (hk.trans_le hi)).1 hk) hh

/-- A node has its finalized block. -/
private theorem final_mem {t : Time} {m : Moment r} (g : Good t m) : m.fg.F ∈ m.fg.tree := (Goldilocks.Store.cache_invariants _ _ _ _ g.fine.reach).1

/-- Readers have the parent of a common block in common. -/
private theorem common (hc : Clean r) {u v : V} {i j : Nat} (hi : i ≤ r.2.events.length) (hj : j ≤ r.2.events.length) (hu : r.2.point.HonestAt u (r.2.cutTime i)) (hv : r.2.point.HonestAt v (r.2.cutTime j)) :
    ∀ B ∈ (Reads.atCut r u i).node.ac.blocks.map Prod.fst, B ∈ (Reads.atCut r v j).node.ac.blocks.map Prod.fst → ∀ p, B.parent = some p →
      ∃ C ∈ (Reads.atCut r u i).node.ac.blocks.map Prod.fst, C ∈ (Reads.atCut r v j).node.ac.blocks.map Prod.fst ∧ C.root = p ∧ C.slot < B.slot := by
  intro B hB hB' p hp
  obtain ⟨P, hP, hPr, hlt⟩ := retained_parent r u i hB hp
  obtain ⟨Q, hQ, hQr, -⟩ := retained_parent r v j hB' hp
  obtain rfl := (sound hc).coherent.1 ((good_now hc hi hu).honest hP) ((good_now hc hj hv).honest hQ) (hPr.trans hQr.symm)
  exact ⟨eraseBlock P, eraseBlock_mem_retained r u i hP, eraseBlock_mem_retained r v j hQ, hPr, hlt⟩

variable [Ordered r]

/-- A finalized block below a block of another node is one of its blocks. -/
private theorem held_of (hc : Clean r) {u v : V} {i j : Nat} (hi : i ≤ r.2.events.length) (hj : j ≤ r.2.events.length) (hu : r.2.point.HonestAt u (r.2.cutTime i)) (hv : r.2.point.HonestAt v (r.2.cutTime j))
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v j).node.fg.tree) (h : (⟨(Reads.atCut r u i).node.fg.F.root⟩ : Name r) ≤ ⟨B.root⟩) :
    (Reads.atCut r u i).node.fg.F ∈ (Reads.atCut r v j).node.fg.tree ∧ Goldilocks.Anc (Reads.atCut r v j).node.fg.tree (Reads.atCut r u i).node.fg.F B := by
  have g := good_now hc hj hv
  have g' := good_now hc hi hu
  obtain ⟨A, hA, e, hAB⟩ := (g.isStore.below_iff (sound hc) hB).1 h
  obtain rfl : A = (Reads.atCut r u i).node.fg.F := (sound hc).coherent.1 (g.honest hA) (g'.honest (final_mem g')) e
  exact ⟨hA, hAB⟩

/-- **The final ledger follows the finalized block of the node.** -/
theorem finalRead : FinalRead r := by
  intro _ hc u v i j hi hj hu hv
  have g := good_now hc hj hv
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := held_of hc hi hj hu hv (final_mem g) (open_le.1 h)
    exact finalized_ledger_prefix r u v i j (sound hc).coherent (good_now hc hi hu).honest g.honest h1 h2
  · obtain ⟨D, hD, e⟩ := shown_has hc hj hv
    have e' : (shown r v j).block = ⟨D.root⟩ := Slots.Name.ext e.symm
    obtain ⟨h1, -⟩ := held_of hc hi hj hu hv hD (e' ▸ block_le h)
    change Family.out (Reads.atCut r u i) .finalized <+: Family.out (Reads.atCut r v j) .confirmed
    rw [out_confirmed_eq, out_eq_canonical r u i .finalized ⟨(Reads.atCut r u i).node.fg.F.root, .pending⟩ rfl (fun _ _ ht => nomatch congrArg Node.status ht)]
    refine compare_retained_ledgers r u v i j (b := confirmedReadAtCut r v j) (eraseBlock_mem_retained r u i (final_mem (good_now hc hi hu))) (eraseBlock_mem_retained r v j h1) rfl (common hc hi hj hu hv) ?_
    exact ancestry_in hc ⟨hj, hv⟩ (Ψ := ⟨eraseBlock '' (Reads.atCut r v j).node.fg.tree, _, _⟩) (fun B hB => ⟨B, hB, g.fine.plain B hB⟩) (localReadPoint.held r hc.exec v j ⟨hj, hv⟩) h

/-- The final ledger is a prefix of the confirmed one. -/
private theorem final_nested (hc : Clean r) : (reads r.2).Nested .finalized .confirmed :=
  fun v i hi hh => (finalRead hc v v i i hi hi hh hh).2 (root_shown hc hi hh)

/-- An honest node takes nothing back from its final ledger. -/
private theorem final_monotone (hc : Clean r) : (reads r.2).Monotone .finalized 0 := by
  intro v i j hi hij hj hh hh'
  have g := good_now hc hi.1 hh
  have g' := good_now hc hj.1 hh'
  exact (finalRead hc v v i j hi.1 hj.1 hh hh').1 ((later_cuts hc.exec v hij).root_le g'.honest (final_mem g') (final_mem g))

/-- Two slashable votes for finality conflict. -/
private theorem conflict {x x' : (protoOf (epbsFamily ep) r.1).Object} {y y' : Goldilocks.FG.Att (pubOf r.1).n} (hx : x.msg = .data (.fg y)) (hx' : x'.msg = .data (.fg y')) (hs : Goldilocks.FG.slashable y y') :
    (protoOf (epbsFamily ep) r.1).conflicts x x' = true := by
  obtain ⟨a, m, cs⟩ := x
  obtain ⟨a', m', cs'⟩ := x'
  obtain rfl : m = _ := hx
  obtain rfl : m' = _ := hx'
  exact decide_eq_true hs

/-- A reader has seen all votes on the chains that its node knows. -/
private theorem seen_votes (hc : Clean r) {v : V} {i : Nat} (hi : i ≤ r.2.events.length) (hh : r.2.point.HonestAt v (r.2.cutTime i)) {c : Name r} (hcK : ∃ C ∈ (Reads.atCut r v i).node.fg.tree, C.root = c.root)
    {a : Goldilocks.FG.Att (Fintype.card V)} (ha : a ∈ Reading.onChain c) : ∃ x ∈ r.2.ViewIdx v i, r.2.signerOf x = some (r.2.key a.val) ∧ x.msg = .data (.fg a) := by
  have g := good_now hc hi hh
  obtain ⟨b, B, hb, ⟨hB, e⟩, ha⟩ := ha
  obtain ⟨C, hC, e'⟩ := hcK
  obtain rfl : c = ⟨C.root⟩ := Slots.Name.ext e'.symm
  obtain ⟨A, hA, e2, -⟩ := (g.isStore.below_iff (sound hc) hC).1 hb
  obtain rfl := (sound hc).coherent.1 (g.honest hA) hB (e2.trans e.symm)
  exact FGProjection.RunCuts.attestation_in_view r.2 (card_pos v) v i hA ha

/-- **Two final ledgers that conflict convict a third of the validators.** -/
private theorem final_accountable (hc : Clean r) : Accountable (1 / 3) r.2 .finalized := by
  classical
  intro u v i j hi hj hu hv
  have g := good_now hc hi.1 hu
  have g' := good_now hc hj.1 hv
  by_cases one : OneChain (⟨(Reads.atCut r u i).node.fg.F.root⟩ : Name r) ⟨(Reads.atCut r v j).node.fg.F.root⟩
  · exact .inl (one.imp (fun h => (finalRead hc u v i j hi.1 hj.1 hu hv).1 (open_le.2 h))
      (fun h => (finalRead hc v u j i hj.1 hi.1 hv hu).1 (open_le.2 h)))
  right
  -- both roots were finalized on chains that the readers have
  obtain ⟨b, hb, h, hf⟩ := (g.isStore.root_final (sound hc)).resolve_left fun e => one (.inl (.inr (.inl e)))
  obtain ⟨b', hb', h', hf'⟩ := (g'.isStore.root_final (sound hc)).resolve_left fun e => one (.inr (.inr (.inl e)))
  let K (w : V) (k : Nat) : Set (Name r) := {c | ∃ C ∈ (Reads.atCut r w k).node.fg.tree, C.root = c.root}
  have down : ∀ {w k t}, Good (r := r) t (cutAt r w k) → ∀ b ∈ K w k, ∀ a ≤ b, a ∈ K w k := by
    rintro w k t g b ⟨C, hC, e⟩ a h
    obtain rfl : b = ⟨C.root⟩ := Slots.Name.ext e.symm
    obtain ⟨A, hA, e, -⟩ := (g.isStore.below_iff (sound hc) hC).1 h
    exact ⟨A, hA, e⟩
  have key := Finality.accountable_on Finality.conflictShows Finality.twoThirdsMeet (Reading.rules (sound hc))
    (A := K u i ∪ K v j) (fun b hb a ha => hb.imp (down g b · a ha) (down g' b · a ha))
    (.inl ⟨b, hb, rfl⟩) (.inr ⟨b', hb', rfl⟩) hf hf' one
  have seen : ∀ c ∈ K u i ∪ K v j, ∀ a ∈ Reading.onChain c, ∃ x ∈ r.2.ViewIdx u i ∪ r.2.ViewIdx v j, r.2.signerOf x = some (r.2.key a.val) ∧ x.msg = .data (.fg a) := fun c hcK a ha =>
    hcK.elim (fun h => (seen_votes hc hi.1 hu h ha).imp fun _ h => ⟨.inl h.1, h.2⟩) (fun h => (seen_votes hc hj.1 hv h ha).imp fun _ h => ⟨.inr h.1, h.2⟩)
  have h3 : Fintype.card V ≤ 3 * (convicted r.2.Slashable (r.2.ViewIdx u i ∪ r.2.ViewIdx v j)).card := by
    rw [Nat.card_eq_fintype_card] at key
    refine key.trans (Nat.mul_le_mul_left 3 ?_)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro w ⟨c, hcK, c', hcK', n, T, T', hne, ⟨a, ha, p, hp, e⟩, a', ha', e'⟩
    obtain ⟨e0, e3⟩ := Prod.mk.inj e
    obtain rfl : r.2.key a.val = w := e0.symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e3
    obtain ⟨e1, e4⟩ := Prod.mk.inj e'
    obtain ⟨e2, rfl⟩ := Prod.mk.inj e4
    obtain ⟨x, hx, s, m⟩ := seen _ hcK _ ha
    obtain ⟨x', hx', s', m'⟩ := seen _ hcK' _ ha'
    have hs : Goldilocks.FG.slashable a a' := ⟨r.2.key.injective e1, .inl ⟨p, by rw [hp]; exact List.mem_singleton_self _, e2.symm, fun e => hne (by rw [← e])⟩⟩
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, x', hx', s, ?_, conflict m m' hs⟩)
    exact s'.trans (congrArg some e1.symm)
  have h3' : (Fintype.card V : ℚ) ≤ 3 * ((convicted r.2.Slashable (r.2.ViewIdx u i ∪ r.2.ViewIdx v j)).card : ℚ) := by exact_mod_cast h3
  rw [mul_one_div, div_le_iff₀ (by norm_num)]
  exact h3'.trans_eq (mul_comm _ _)

end

/-- **What today's ePBS engine guarantees on every clean run**, with either setting of optimistic
confirmation. -/
theorem engineAlways (hc : Clean r) : EngineAlways r := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun _ _ _ _ _ _ _ v => (hV.false v).elim, fun _ _ v => (hV.false v).elim, fun _ _ v => (hV.false v).elim⟩
  have := ordered hc
  refine ⟨fun c₁ c₂ g₁ g₂ hr h₁ h₂ => ?_, fun g hg => ?_, fun g hg => ?_⟩
  · cases c₁ <;> cases c₂ <;> cases h₁ <;> cases h₂ <;>
      first | exact final_nested hc | exact fun _ _ _ _ => List.prefix_rfl | exact absurd hr (by decide)
  · cases hg
    exact final_monotone hc
  · cases hg
    exact final_accountable hc

/-- info: 'Consensus.Layers.Slots.EpbsRun.finalRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finalRead
/-- info: 'Consensus.Layers.Slots.EpbsRun.engineAlways' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms engineAlways

end Consensus.Layers.Slots.EpbsRun
end
