module
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
public import ConsensusLeanLayers.Check.NodesTrim
public import ConsensusLeanLayers.Optimistic.NodesBacked
public import ConsensusLeanLayers.Slots.TodayRunAssumed
public import ConsensusLeanLayers.Slots.TodayRunQuorum
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.QuorumFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.CertsAgree
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignedRows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.RunMap
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.GoldilocksLink
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Groups
import ConsensusLeanLayers.Check.NodesPaper
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLeanLayers.Slots.TodayRunBlocks
import ConsensusLeanLayers.Slots.TodayRunEngine
import ConsensusLeanLayers.Slots.TodayRunOrder
import ConsensusLeanLayers.Slots.TodayRunSigns

public section

/-! # What enough votes decided, somebody honest signed

This is what nodes need of the quorum rule (`TodayCalls.Run.Backed`, `Optimistic.NodesBacked`). In
today's engine it follows from one fact about the run (`NoneAlone`): when an honest node first
accepts a block, those faulty by then are no quorum for it. **Who signed may turn faulty
afterwards**, so nobody has to be honest to the end, and the validator set may change.

For a fixed set both facts about the quorums follow from the number of the faulty (`noneAlone`,
`stockCounted`). -/

namespace Consensus.Layers.Slots.TodayRun

open Consensus Model Shape Blocks Goldilocks Goldilocks.AsChainShape Goldilocks.Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} {S : Setup}
  {rho : Run (compiled (goldilocks S)) E} {hn : 1 ≤ Fintype.card V} {on : Bool}

omit [DecidableEq V] in
theorem honestBy_mono {t t' : Nat} (h : t ≤ t') : honestBy rho t' ⊆ honestBy rho t :=
  fun _ hv hf => hv (rho.point.faultyAt_mono (time_le h) hf)

variable [Ordered S rho hn] {c W η : Time}

/-- **What a node holds in the end of a step was signed before.** The signer was honest then. -/
private theorem signed_before (hc : Faithful S rho on) {v : V} {t : Nat} {b : Name S rho hn}
    (hb : (run S rho hn c W η on).own v t = some b ∨
      .block b ∈ (run S rho hn c W η on).calls v t) {a : FG.Att (Fintype.card V)}
    (ha : a ∈ onChain S rho hn b) {j : Nat} (hs : (simTraceAt S rho hn).SignAt a.val j a)
    (hh : a.val ∈ honestKeysAt S rho ((simTraceAt S rho hn).time j)) :
    ∃ t' < t, rho.key a.val ∈ honestBy rho t' ∧ ∃ j, (simTraceAt S rho hn).SignAt
      (rho.ownKey (rho.key a.val)) j a ∧ (simTraceAt S rho hn).time j = time E t' := by
  have e : rho.ownKey (rho.key a.val) = a.val := rho.key.symm_apply_apply a.val
  by_cases hu : ∀ τ ≤ rho.horizon, τ ≤ time E t → rho.point.HonestAt (rho.key a.val) τ
  · obtain ⟨t', ht, i, hi, hit⟩ := att_signed S rho hn c W η hc v t b hb _ hu ha rfl
    obtain ⟨-, -, hz⟩ := call_up S rho hn ⟨hc.valid, hc.signed⟩ ⟨_, hi.choose_spec⟩
    exact ⟨t', ht, hu _ (hit ▸ hz) (time_le ht.le), i, hi, hit⟩
  · push Not at hu
    obtain ⟨τ, hτ, hτt, hf⟩ := hu
    obtain ⟨t', ht'⟩ := sign_time (u := rho.key a.val) hc (e.symm ▸ hs)
    have hz := simTraceAt_labelled_time_le S rho hn hc.valid (k := j) (by
      rw [hs.choose_spec.2]
      exact nofun)
    rw [mem_honestKeysAt_iff, min_eq_left hz, ht'] at hh
    refine ⟨t', ?_, hh, j, e.symm ▸ hs, ht'⟩
    by_contra h
    exact hf fun hf' => hh (rho.point.faultyAt_mono (hτt.trans (time_le (not_lt.1 h))) hf')

/-- The rows of the store that has just taken a block. -/
private theorem taken_rows (hc : Faithful S rho on) (hF : NoneAlone S rho hn) {v : V} {t : Nat}
    {b : Name S rho hn} (hb : (run S rho hn c W η on).own v t = some b ∨
      .block b ∈ (run S rho hn c W η on).calls v t) :
    ∃ st, ∃ B ∈ st.tree, b = ⟨B.root⟩ ∧ (reading S rho hn).IsStore st ∧
      st.CertRows fun a => ∃ j, (simTraceAt S rho hn).SignAt a.val j a ∧
        a.val ∈ honestKeysAt S rho ((simTraceAt S rho hn).time j) := by
  have hv : rho.ExecutionValid := ⟨hc.valid, hc.signed⟩
  have hrun := simTraceAt_goldilocksRun S rho hn hv
  obtain ⟨B, k, hacc, rfl, -⟩ := taken_at S rho hn hb
  have hy := simTraceAt_call_honest S rho hn hc.valid hacc
  have h0 := hrun.time_nonneg k
  have hle : ∀ q < k + 1, (simTraceAt S rho hn).time q ≤ (simTraceAt S rho hn).time k :=
    fun q hq => hrun.time_mono (by omega)
  have hB : B ∈ ((simTraceAt S rho hn).state (rho.ownKey v) (k + 1)).fg.tree := by
    have := Healing.accept_mem_from (hrun.upTo h0).toLocalRun hy
      ((RunTrace.upTo_acceptAt _).2 ⟨le_rfl, hacc⟩)
    rwa [Trace.upTo_state _ _ hle] at this
  have L := Goldilocks.TableRule.compiled_link rho hn hv hc.digests
  have rows := (hF.certRows L.local_ L.stores h0 (call_up S rho hn hv ⟨_, hacc⟩).2.2 hle hy).2
  exact ⟨_, B, hB, rfl, isStore hc h0 hle hy, rows.mono fun _ _ _ _ ⟨j, _, h⟩ => ⟨j, h⟩⟩

/-- **What enough votes decided, somebody signed for before**, while he was honest. -/
theorem decided_signed (hc : Faithful S rho on) (hF : NoneAlone S rho hn) {b : Name S rho hn}
    {p : Nat × Name S rho hn}
    (hp : (text S rho hn).record.Decided (text S rho hn).justified (counts S rho hn) b p) {v : V}
    {t : Nat} (hb : (run S rho hn c W η on).own v t = some b ∨
      .block b ∈ (run S rho hn c W η on).calls v t) :
    ∃ t' < t, ∃ u ∈ honestBy rho t', ∃ j a, (simTraceAt S rho hn).SignAt (rho.ownKey u) j a ∧
      (simTraceAt S rho hn).time j = time E t' ∧ p = (a.h, ⟨a.T⟩) := by
  obtain ⟨st, B, hB, rfl, hst, rows⟩ := taken_rows hc hF hb
  obtain ⟨a, ha, ⟨h1, h2⟩, j, hs, hh⟩ := hst.decided_row (sound hc) rows hB hp
  obtain ⟨t', ht, hu, i, hi, hit⟩ := signed_before hc hb ha hs hh
  exact ⟨t', ht, _, hu, i, a, hi, hit, Prod.ext h1.symm (Name.ext h2.symm)⟩

/-- **What enough votes decided, somebody honest signed for before**, by the rules. -/
theorem backed (hc : Faithful S rho on) (hF : NoneAlone S rho hn) :
    (run S rho hn c W η on).Backed (honestBy rho) (counts S rho hn) := by
  intro b p hp
  refine ⟨fun h => Reading.undecided_genesis (sound (hn := hn) hc) (h ▸ hp), fun v t hb => ?_⟩
  obtain ⟨t', ht, u, hu, h⟩ := decided_signed hc hF hp hb
  exact ⟨t', ht, u, hu, (signed (c := c) (W := W) (η := η) hc h).2⟩

/-- **What a chain finalized, somebody voted to finalize before**, and only because a chain that he
had then justified it (`Optimistic.NodesBacked.finalized`). -/
theorem justified_first (hc : Faithful S rho on) (hF : NoneAlone S rho hn) :
    ∀ b p, (text S rho hn).record.final b = some p → ∀ v t,
      (run S rho hn c W η on).own v t = some b ∨ .block b ∈ (run S rho hn c W η on).calls v t →
      ∃ t' < t, ∃ u, ∃ i,
        (run S rho hn c W η on).OwnFirst u t' i ∧
        let n := (run S rho hn c W η on).within u t' i
        ∃ b' ∈ n.known.chains, ((∃ L ∈ (protocol S rho hn c W η on).keeper.holds n.locks (t' / 4),
          b' ≤ L.block) ∨ b' ≤ n.known.root) ∧ b' ≠ ⊥ ∧
            (run S rho hn c W η on).SignedOn (honestBy rho) b' p := by
  intro b p hp v t hb
  obtain ⟨st, B, hB, rfl, hst, rows⟩ := taken_rows hc hF hb
  obtain ⟨a, ha, h1, j, hs, hh⟩ := hst.final_row (sound hc) rows hB hp
  obtain ⟨t', ht, hu, i, hi, hit⟩ := signed_before hc hb ha hs hh
  obtain ⟨q, hq, b', h2, h3, h4⟩ := finals_justified (c := c) (W := W) (η := η) hc
    (p := p) ⟨i, a, hi, hit, _, h1, rfl⟩
  have h5 := Reading.justifies (sound hc) h4
  have h6 := backed (c := c) (W := W) (η := η) hc hF b' p ⟨h5.1, h5.2.2, .inr (.inl h4)⟩
  exact ⟨t', ht, _, q, hq, b', h2, h3, h6.1, h6.2⟩

/-- **What nodes that confirm early need of the quorum rule.** A voter who is the whole committee
stays honest until its slot is counted. -/
theorem nodesBacked (hc : Faithful S rho true) (hF : NoneAlone S rho hn) (hW : 4 * E.ΔAC ≤ W) :
    Optimistic.NodesBacked (run S rho hn c W η true)
      (fun s => ↑((today S rho c W η).committee s)) (honestBy rho) (counts S rho hn) where
  decided := backed hc hF
  less _ _ := honestBy_mono
  finalized := justified_first hc hF
  once _ _ _ _ _ hX :=
    (casts_once hc (fun _ hk _ => (call_up S rho hn ⟨hc.valid, hc.signed⟩ hk).1) hX).2
  alone s u _ hv _ v t X _ h2 hX := by
    refine (casts_once hc (fun k hk hkt => ?_) hX).1
    have h3 := hkt.trans (time_le (E := E) h2)
    refine World.view_honest (World.voter_spec hv).2.1 (?_ : _ ≤ _ + W)
      (call_up S rho hn ⟨hc.valid, hc.signed⟩ hk).2.2
    have h4 : time E (4 * (s + 1) + 6) = time E (4 * (s + 1) + 2) + 4 * E.ΔAC := by
      unfold time
      push_cast
      ring
    have h5 : (today S rho c W η).time (s + 1) 2 = time E (4 * (s + 1) + 2) := rfl
    rw [h5]
    linarith

/-! ## For a fixed set -/

omit [Ordered S rho hn] in
include hn in
/-- The faulty, counted by their numbers. -/
theorem honest_ncard (hc : Faithful S rho on) {t : Time} (ht : t ≤ rho.horizon) :
    (honestKeysAt S rho t)ᶜ.ncard = (rho.faultyAt t).card := by
  have e := (goldilocksRunMap S rho hn ⟨hc.valid, hc.signed⟩).faulty_ncard ht
  rwa [goldilocksRunMap_honest] at e

omit [Ordered S rho hn] in
/-- **Fewer than half are faulty**: then the faulty are not two thirds. -/
theorem noneAlone (hc : Clean S rho on)
    (h : 2 * (rho.faultyAt rho.horizon).card < Fintype.card V) : NoneAlone S rho hn := by
  have := hc.quorum
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  refine Compose.Growing.SleepyKernel.faultyFail_of_two hrun fun t _ ht => ?_
  rw [honest_ncard (hn := hn) hc.toFaithful ht]
  exact (Nat.mul_le_mul_left 2 (Finset.card_le_card (rho.faultyAt_mono ht))).trans_lt h

omit [Ordered S rho hn] in
/-- **Fewer than a third are faulty**: then all facts about the quorums hold. -/
theorem stockCounted (hc : Clean S rho on)
    (h : 3 * (rho.faultyAt rho.horizon).card < Fintype.card V) : Counted S rho hn := by
  have := hc.quorum
  have hrun := simTraceAt_goldilocksRun S rho hn ⟨hc.valid, hc.signed⟩
  suffices h : QuorumFacts (simTraceAt S rho hn) (honestKeysAt S rho) rho.horizon from
    ⟨h.faulty, h.pass, h.agree, h.entry⟩
  refine quorumFacts_of_third hrun.toLocalRun fun t _ ht => ?_
  rw [honest_ncard (hn := hn) hc.toFaithful ht]
  have h1 := Nat.mul_le_mul_left 3 (Finset.card_le_card (rho.faultyAt_mono ht))
  change _ ≤ Fintype.card V - 1
  omega

/-! ## Certificates agree -/

omit [Ordered S rho hn] in
/-- No cut after the end of the run changes a state. -/
private theorem by_end (hc : Faithful S rho on) (y : Fin (Fintype.card V)) (i : Nat) :
    ∃ i', (simTraceAt S rho hn).state y i' = (simTraceAt S rho hn).state y i ∧
      i' ≤ i ∧ ∀ k < i', (simTraceAt S rho hn).time k ≤ rho.horizon := by
  induction i with
  | zero => exact ⟨0, rfl, le_rfl, nofun⟩
  | succ i ih =>
    by_cases h : (simTraceAt S rho hn).label i = none
    · obtain ⟨i', h1, h2, h3⟩ := ih
      refine ⟨i', h1.trans ?_, h2.trans i.le_succ, h3⟩
      exact (Trace.state_succ_of_not _ fun ℓ hℓ => nomatch h.symm.trans hℓ.2).symm
    · exact ⟨i + 1, rfl, le_rfl, fun k hk => (simTraceAt_time_mono S rho hn hc.valid
        (Nat.lt_succ_iff.1 hk)).trans (simTraceAt_labelled_time_le S rho hn hc.valid h)⟩

omit [Ordered S rho hn] in
/-- What a node has while it is honest, it has by the end of the run. -/
private theorem holds_by (hc : Faithful S rho on) {y : Fin (Fintype.card V)} {i : Nat} {t : Time}
    (h0 : 0 ≤ t) (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t) (h2 : y ∈ honestKeysAt S rho t) :
    ∃ i', (simTraceAt S rho hn).state y i' = (simTraceAt S rho hn).state y i ∧
      ∀ X ∈ ((simTraceAt S rho hn).state y i').fg.tree,
        (simTraceAt S rho hn).HoldsBy (honestKeysAt S rho) rho.horizon y i' X := by
  obtain ⟨i', e, hi, hz⟩ := by_end (hn := hn) hc y i
  refine ⟨i', e, fun X hX => ⟨min t rho.horizon, le_min h0 hc.valid.horizon_nonneg,
    min_le_right _ _, fun k hk => le_min (h1 k (hk.trans_le hi)) (hz k hk), ?_, hX⟩⟩
  rw [mem_honestKeysAt_iff] at h2 ⊢
  rwa [min_assoc, min_self]

omit [Ordered S rho hn] in
/-- The certificates in any two stores agree. -/
private theorem agreeing {till : Time} (hc : Faithful S rho on) (hQ : Counted S rho hn till) :
    ∀ st ∈ (reading S rho hn).stores, ∀ st' ∈ (reading S rho hn).stores, st.CertsAgreeWith st' := by
  rintro _ ⟨y, i, t, h0, h1, h2, rfl⟩ _ ⟨y', i', t', h0', h1', h2', rfl⟩
  obtain ⟨j, e, h⟩ := holds_by hc h0 h1 h2
  obtain ⟨j', e', h'⟩ := holds_by hc h0' h1' h2'
  rw [← e, ← e']
  exact ⟨fun hX hW => hQ.agree.final (h _ hX) (h' _ hW),
    fun hX hW => hQ.agree.justified (h _ hX) (h' _ hW)⟩

/-- **Finality does not rule itself out**, if no two certificates disagree. -/
theorem sole {till : Time} (hc : Faithful S rho on) (hQ : Counted S rho hn till) :
    (text S rho hn).record.Sole (text S rho hn).justified (counts S rho hn) :=
  Reading.sole (sound hc) (agreeing hc hQ)

/-- **No two blocks are justified at one height.** -/
theorem agree {till : Time} (hc : Faithful S rho on) (hQ : Counted S rho hn till)
    {b b' : Name S rho hn} {h : Nat} {J J' : Name S rho hn}
    (hb : (text S rho hn).justified b = some (h, J))
    (hb' : (text S rho hn).justified b' = some (h, J')) : J = J' :=
  Reading.pairs_sole (sound hc) (agreeing hc hQ) hb hb'

omit [Ordered S rho hn] in
/-- Blocks of one store that share height and entry count with one rule. -/
theorem same_entry {till : Time} (hc : Faithful S rho on) (hQ : Counted S rho hn till)
    {y : Fin (Fintype.card V)} {i : Nat} {t : Time} (h0 : 0 ≤ t)
    (h1 : ∀ k < i, (simTraceAt S rho hn).time k ≤ t)
    (h2 : y ∈ honestKeysAt S rho t) {W : Blk (params (E := E) S hn)}
    (hW : W ∈ ((simTraceAt S rho hn).state y i).fg.tree) :
    ((simTraceAt S rho hn).state y i).fg.SameEntryAs W := by
  obtain ⟨i', e, h⟩ := holds_by hc h0 h1 h2
  rw [← e] at hW ⊢
  have he : SameEntry (simTraceAt S rho hn) (honestKeysAt S rho) rho.horizon := @hQ.entry
  exact he.sameEntryAs h hW

/-- So a chain that has passed the height of a finalized block has this block. -/
theorem binds {till : Time} (hc : Faithful S rho on) (hQ : Counted S rho hn till) :
    (text S rho hn).record.Binds := (textValid hc).rules.binds_of (sole hc hQ)

end Consensus.Layers.Slots.TodayRun
end
