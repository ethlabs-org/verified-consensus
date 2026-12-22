module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Facts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordLocks
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.PoolFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingLeaves
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.RecordLocks
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Client

public section

/-! # Provenance at bounded honest observations

Restriction retains the selected law and original origin supplier. Cache
honesty is charged at the same bounded horizon as the prefix.
-/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

variable {sp : ACParams} {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {b : Time}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- A signed row before a bounded observation names genesis or an ancestor
of an actual growing-run origin before the signing cut. -/
theorem signed_row_before (facts : Facts law labels b proposer dg H tr ini)
    {x : Fin sp.n} {k : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hk : tr.time k ≤ t) (hx : x ∈ H t) {a : FG.Att sp.n} (ha : tr.SignAt x k a) :
    ∃ E ∈ tr.HonestBlocksAt H, E.root = a.T ∧
      (E.root = sp.genesisRoot ∨
        ∃ C s, OriginBefore tr H C s k ∧ Anc (tr.HonestBlocksAt H) E C) := by
  have _ht := ht
  exact Historical.signed_row_before facts.historical (hk.trans htb)
    (facts.run.antitone hk hx) ha

/-- Cache provenance in the original historical universe, with the held
observation and the origin horizon kept separate. -/
theorem held_caches_on_chain (facts : Facts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
    OnOriginChainWithin tr H (tr.state y i).fg.F b ∧
      OnOriginChainWithin tr H (tr.state y i).fg.J b := by
  exact Historical.held_caches_on_chain facts.historical ht htb hi hy

/-- Held locks lie below actual origins before the held cut. -/
theorem held_locks_on_chain (facts : Facts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t)
    {l : AC.Lock} (hl : l ∈ (tr.state y i).ac.locks) :
    ∃ L ∈ (tr.state y i).fg.tree, L.root = l.block ∧ OnOriginChainWithin tr H L b := by
  have h := RecordLocks.good_iff.1
    (held_good_state facts.run facts.coherent facts.store ht htb hi hy)
  obtain ⟨L, hL, hr, C, hC, hLC⟩ := RecordLocks.lockOK_iff.1 (h.2 l hl)
  exact ⟨L, hL, hr, onOriginChainWithin_iff.2 (Or.inr
    ⟨C, l.slot, (originBefore_of_upTo facts.run hC).within
      (fun k hk => (hi k hk).trans htb),
      hLC.mono (RunTrace.honestBlocks_upTo_subset facts.run.time_mono ht)⟩)⟩

/-- A signed row retains its actual bounded source store and named entry.
The source is genesis or below an origin preceding the signing cut. -/
theorem signed_source_entry (facts : Facts law labels b proposer dg H tr ini)
    {x : Fin sp.n} {k : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hk : tr.time k ≤ t) (hx : x ∈ H t) {a : FG.Att sp.n} (ha : tr.SignAt x k a) :
    ∃ D E, D ∈ (tr.state x k).fg.tree ∧ E ∈ (tr.state x k).fg.tree ∧
      E.root = a.T ∧ (tr.state x k).fg.Anc E D ∧
      ((tr.state x k).fg.σ E.root).h = ((tr.state x k).fg.σ D.root).h ∧
      ((tr.state x k).fg.σ E.root).Th = E.root ∧
      ((tr.state x k).fg.σ D.root).Th = a.T ∧
      (D.root = sp.genesisRoot ∨
        ∃ C s, OriginBefore tr H C s k ∧ Anc (tr.HonestBlocksAt H) D C) := by
  have _ht := ht
  exact Historical.signed_source_entry facts.historical (hk.trans htb)
    (facts.run.antitone hk hx) ha

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
