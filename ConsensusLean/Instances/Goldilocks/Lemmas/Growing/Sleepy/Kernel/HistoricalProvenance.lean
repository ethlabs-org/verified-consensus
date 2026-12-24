module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.RecordLocks
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Service
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Kernel.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client

public section

/-! # Provenance through actual historical signing cuts -/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel.Historical

open AC (ACParams Payload)

variable {sp : ACParams} {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- Genesis or an ancestor of an actual historically honest origin. -/
def Before (i : Nat) (B : (goldilocksNode sp).Blk) : Prop :=
  B.root = sp.genesisRoot ∨
    ∃ C s, OriginBefore tr H C s i ∧ Anc (tr.HonestBlocksAt H) B C

theorem before_iff {i : Nat} {B : (goldilocksNode sp).Blk} :
    Before (tr := tr) (H := H) i B ↔ B.root = sp.genesisRoot ∨
      ∃ C s, OriginBefore tr H C s i ∧ Anc (tr.HonestBlocksAt H) B C := by rfl

theorem before_mono {i j : Nat} {B : (goldilocksNode sp).Blk}
    (hij : i ≤ j) (h : Before (tr := tr) (H := H) i B) :
    Before (tr := tr) (H := H) j B :=
  h.imp_right fun ⟨C, s, hC, hBC⟩ =>
    let ⟨x, k, CV, hk, ho⟩ := originBefore_iff.1 hC
    ⟨C, s, originBefore_iff.2 ⟨x, k, CV, hk.trans_le hij, ho⟩, hBC⟩

variable {law : OnBlockLaw sp.toParams (Payload sp.n)}
  {labels : RunTrace.EventLabels (goldilocksNode sp)} {b : Time}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- A held block named by a lock that an honest reader stores is below an actual origin of the
lock's slot written before the reading cut. -/
theorem lock_origin_before_at (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t) {l : AC.Lock}
    (hl : l ∈ (tr.state y i).ac.locks) {B : (goldilocksNode sp).Blk}
    (hB : B ∈ tr.HonestBlocksAt H) (hBr : B.root = l.block) :
    ∃ C, OriginBefore tr H C l.slot i ∧ Anc (tr.HonestBlocksAt H) B C := by
  have hgood := RecordLocks.good_iff.1
    (held_good_state facts.run facts.coherent facts.store ht htb hi hy)
  obtain ⟨L, hL, hLr, C, hC, hLC⟩ := RecordLocks.lockOK_iff.1 (hgood.2 l hl)
  obtain rfl : L = B := facts.coherent.1 ⟨y, i, t, ht, hi, hy, hL⟩ hB (hLr.trans hBr.symm)
  exact ⟨C, originBefore_of_upTo facts.run hC,
    hLC.mono (RunTrace.honestBlocks_upTo_subset facts.run.time_mono ht)⟩

/-- The source of a row signed at an honest cut `k` is a block of the signer's own store: an
earlier `ac_to_fg` returned it, and the row names the entry `E` of the source's height. -/
private theorem signed_source (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {x : Fin sp.n} {k : Nat} (hkb : tr.time k ≤ b) (hx : x ∈ H (tr.time k))
    {a : FG.Att sp.n} (ha : tr.SignAt x k a) :
    ∃ j < k, ∃ ℓ D E, AC.ToFGAt tr.projAC x j ℓ D ∧
      D ∈ (tr.state x k).fg.tree ∧ E ∈ (tr.state x k).fg.tree ∧
      E.root = a.T ∧ (tr.state x k).fg.Anc E D ∧
      ((tr.state x k).fg.σ E.root).h = ((tr.state x k).fg.σ D.root).h ∧
      ((tr.state x k).fg.σ E.root).Th = E.root ∧
      ((tr.state x k).fg.σ D.root).Th = a.T := by
  have ht := facts.run.time_nonneg k
  have hr := facts.run.upTo ht
  obtain ⟨D, hc⟩ := (RunTrace.upTo_signAt tr).2 ⟨le_rfl, ha⟩
  obtain ⟨j, hkj, ℓ, hcj, hcall, _, hsrc, hfg⟩ :=
    attest_sourceWith (facts.sources _ ht) hx hc
  have hjk : j < k := by omega
  have times : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => facts.run.time_mono hq.le
  have timesj : ∀ q < j, tr.time q ≤ tr.time k := fun q hq => times q (hq.trans hjk)
  have hstk := Trace.upTo_state tr x times
  have hstj := Trace.upTo_state tr x timesj
  have hfr := (hr.cutLaw x hx j _ hcj).1
  have hΦ : FrameOK ℓ.frame := by
    rw [hfr, hstj]
    exact facts.store.frameOK x j _ ht hkb timesj hx
  have hD : D ∈ (tr.state x k).fg.tree := by
    have hd := (AC.toFG_source hΦ hsrc).1.1
    rw [hfr] at hd
    rw [← hstk, hfg]
    exact hd.1
  obtain ⟨⟨E, hE, hEr, hED, hh, hT⟩, _⟩ := facts.store.entry x k _ ht hkb times hx D hD
  have haT := createAtt_T (hr.cutLaw x hx k _ hc).1
  rw [hstk, ← hEr, hT] at haT
  rw [hstj, ← projAC_state_at facts.run (facts.run.antitone (times j hjk) hx)] at hsrc
  exact ⟨j, hjk, ℓ, D, E, ⟨projAC_callAt.2 ((Trace.upTo_callAt tr).1 hcj).2, hcall, hsrc⟩, hD, hE,
    (haT.trans hEr.symm).symm, hED, hh, hT.trans hEr.symm, haT.symm⟩

/-- Cache recursion follows the actual signature, retaining the original
trace and historical block universe at every recursive observation. -/
theorem provenance_at (facts : HistoricalFacts law labels b proposer dg H tr ini) (i : Nat) :
    (∀ t, 0 ≤ t → t ≤ b → (∀ q < i, tr.time q ≤ t) → ∀ y ∈ H t,
      Before (tr := tr) (H := H) i (tr.state y i).fg.F ∧
      Before (tr := tr) (H := H) i (tr.state y i).fg.J) ∧
    (∀ t, 0 ≤ t → t ≤ b → (∀ q < i, tr.time q ≤ t) → ∀ y ∈ H t,
      y ∈ H (tr.time i) →
      ∀ ℓ C, AC.ToFGAt tr.projAC y i ℓ C → Before (tr := tr) (H := H) i C) ∧
    (∀ x ∈ H (tr.time i), tr.time i ≤ b → ∀ a, tr.SignAt x i a →
      ∃ E ∈ tr.HonestBlocksAt H, E.root = a.T ∧ Before (tr := tr) (H := H) i E) := by
  let Reader := fun k => {p : Time × Fin sp.n //
    0 ≤ p.1 ∧ p.1 ≤ b ∧ (∀ q < k, tr.time q ≤ p.1) ∧ p.2 ∈ H p.1}
  have result := SourceProvenance.causal_provenance (tr := tr) facts.coherent
    (Before (tr := tr) (H := H)) (fun h => before_mono h)
    (fun _ _ h => before_iff.2 (Or.inl h)) Reader (fun _ r => r.val.2)
    (fun k x => x ∈ H (tr.time k) ∧ tr.time k ≤ b)
    (fun k r C => r.val.2 ∈ H (tr.time k) ∧ ∃ ℓ, AC.ToFGAt tr.projAC r.val.2 k ℓ C)
    (fun k ⟨⟨t, y⟩, ht, htb, hi, hy⟩ X hX => ⟨y, k, t, ht, hi, hy, by
      have h := facts.store.cache y k t ht htb hi hy
      rcases hX with rfl | rfl
      exacts [h.2.1, h.1]⟩)
    (fun k ⟨⟨t, y⟩, ht, htb, hi, hy⟩ X hX => (facts.cacheSigned y k t ht htb hi hy X hX).imp_right
      fun ⟨_, _, a, _, haT, j, hj, hs, hv⟩ => ⟨a, haT, j, hj, ⟨hv, (hi j hj).trans htb⟩, hs⟩)
    (by
      intro i ⟨⟨t, y⟩, ht, htb, hi, hy⟩ hF C ⟨hyi, ℓ, hpc, _, hC⟩
      have hfr := frame_of_projAC_at facts.run hyi hpc
      have hΦ : FrameOK ℓ.frame := hfr ▸ facts.store.frameOK y i t ht htb hi hy
      have sub : ℓ.frame.tree ⊆ tr.HonestBlocksAt H := by
        rw [hfr]
        exact fun _ h => ⟨y, i, t, ht, hi, hy, h.1⟩
      rw [projAC_state_at facts.run hyi] at hC
      obtain ⟨hCv, hs⟩ := AC.toFG_source_below_lock_or_finalized hΦ hC
      rcases hs with ⟨a, ha, hCa⟩ | ⟨_, D, _, hdeep⟩
      · obtain ⟨l, hl, B, hB, hBr, _, rfl⟩ := AC.mem_liveLockBlocks hΦ ha
        obtain ⟨C', hC', hBC'⟩ := lock_origin_before_at facts ht htb hi hy hl (sub hB) hBr
        exact before_iff.2 (Or.inr ⟨C', l.slot, hC',
          (Anc.mono sub (hCa.trans (AC.viableAncestor_anc hΦ hB).2)).trans hBC'⟩)
      · obtain rfl : C = ℓ.frame.F := Anc.antisymm hΦ.coherent hdeep.2.1 hCv.2.1
        rw [hfr]
        exact hF)
    (by
      intro i x ⟨hx, hib⟩ a ha
      have ht := facts.run.time_nonneg i
      have times : ∀ q < i, tr.time q ≤ tr.time i := fun q hq => facts.run.time_mono hq.le
      have sub : (tr.state x i).fg.tree ⊆ tr.HonestBlocksAt H :=
        fun _ h => ⟨x, i, _, ht, times, hx, h⟩
      obtain ⟨j, hj, ℓ, D, E, hsrc, hD, hE, haT, hED, -⟩ := signed_source facts hib hx ha
      exact ⟨j, hj, ⟨(tr.time i, x), ht, hib, fun q hq => times q (hq.trans hj), hx⟩, D, E,
        ⟨facts.run.antitone (times j hj) hx, ℓ, hsrc⟩, sub hE, haT, fun hb => before_iff.2
          (chain_of_anc facts.coherent (sub (facts.store.genesis x i _ ht hib times hx).1)
            (sub hE) (hED.mono sub) (before_iff.1 (before_mono hj.le hb)))⟩) i
  exact ⟨fun t ht htb hi y hy => result.1 ⟨(t, y), ht, htb, hi, hy⟩,
    fun t ht htb hi y hy hyi ℓ C h =>
      result.2.1 ⟨(t, y), ht, htb, hi, hy⟩ C ⟨hyi, ℓ, h⟩,
    fun x hx hib a ha => result.2.2 x ⟨hx, hib⟩ a ha⟩

/-- Cached blocks remain below actual origins even if their signers have
been compromised since the retained signatures. -/
theorem held_caches_on_chain (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b)
    (hi : ∀ k < i, tr.time k ≤ t) (hy : y ∈ H t) :
    OnOriginChainWithin tr H (tr.state y i).fg.F b ∧
      OnOriginChainWithin tr H (tr.state y i).fg.J b := by
  have convert {B} (h : Before (tr := tr) (H := H) i B) : OnOriginChainWithin tr H B b :=
    onOriginChainWithin_iff.2 ((before_iff.1 h).imp_right fun ⟨C, s, hC, hBC⟩ =>
      ⟨C, s, hC.within (fun k hk => (hi k hk).trans htb), hBC⟩)
  have h := (provenance_at facts i).1 t ht htb hi y hy
  exact ⟨convert h.1, convert h.2⟩

/-- A real signature is read at its own honest cut, not at a later holder's cut. -/
theorem signed_row_before (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {x : Fin sp.n} {k : Nat} (hkb : tr.time k ≤ b) (hx : x ∈ H (tr.time k))
    {a : FG.Att sp.n} (ha : tr.SignAt x k a) :
    ∃ E ∈ tr.HonestBlocksAt H, E.root = a.T ∧
      (E.root = sp.genesisRoot ∨
        ∃ C s, OriginBefore tr H C s k ∧ Anc (tr.HonestBlocksAt H) E C) :=
  (provenance_at facts k).2.2 x hx hkb a ha

/-- The source store and entry belong to the actual historically honest
signing call. Later readers need no continuing honesty of its signer. -/
theorem signed_source_entry (facts : HistoricalFacts law labels b proposer dg H tr ini)
    {x : Fin sp.n} {k : Nat} (hkb : tr.time k ≤ b) (hx : x ∈ H (tr.time k))
    {a : FG.Att sp.n} (ha : tr.SignAt x k a) :
    ∃ D E, D ∈ (tr.state x k).fg.tree ∧ E ∈ (tr.state x k).fg.tree ∧
      E.root = a.T ∧ (tr.state x k).fg.Anc E D ∧
      ((tr.state x k).fg.σ E.root).h = ((tr.state x k).fg.σ D.root).h ∧
      ((tr.state x k).fg.σ E.root).Th = E.root ∧
      ((tr.state x k).fg.σ D.root).Th = a.T ∧
      (D.root = sp.genesisRoot ∨
        ∃ C s, OriginBefore tr H C s k ∧ Anc (tr.HonestBlocksAt H) D C) := by
  obtain ⟨j, hj, ℓ, D, E, hsrc, hD, hE, hr, hED, hh, hT, hTD⟩ := signed_source facts hkb hx ha
  have times : ∀ q ≤ k, tr.time q ≤ tr.time k := fun q hq => facts.run.time_mono hq
  exact ⟨D, E, hD, hE, hr, hED, hh, hT, hTD, before_iff.1 (before_mono hj.le
    ((provenance_at facts j).2.1 _ (facts.run.time_nonneg k) hkb (fun q hq => times q (by omega))
      x hx (facts.run.antitone (times j hj.le) hx) ℓ D hsrc))⟩

end Consensus.Goldilocks.Compose.Growing.SleepyKernel.Historical
end
