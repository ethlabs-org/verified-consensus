module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalFacts
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.HistoricalProvenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.HeldRow
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy` with growing faults: the sources of rows held at a vote

At an honest slot-`(s+1)` vote, a held row whose signer was honest when it signed has a source below
an origin of label at most `s` (`vote_row_sources_at`). The signer may be faulty at the vote. A
regular origin of a greater label is written after the vote. An optimistic one of label `s + 1`
would precede the signing: each step of `HeldRow` that excludes it runs on the prefix through the
cut whose honesty it uses, the signing or the vote. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- No honest optimistic check of slot `s + 1` precedes the signing, by a validator then honest, of
a row that an honest slot-`(s+1)` voter accepted before its vote. -/
theorem no_optimistic_before_signed_row_at {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K) {s : Nat} {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    {X : AC.Blk sp.n (List (FG.Att sp.n))} {m : Nat} (hm : tr.AcceptAt y m X) (hmi : m < i)
    {a : FG.Att sp.n} {k : Nat} (hkm : k < m) (hsg : tr.SignAt a.val k a)
    (hav : a.val ∈ H (tr.time k)) {z : Fin sp.n} {c : Nat} (hz : z ∈ H (tr.time c)) (hck : c < k)
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {CV : Set (Vote sp.n)}
    (hO : AC.OptimisticLockAt tr.projAC z c (s + 1) C CV)
    (hfK : 2 * (K.committee (s + 1) ∩ (H (tr.time c))ᶜ).ncard < sp.committeeSize) : False := by
  have hmono := hrun.time_mono
  have hti0 := hrun.time_nonneg i
  have htk0 := hrun.time_nonneg k
  have hkt : tr.time k ≤ sp.ts ((s + 1 : Nat) : Int) + sp.Δ :=
    (hmono (hkm.trans hmi).le).trans (hs ▸ (cast_head_fcRoot_at hrun hnc hy hc).2)
  obtain ⟨-, -, -, hslc, -⟩ := id hO
  have hsgk := (RunTrace.upTo_signAt tr).mpr ⟨le_rfl, hsg⟩
  rcases held_row_sign_time (hrun.upTo htk0) hav hsgk (hrun.time_nonneg c) hslc (hmono hck.le)
    hkt with ⟨hT0, hct⟩ | hT
  · -- at `t_{s+1}`: a one-member committee, and the voter has a second slot-`(s+1)` vote
    change tr.time c = tr.time k at hct
    obtain ⟨u, hu, hall, j, hj, e', hv', hs'⟩ := held_row_early_count (hrun.upTo htk0)
      (hnc.upTo _) K
      (by rw [RunTrace.upTo_projAC]; exact AC.CommitteePAt.upTo hmono hrun.antitone hKB.hP _)
      hKB.hsize (hct ▸ hfK) hav hsgk hT0 (hct ▸ hz) hck
      (by rw [RunTrace.upTo_projAC]; exact (AC.upTo_optimisticLockAt hmono).mpr ⟨hmono hck.le, hO⟩)
    have hyK : y ∈ K.committee (s + 1) := by
      rw [← hs]
      exact (hKB.hGate _ hti0 y hy i (fun q hq => hmono hq.le) _).1
        (mayVote_of_castAt_at hrun hnc hy hc)
    obtain rfl : u = y := (hall y hyK).symm
    rw [RunTrace.upTo_projAC] at hv'
    obtain ⟨hjk, ℓj, hcj⟩ := AC.upTo_voteAt.mp hv'
    have := (one_vote_per_slot_at hrun hnc (hVoteAt_iff.2 ⟨hrun.antitone hjk hu, ℓj, hcj⟩)
      (hVoteAt_iff.2 ⟨hy, ℓ, hc⟩) (hs'.trans hs.symm)).1
    omega
  · -- at `t_{s+1} + Δ`: the voter's own tick there votes before the block arrives
    exact held_row_late_absurd (hrun.upTo hti0) (hnc.upTo _) hy
      (by rw [RunTrace.upTo_projAC]; exact AC.upTo_castAt.mpr ⟨le_rfl, hc⟩) hs
      ((RunTrace.upTo_acceptAt tr).mpr ⟨hmono hmi.le, hm⟩) hmi hkm hT

/-- An origin before the signing of a row that the voter accepted has a label below the vote's. -/
private theorem vote_origin_label_le_at {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K) {b : Time}
    (hBK : CommitteeBoundsFrom tr H K 0 b) {s : Nat} {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) {X : AC.Blk sp.n (List (FG.Att sp.n))} {m : Nat}
    (hm : tr.AcceptAt y m X) (hmi : m < i) {a : FG.Att sp.n} {k : Nat} (hkm : k < m)
    (hsg : tr.SignAt a.val k a) (hav : a.val ∈ H (tr.time k))
    {C : AC.Blk sp.n (List (FG.Att sp.n))} {l : Nat} (ho : OriginBefore tr H C l k) : l ≤ s := by
  obtain ⟨z, c, CV, hck, hz, hRO⟩ := originBefore_iff.1 ho
  have hti := (cast_head_fcRoot_at hrun hnc hy hc).2
  rw [hs] at hti
  have hci : tr.time c ≤ tr.time i := hrun.time_mono (by omega)
  have hΔ := sp.toParams.hΔ
  by_contra hl
  have hle : (s : Int) + 1 ≤ (l : Int) := by exact_mod_cast Nat.lt_of_not_le hl
  rcases hRO with ⟨ℓR, ⟨-, -, htR, -⟩, -⟩ | hO
  · change tr.time c = sp.ts l + 6 * sp.Δ at htR
    have hmul := mul_le_mul_of_nonneg_left hle hΔ.le
    simp only [ACParams.ts] at htR hti
    push_cast at hti
    linarith
  · obtain ⟨-, -, -, hslot, -⟩ := id hO
    change sp.slot (tr.time c) = l at hslot
    have ht0 : sp.ts l ≤ tr.time c :=
      (AC.ts_le_iff_le_slot sp (hrun.time_nonneg c) l).mpr (by rw [hslot])
    by_cases he : l = s + 1
    · subst he
      have hf := hBK.twoK (s + 1) (tr.time c) (Nat.zero_le _) ht0 (hci.trans hib) (by linarith)
      rw [hKB.hsize] at hf
      exact no_optimistic_before_signed_row_at hrun hnc hKB hy hc hs hm hmi hkm hsg hav hz hck
        hO hf
    · have hle2 : (s : Int) + 2 ≤ (l : Int) := by omega
      have hmul := mul_le_mul_of_nonneg_left hle2 hΔ.le
      simp only [ACParams.ts] at ht0 hti
      push_cast at hti
      linarith

/-- **A held row signed while honest was signed before the reader accepted its block**, while its
signer was honest. -/
theorem signed_before_accept_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    {Z : AC.Blk sp.n (List (FG.Att sp.n))} (hZ : Z ∈ (tr.state y i).fg.tree) {a : FG.Att sp.n}
    (ha : a ∈ Z.fgPayload) (hs : ∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j)) :
    ∃ m < i, tr.AcceptAt y m Z ∧ ∃ k < m, tr.SignAt a.val k a ∧ a.val ∈ H (tr.time k) := by
  obtain ⟨j, -, hsig, hjH⟩ := hs
  have hZ' : Z ∈ ((tr.upTo t).state y i).fg.tree := by
    rw [Trace.upTo_state _ y hi]; exact hZ
  rcases Compose.tree_cases (hrun.upTo ht).toLocalRun hy hZ' with rfl | ⟨m, hmi, hm⟩
  · cases ha
  replace hm := ((RunTrace.upTo_acceptAt tr).mp hm).2
  refine ⟨m, hmi, hm, ?_⟩
  by_cases hjm : j < m
  · exact ⟨j, hjm, hsig, hjH⟩
  · have havm := hrun.antitone (hrun.time_mono (Nat.le_of_not_gt hjm)) hjH
    obtain ⟨k, hkm, hk⟩ := hrun.att_unforgeable y m a (hrun.antitone (hi m hmi) hy)
      (Or.inr ⟨Z, ⟨true, hm⟩, ha⟩) havm
    exact ⟨k, hkm, hk, hrun.antitone (hrun.time_mono hkm.le) havm⟩

/-- **Sources at a vote have labels at most `s`.** At an honest slot-`(s+1)` vote, the named block
of a held row signed while honest has a source at genesis or below an origin of label at most
`s`. -/
theorem vote_row_sources_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hF : FaultyFail tr H b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) {s : Nat} {y : Fin sp.n} {i : Nat}
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hy : y ∈ H (tr.time i)) (hc : AC.CastAt tr.projAC y i ℓ e) (hs : e.msg.slot = s + 1)
    (hib : tr.time i ≤ b) :
    ∀ Z ∈ (tr.state y i).fg.tree, ∀ a ∈ Z.fgPayload,
      (∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j)) →
      ∀ B ∈ (tr.state y i).fg.tree, B.root = a.T →
        ∃ D ∈ tr.HonestBlocksAt H, Anc (tr.HonestBlocksAt H) B D ∧
          (D.root = sp.genesisRoot ∨
            ∃ C j, OriginBefore tr H C j i ∧ j ≤ s ∧ Anc (tr.HonestBlocksAt H) D C) := by
  intro Z hZ a ha hrow B hB hBr
  have facts := SleepyKernel.historical_facts hrun hnc hF
  have hti0 := hrun.time_nonneg i
  have hit : ∀ q < i, tr.time q ≤ tr.time i := fun q hq => hrun.time_mono hq.le
  obtain ⟨m, hmi, hm, k, hkm, hk, hkH⟩ := signed_before_accept_at hrun hti0 hit hy hZ ha hrow
  have hki : k < i := hkm.trans hmi
  obtain ⟨D, B', hD, hB', hr, hBD, -, -, -, ho⟩ :=
    SleepyKernel.Historical.signed_source_entry facts ((hit k hki).trans hib) hkH hk
  have sub : (tr.state a.val k).fg.tree ⊆ tr.HonestBlocksAt H := fun _ h =>
    ⟨a.val, k, tr.time k, hrun.time_nonneg k, fun q hq => hrun.time_mono hq.le, hkH, h⟩
  obtain rfl : B' = B := facts.coherent.1 (sub hB')
    ⟨y, i, tr.time i, hti0, hit, hy, hB⟩ (hr.trans hBr.symm)
  refine ⟨D, sub hD, hBD.mono sub, ho.imp_right ?_⟩
  rintro ⟨C, l, hC, hDC⟩
  obtain ⟨z, q, CV, hqk, hz, hO⟩ := originBefore_iff.1 hC
  exact ⟨C, l, originBefore_iff.2 ⟨z, q, CV, hqk.trans hki, hz, hO⟩,
    vote_origin_label_le_at hrun hnc hKB hBK hy hc hs hib hm hmi hkm hk hkH hC, hDC⟩

end Consensus.Goldilocks.Compose.Growing

end
