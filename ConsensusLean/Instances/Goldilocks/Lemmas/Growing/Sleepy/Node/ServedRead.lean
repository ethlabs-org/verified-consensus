module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.ServedBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.ServedHead
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks under `Sleepy` with growing faults: the head at a read and the record step

The head at a read (G1, G2) and the record step (G3) under growing faults, from the dynamic
invariant `Growing.SleepyInvariantUpTo`.

The chain-generic steps of `Compose/Sleepy/Served` (`Compose/Sleepy/ServedSteps`, shared with
it: `ReadInvWith`, `head_support_at`, `record_step_of` and the read and tick machinery under them)
are applied to the prefix `tr.upTo d` with the honest set `H d`. Every node they name is honest at
`d`: the reader (honest at its cut `i`, after the read time `t`) and the validators the read
classifies, at `d = t` (the record writer at `d = tr.time i` for the record step). The chain
predicate `Ch` is the dynamic `OnOriginChainWithin` and the origin predicate `O` the dynamic
`OriginWithin`; the steps read them only as hypotheses. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- The AC service of the run through `b ≥ t` serves a read at `t` in the prefix through `t`. -/
private theorem readSync_upTo {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    {b t : Time} (hsync : SleepyServiceBefore tr H ΔF b) (ht0 : 0 ≤ t) (htb : t ≤ b) :
    ReadSyncOrService (tr.upTo t) (H t) t := by
  have h := (SleepyServiceBefore.upTo hrun hsync ht0).ac
  rw [min_eq_right htb] at h
  exact Or.inr h

/-- An older origin has a read majority when the latest slot's honest votes are delivered. -/
private theorem origin_read_majority_at {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {b : Time} (hinv : SleepyInvariantUpTo tr H b)
    (hsync : SleepyServiceBefore tr H ΔF b) {K : AC.CommitteeDict sp.n}
    (hKB : CommitteeFacts tr H K) (hBK : CommitteeBoundsFrom tr H K 0 b)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht0 : 0 ≤ t) (htb : t ≤ b) (hy : y ∈ H t)
    {R : AC.Blk sp.n (List (FG.Att sp.n))} {j q : Nat}
    (hO : OriginWithin tr H R j b) (hjq : j < q)
    (hL : (q : Int) = (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2)
    (hrd : ReadAtCut proposer dg (tr.upTo t) y i t)
    (hRt : R ∈ (Node.frame (tr.state y i)).tree) :
    (AC.voters (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).1.votes).ncard <
      2 * (AC.supporters (Node.frame (tr.state y i))
        (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).1
        (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2 R).ncard := by
  have hqt : sp.ts q + sp.Δ ≤ t := by
    have h := (latest_slot_tick_at_read (hrun.upTo ht0) hy hrd (L := q)
      (by rw [Trace.upTo_state tr y hrd.before]; exact hL)).1
    linarith [sp.toParams.hΔ]
  refine read_majority_at_read_cut hrun hnc ht0 hy hrd (Or.inl (readSync_upTo hrun hsync ht0 htb))
    hL hRt hKB (fun x k e hv hs => ?_) hqt
    (hBK.slotK q t (Nat.zero_le _) hqt htb (latestView_lt_six ht0 hL).le)
  obtain ⟨hx, ℓ, hc⟩ := hVoteAt_iff.1 hv
  have hkt := (cast_time_at hrun hnc hx hc).2
  rw [hs] at hkt
  exact hinv.vote_extends R j hO x k e hv (hkt.trans (hqt.trans htb)) (hs ▸ hjq)

/-- **The static read invariant of the prefix** through the read time `t ≥ 0`, for a reader
honest at `t` and the state before a cut `m` whose earlier cuts are at or before `t`, from the
dynamic invariant up to `b ≥ t` and the service up to `b`. -/
private theorem readInvWith_upTo {b : Time}
    (hinv : SleepyInvariantUpTo tr H b)
    {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    (hsync : SleepyServiceBefore tr H ΔF b) {y : Fin sp.n} {m : Nat} {t : Time}
    (hy : y ∈ H t) (ht0 : 0 ≤ t) (htb : t ≤ b)
    (hm : ∀ k < m, tr.time k ≤ t) :
    Compose.ReadInvWith (tr.upTo t) (H t) (fun B => OnOriginChainWithin tr H B b)
      (fun C s => OriginWithin tr H C s b) y m t
      (Compose.ReadSyncOrService (tr.upTo t) (H t) t) := by
  have hsub := upTo_subset hrun ht0
  have hst : ∀ m' ≤ m, (tr.upTo t).state y m' = tr.state y m' := fun m' hm' =>
    Trace.upTo_state tr y fun k hk => hm k (by omega)
  have hmb : ∀ k < m, tr.time k ≤ b := fun k hk => (hm k hk).trans htb
  have ⟨C, hC, hCr, hgo⟩ := hinv.record y m t ht0 hm htb hy
  refine
    { compat := fun X Y hX hY hXc hYc => compatible_upTo hrun hnc ht0 hX hY
        (OnOriginChainWithin.compatible hrun hnc hinv.origins_compatible (hsub hX) (hsub hY)
          hXc hYc)
      anc := fun A B hA hAB h => OnOriginChainWithin.of_anc hrun hnc (hsub hA) (hAB.mono hsub) h
      record := ⟨C, by rw [hst m le_rfl]; exact hC, by rw [hst m le_rfl]; exact hCr,
        onOriginChainWithin_iff.2 (hgo.imp_right fun ⟨s, hs⟩ => ⟨C, s, hs, .refl⟩)⟩
      locks := hst m le_rfl ▸ hinv.locks y m t ht0 hm htb hy
      caches := hst m le_rfl ▸ hinv.caches y m t ht0 hm htb hy
      origin := fun C s h => (originBefore_of_upTo hrun h).within hmb
      viable := fun m' hm' C s hO hC => by
        rw [hst m' hm'] at hC ⊢
        exact hinv.viable y m' t ht0 (fun k hk => hm k (by omega)) htb hy C s hO hC
      vote_extends := fun C s hO x hx k hk e hv hs => by
        have hv' := hv
        rw [RunTrace.upTo_projAC] at hv'
        obtain ⟨hkd, hv'⟩ := AC.upTo_voteAt.mp hv'
        exact voteExtends_upTo hrun hnc ht0 hx hv (hinv.vote_extends C s hO x k e
          (hVoteAt_iff.2 ⟨hrun.antitone hkd hx, hv'⟩) (hmb k hk) hs)
      sync := readSync_upTo hrun hsync ht0 htb }

/-- **G1, G2 at a read under growing faults**: the state
of a node before cut `i`, read at a time `t ∈ [0, b]` at which it is honest, at or after every
cut before `i` and at or before cut `i`, the node awake and joined at `t`: the anchor at `t` is
compatible with the record's block `R`, and `R` is at or below it, or viable with a strict majority
of the latest view's voters at `t` as supporters. For an older origin of `R` the majority is the
committee slot count of `hBK` at the latest view's slot, charged at the read time `t`, over that
slot's honest votes, which extend the origin and are delivered before the read
(`origin_read_majority_at`). -/
theorem read_head_support_at {b : Time}
    (hinv : SleepyInvariantUpTo tr H b)
    {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    (hsync : SleepyServiceBefore tr H ΔF b) {y : Fin sp.n} {i : Nat} {t : Time}
    (hy : y ∈ H t) (ht0 : 0 ≤ t) (htb : t ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b)
    (hle : ∀ k < i, tr.time k ≤ t) (hti : t ≤ tr.time i)
    (hwj : tr.awake y t ∧ tr.JoinedAt y t) {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hR : RecordAt tr y i R) :
    Compatible (Node.frame (tr.state y i)).tree
        (AC.getAnchor sp (tr.state y i).ac (Node.frame (tr.state y i)) t) R ∧
      ((Node.frame (tr.state y i)).Anc R
          (AC.getAnchor sp (tr.state y i).ac (Node.frame (tr.state y i)) t) ∨
        (R ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree ∧
          (AC.voters (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i))
              t).1.votes).ncard <
            2 * (AC.supporters (Node.frame (tr.state y i))
              (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).1
              (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2
              R).ncard)) := by
  have h := Compose.read_head_support_of (hrun.upTo ht0) (hnc.upTo _) hy
    (fun m hm _ => readInvWith_upTo hinv hrun hnc hsync hy ht0 htb hm) hle hti
    (fun _ => ⟨⟨hwj.1, le_rfl⟩, joinedAt_upTo hwj.2⟩) (R := R)
    (by rw [RecordAt, Trace.upTo_state tr y hle]; exact hR)
    (by
      intro m hm _ hrd hRm j hO hjl
      rw [RecordAt, Trace.upTo_state tr y hm] at hRm
      rw [Trace.upTo_state tr y hm] at hjl ⊢
      obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg j).trans hjl.le)
      exact origin_read_majority_at hrun hnc hinv hsync hKB hBK ht0 htb hy hO
        (by omega) hq.symm hrd hRm.1)
  rwa [Trace.upTo_state tr y hle] at h

/-- **G3 under growing faults, the record step**: at a cut of a node honest then, with every cut up
to it at a time `≤ b`, the record moves to a descendant (inside the blocks held while honest). -/
theorem record_step_at {b : Time} (hinv : SleepyInvariantUpTo tr H b)
    {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i)) (hi : ∀ k ≤ i, tr.time k ≤ b) :
    ∀ E ∈ tr.HonestBlocksAt H, E.root = (tr.state y i).ac.latestConfirmed →
      ∃ E' ∈ tr.HonestBlocksAt H, E'.root = (tr.state y (i + 1)).ac.latestConfirmed ∧
        Anc (tr.HonestBlocksAt H) E E' := by
  intro E hE hEr
  have hd : 0 ≤ tr.time i := hrun.time_nonneg i
  have hb := hd.trans (hi i le_rfl)
  have hsub := upTo_subset (d := tr.time i) hrun hd
  have hi' : ∀ k < i, tr.time k ≤ b := fun k hk => hi k hk.le
  have hst : (tr.upTo (tr.time i)).state y i = tr.state y i :=
    Trace.upTo_state tr y fun k hk => hrun.time_mono hk.le
  have ⟨C, hC, hCr, hgo⟩ := hinv.record_at_cut hrun hb hy hi'
  have hCU : C ∈ (tr.upTo (tr.time i)).HonestBlocks (H (tr.time i)) := ⟨y, hy, i, hst ▸ hC⟩
  obtain rfl : E = C := (honestBlocksAt_coherent hrun hnc).1 hE (hsub hCU) (hEr.trans hCr.symm)
  obtain ⟨E', hE', hE'r, hEE'⟩ := Compose.record_step_of (hrun.upTo hd) (hnc.upTo _) hy i
    (Ch := fun B => OnOriginChainWithin tr H B b)
    (fun X Y hX hY hXc hYc => compatible_upTo hrun hnc hd hX hY
      (OnOriginChainWithin.compatible hrun hnc hinv.origins_compatible (hsub hX) (hsub hY)
        hXc hYc))
    ⟨E, by rw [hst]; exact hC, by rw [hst]; exact hCr,
      onOriginChainWithin_iff.2 (hgo.imp_right fun ⟨s, hs⟩ => ⟨E, s, hs, .refl⟩)⟩
    (by rw [hst]; exact (hinv.caches_at_cut hrun hb hy hi').1)
    (fun C s CV hO => by
      rw [RunTrace.upTo_projAC] at hO
      exact onOriginChainWithin_iff.2 (Or.inr ⟨C, s, originWithin_iff.2 ⟨y, i, CV, hy, hi i le_rfl,
        hO.imp (fun h => ((AC.upTo_resultAt hrun.time_mono).mp h).2)
          fun h => ((AC.upTo_optimisticLockAt hrun.time_mono).mp h).2⟩, .refl⟩))
    E hCU (by rw [hst]; exact hEr)
  rw [Trace.upTo_state tr y fun k hk => hrun.time_mono (Nat.lt_succ_iff.mp hk)] at hE'r
  exact ⟨E', hsub hE', hE'r, hEE'.mono hsub⟩

end Consensus.Goldilocks.Compose.Growing

end
