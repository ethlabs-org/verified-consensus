module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Continuation.LiveWalk
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Finalized
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Invariants
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameBase
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache

public section

/-! # Finalized ancestry and viability after a hand-over

For a reader honest at `t ∈ [t_{r+k}, t_s + Δ]` whose high rows have sources below members of
labels below `s` (the classification of each row, `hlab`):

* `old_cover`: a member of a label below `s` written before `t_s + 2Δ` is below a member of the
  old family `SeededOld s` (itself, or the optimistic origin of label `s − 1` at its cut);
* `seeded_reader_old`: `F` is below a member of the old family. A held block above the whole
  family is viable: the crossing at `hmax - 1` bounds its height, and it either extends the
  high `J` or is strictly higher than the low `hj` by extending the held reset seed. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}

variable {cm : Time → Finset (Fin sp.n)} {βK : ℚ} {K : AC.CommitteeDict sp.n}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State} {g ΔF : Time}
  {T : Time} {r σ : Nat} {t₁ b : Time}

/-- **A member of a label below `s` written before `t_s + 2Δ` is below a member of the old
family**: itself for a label `≤ s − 2`; for the label `s − 1`, the origin of its label at its cut
(`HealedOrigin.below_origin`) is not a result (written at `t_s + 2Δ`), so an optimistic origin. -/
theorem old_cover (hrun : Growing.GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {s : Nat} {C : AC.Blk sp.n (List (FG.Att sp.n))} {l : Nat} {τ : Time}
    (hC : HealedOrigin tr H g r (r + sp.k - 1) C l τ) (hl : l + 1 ≤ s)
    (hτ : τ < sp.ts s + 2 * sp.Δ) (hτb : τ ≤ b) :
    ∃ O, SeededOld tr H g r b s O ∧ Anc (tr.HonestBlocksAt H) C O := by
  rcases Nat.lt_or_ge (l + 1) s with hlt | hge
  · exact ⟨C, seededOld_iff.2 (Or.inl ⟨l, hC.mono hτb, by omega⟩), .refl⟩
  obtain rfl : l = s - 1 := by omega
  obtain ⟨O, hO, hCO⟩ := hC.below_origin hrun hnc
  obtain ⟨x, k, CV, hx, hkτ, hR | hOp⟩ := originWithin_iff.1 hO
  · obtain ⟨ℓ, hu, _⟩ := hR
    have ht : tr.time k = sp.ts (s - 1 : Nat) + 6 * sp.Δ := hu.2.2.1
    have hts := AC.ts_succ (sp := sp) (s - 1)
    rw [show s - 1 + 1 = s by omega] at hts
    linarith
  · exact ⟨O, seededOld_iff.2 (Or.inr ⟨x, k, CV, hx, hOp⟩), hCO⟩

/-- **A seeded reader's finalized ancestry and viability for slot `s`**, for a reader honest
at `t ∈ [t_{r+k}, t_s + Δ]` (earlier cuts at times `≤ t`) that has called from `t_{r−k−3}` on,
whose high rows have sources below members of labels below `s` (`hlab`): `F` is below a member
of `SeededOld s`, and every held block above all members of `SeededOld s` is viable. -/
theorem seeded_reader_old
    (hS : SeededRun tr H proposer dg g ΔF T r σ t₁ b K (cm := cm) (βK := βK) (ini := ini))
    {s : Nat}
    (hs : σ + 1 ≤ s) {y : Fin sp.n} {i : Nat} {t : Time} (hdt : sp.ts (r + sp.k : Nat) ≤ t)
    (hi : ∀ k < i, tr.time k ≤ t) (hts : t ≤ sp.ts s + sp.Δ) (htb : t ≤ b) (hy : y ∈ H t)
    (hcall : ∃ c < i, ∃ ell : ACLabel (goldilocksNode sp), tr.projAC.CallAt y c ell ∧
      sp.ts (r - sp.k - 3 : Nat) ≤ tr.time c)
    (hlab : ∀ m < i, ∀ X, tr.AcceptAt y m X → ∀ a ∈ X.fgPayload,
      ∀ k < m, tr.SignAt a.val k a → a.val ∈ H (tr.time k) → ∀ c < k, ∀ C l O OV,
        HealedOrigin tr H g r (r + sp.k - 1) C l (tr.time k) →
        ∀ z, z ∈ H (tr.time c) →
        (AC.ResultAt tr.projAC z c l O OV ∨ AC.OptimisticLockAt tr.projAC z c l O OV) →
        l + 1 ≤ s) :
    (∃ O, SeededOld tr H g r b s O ∧
        Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F O) ∧
      ∀ B ∈ (tr.state y i).fg.tree, (∀ O, SeededOld tr H g r b s O →
          Anc (tr.HonestBlocksAt H) O B) →
        (tr.state y i).fg.IsViable B := by
  have hΔ := sp.toParams.hΔ
  have hk := sp.two_le_k
  have hrσ := hS.seed.timing.2.1
  have hrun := hS.run
  have hnc := hS.noColl
  have ht0 : (0 : Time) ≤ t := (ts_natCast_nonneg _).trans hdt
  have hreach := Healing.Growing.fg_reachable_at hrun ht0 hi hy
  -- the high rows, covered by members of the old family
  have hsrc := rowsCovered_of hrun hnc hS.seed.toHandoverCore hS.faulty ht0 hi htb hy
    (Q := fun C _ => ∃ O, SeededOld tr H g r b s O ∧ Anc (tr.HonestBlocksAt H) C O)
    fun m hm X hX a ha k hkm hsg hav c hck C l O OV hC z hz hO => by
      have hkt : tr.time k ≤ t := hi k (hkm.trans hm)
      exact old_cover hrun hnc hC (hlab m hm X hX a ha k hkm hsg hav c hck C l O OV hC z hz hO)
        (by linarith) (hkt.trans htb)
  have hF := Goldilocks.Store.cache_invariants _ _ _ _ hreach
  have hanc {A W} (h : Anc (tr.HonestBlocksAt H) A W) (hW : W ∈ (tr.state y i).fg.tree) :=
    held_anc_at hrun hnc ht0 hy hi h hW
  -- a member `O` above `F`: the reset seed of a low reader, else the source of the high `J`
  obtain ⟨O, hO, hFO, hOB⟩ : ∃ O, SeededOld tr H g r b s O ∧
      Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F O ∧
      ∀ B ∈ (tr.state y i).fg.tree, Anc (tr.HonestBlocksAt H) O B →
        ((tr.state y i).fg.hj ≤ Healing.Growing.HZ tr H g ∧
          Healing.Growing.HZ tr H g + 1 ≤ ((tr.state y i).fg.σ B.root).h) ∨
        (Healing.Growing.HZ tr H g + 1 ≤ (tr.state y i).fg.hj ∧
          (tr.state y i).fg.Anc (tr.state y i).fg.J B) := by
    rcases Nat.lt_or_ge (Healing.Growing.HZ tr H g) (tr.state y i).fg.hj with hhigh | hlow
    · obtain ⟨-, C, l, ⟨O, hO, hCO⟩, hJC⟩ :=
        high_justification_member hrun hnc hS.faulty ht0 hi htb hy hsrc hhigh
      exact ⟨O, hO, (Healing.Growing.honest_anc_of_store_anc_at ht0 hi hy hF.2.2.1).trans
        (hJC.trans hCO), fun B hB hOB => Or.inr ⟨hhigh, hanc (hJC.trans (hCO.trans hOB)) hB⟩⟩
    · obtain ⟨x, q, l, S, hS', hqT, hl, hFS, hSy, -⟩ :=
        low_seed_held_upTo hrun hnc hS.seed.toHandoverCore hS.agree hS.horizon ht0 hi hy htb hcall
          hlow
      refine ⟨S, seededOld_iff.2 (Or.inl ⟨_, .of_high (hqT.trans hS.horizon) hS', by omega⟩), hFS,
        fun B hB hSB => Or.inl ⟨hlow, ?_⟩⟩
      refine le_trans ?_ (Healing.h_le_of_store_anc hreach (hanc hSB hB))
      rw [Healing.Growing.σ_eq_honest_at hrun hnc ht0 hi hy (hrun.time_nonneg q)
        (fun _ h => hrun.time_mono h.le) (hrun.antitone (le_max_right _ _) hS'.1) hSy
        (HighOrigin.mem_tree hrun hnc hS')]
      exact hS'.2.2.2
  refine ⟨⟨O, hO, hFO⟩, fun B hB hold => ?_⟩
  have hB' := hOB B hB (hold O hO)
  -- the crossing at `hmax − 1` bounds the height of `B`
  have hpred : (tr.state y i).fg.hmax - 1 ≤ ((tr.state y i).fg.σ B.root).h := by
    by_contra hlt
    have := ProtocolBlocks.hj_lt_hmax_of_reachable hreach
    obtain ⟨-, -, -, -, -, ⟨X, hX, hXh⟩, -⟩ := hF
    obtain ⟨E, hE, -, hEh, C, l, ⟨O, hO, hCO⟩, hEC⟩ := high_crossing_member hrun hnc hS.faulty ht0
      hi htb hy hsrc hX (j := (tr.state y i).fg.hmax - 1) (by omega) (by omega)
    have := Healing.h_le_of_store_anc hreach (hanc (hEC.trans (hCO.trans (hold O hO))) hB)
    omega
  change _ ∨ (_ ∧ _)
  by_cases hh : (tr.state y i).fg.hmax ≤ ((tr.state y i).fg.σ B.root).h
  · exact Or.inl hh
  · exact Or.inr ⟨by omega, hB'.imp (fun _ => by omega) (·.2)⟩

end Consensus.Goldilocks.Compose.Growing

end
