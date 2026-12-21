module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.S5Walk
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.S5Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Witnessed
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameKey
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.VoteFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Transfer
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Carry
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Honest
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Outage under growing faults: the restored votes

Inside lock safety's cut induction, at a vote of slot `q + 1 > r` at cut `k`, by a node honest
then, from `OutageLockInv D i` (`k ≤ i`) and receiver service from `b₁`:

* `viable_at_vote_of_lo_at` (G4 from today's rows, no longer on the INV path): under Lo, `P` is
  viable at the vote: the witness head is frozen (`honest_head_accepted_after_at`), and below the
  floor the `h_max` carrier's floor entry is above `P` with a source extended by a slot-`≤ q` vote
  (`rows_supported_at`), whose head is frozen and viable;
* `outage_s5_inner_at` (INV): root cover, or the batch walk in both Hi and Lo, with `P` viable at
  the vote by the witnessed G4 (`viable_at_vote_witnessed_at`; no G3′).
  For `q > r` the batch is every slot-`q` vote (each extends `P` by induction on the cut), counted
  at the voter's cut (`vote_extends_of_batch_at`, `faults_lt_voters`). For `q = r` the batch is the
  members of the holders `A₀` in the slot-`r` committee `K_r`: the voters honest at the vote's time
  `t_k ≤ t_r + 5Δ ≤ z` are members, classified at their cast (`holder_or_opponent`), the others are
  compromised by `z`, and `hopponentsK` counts the rest in `K_r`;
* `outage_s5_step_at` (lock safety's `hS5`) and `restored_votes_extend_at`. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- A block held below a source's entry height is below the entry, in a static run. (As
`Compose/Sleepy/Frame.lean`'s private `below_entry`.) -/
private theorem below_entry {H₀ : Set (Fin sp.n)} {tr₀ : GoldilocksTrace sp}
    (hrun : Consensus.Goldilocks.GoldilocksRun proposer dg H₀ tr₀ ini) (hnc : NoCollRun dg tr₀)
    {y : Fin sp.n} (hy : y ∈ H₀) {i : Nat} {B Ds E : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB : B ∈ (tr₀.state y i).fg.tree) (hE : E ∈ (tr₀.state y i).fg.tree)
    (hD : IsHonestSource tr₀ H₀ Ds E.root) (hDB : Compatible (tr₀.HonestBlocks H₀) Ds B)
    (hlt : ((tr₀.state y i).fg.σ B.root).h < ((tr₀.state y i).fg.σ E.root).h) :
    (tr₀.state y i).fg.Anc B E := by
  have hU := (projFG_localRun hrun hnc).coherent
  obtain ⟨x, hx, k, -, -, hED, -, -⟩ := honest_source_entry hrun hnc hD ⟨y, hy, i, hE⟩ rfl
  have hEDU : Anc (tr₀.HonestBlocks H₀) E Ds := hED.mono (fg_tree_subset_honest hx k)
  have no : ¬ Anc (tr₀.HonestBlocks H₀) E B := fun h => by
    have := (honest_held_height hrun hnc hy (honest_held_anc hrun hnc hy h hB)).1
    omega
  rcases hDB with h | h
  · exact absurd (hEDU.trans h) no
  · rcases Anc.total hU h hEDU with h' | h'
    · exact honest_held_anc hrun hnc hy h' hE
    · exact absurd h' no

variable (D : OutageLockPremises tr H proposer dg ini)

/-- The invariant at the cuts before `i` holds at the cuts before every `k ≤ i`. -/
theorem OutageLockInv.mono {i k : Nat} (h : OutageLockInv D i) (hk : k ≤ i) :
    OutageLockInv D k where
  toOutageVoteInv := h.toOutageVoteInv.mono hk
  results y k' hk' := h.results y k' (by omega)
  locks y k' t hk' := h.locks y k' t (by omega)
  sources y k' hk' := h.sources y k' (by omega)
  caches y k' t hk' := h.caches y k' t (by omega)
  viable y k' t hk' := h.viable y k' t (by omega)
  protPrev x hx c ℓ hu hb k' hck hk' := h.protPrev x hx c ℓ hu hb k' hck (by omega)
  protCover x hx c ℓ hu hb k' hck hk' := h.protCover x hx c ℓ hu hb k' hck (by omega)

/-- **INV, the inner cut induction**: from the invariant at the cuts before `i` and receiver
service from `b₁`, every vote at a cut `≤ i` of a slot after `r`, by a node honest at its cut,
extends `P`. Root cover, or the batch walk in Hi and Lo alike, with the witnessed G4
(`viable_at_vote_witnessed_at`). For `q > r` the slot-`q` votes all
extend `P` by induction and are counted at the voter's cut; for `q = r` the holders `A₀` is counted
against `(H z)ᶜ ∪ W` at `z ≥ t_k`. -/
theorem outage_s5_inner_at
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    (i : Nat) (hinv : OutageLockInv D i) :
    ∀ k ≤ i, ∀ y e, HVoteAt tr H y k e → D.r < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P := by
  have hrun := D.hrun
  have hU := D.coherent
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hki y e hv hrs
  obtain ⟨q, hs⟩ : ∃ q, e.msg.slot = q + 1 := ⟨e.msg.slot - 1, by omega⟩
  have hrq : D.r ≤ q := by omega
  have hinvk := hinv.mono D hki
  obtain ⟨hy, ℓ, hc⟩ := hVoteAt_iff.1 hv
  have hcast : AC.CastAt tr.projAC y k ℓ e := hc
  have hd := hrun.time_nonneg k
  have hcallk : tr.IsCall y k := ⟨_, projAC_callAt.1 hcast.1⟩
  have hsl := (castAt_spec_at hrun D.hnc hy hcast).2.1
  obtain ⟨hΦ, hΦU⟩ := frameIn_at hrun D.hnc hy hcast.1
  have hfr : ℓ.frame = Node.frame (tr.state y k) := frame_of_projAC_at hrun hy hcast.1
  have hFℓ : ℓ.frame.F = (tr.state y k).fg.F := by rw [hfr]; rfl
  have hL := readPoint_liveLockBlocks_compatible_at D hinvk hy hcast
    (show 0 < sp.slot (tr.time k) by rw [← hsl]; omega) .refl
  obtain ⟨htk1, htk'⟩ := cast_time_at hrun D.hnc hy hcast
  rw [hs] at htk1 htk'
  have hts := AC.ts_succ (sp := sp) q
  have hg : D.b₁ ≤ sp.ts q + sp.Δ := by
    have := ts_le_ts (sp := sp) hrq
    linarith only [this, D.hr.1]
  -- root cover
  by_cases hPF : Anc (tr.HonestBlocksAt H) D.P (tr.state y k).fg.F
  · obtain ⟨⟨Hd, hHd, hHdr, -⟩, -⟩ := cast_head_fcRoot_at hrun D.hnc hy hcast
    exact ⟨Hd, hΦU hHd, hHdr, hPF.trans (hFℓ ▸ Anc.mono hΦU (hΦ.rooted.2 Hd hHd))⟩
  have hFP : Anc (tr.HonestBlocksAt H) (tr.state y k).fg.F D.P :=
    ((hinvk.caches_at_cut le_rfl hy).1).resolve_right hPF
  -- Hi or Lo: a carried batch extending `P`, viable at the vote by the witnessed G4
  have hcarry : ∀ SX : Set (Fin sp.n), (∀ x ∈ SX, ∀ j e', HVoteAt tr H x j e' →
      e'.msg.slot = q → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P) →
      AC.CarryAt tr.projAC (tr.HonestBlocksAt H) y k e q
        {v | ∃ x ∈ SX, ∃ j e', HVoteAt tr H x j e' ∧ e'.msg = v ∧ v.slot = q} := by
    intro SX hall
    refine carryAt_after_at hrun D.hnc (hS y) hg hy hcast hs fun v hv' => ?_
    obtain ⟨x, hx, j, e', hve, rfl, hvs⟩ := hv'
    obtain ⟨Hd, hHd, hHdr, hPHd⟩ := hall x hx j e' hve hvs
    exact ⟨x, j, e', hve, rfl, hvs, Hd, hHd, hHdr, hFℓ ▸ hFP.trans hPHd⟩
  have hviab : (∃ x j e', HVoteAt tr H x j e' ∧ e'.msg.slot = q ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P) → AC.ViableAtVote ℓ e (q + 1) D.P :=
    fun ⟨x, j, e', hve, hvs, hext⟩ => viable_at_vote_witnessed_at D hinvk hy (hS y) hcast hs hrq
      hFP (Or.inr ⟨x, j, e', hve, hvs.le, hext⟩)
  rcases hrq.lt_or_eq with hrq' | rfl
  · -- `q > r`: every earlier slot-`q` vote extends `P` (induction), counted at the voter's cut
    have hall : ∀ x j e', j < k → HVoteAt tr H x j e' → e'.msg.slot = q →
        AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P := fun x j e' hjk hve hvs =>
      ih j hjk (by omega) x e' hve (by omega)
    have hBK := D.hBK (tr.time k) ⟨y, k, hy, hcallk, le_rfl⟩
    have hcount := faults_lt_voters hrun D.hnc D.facts hBK (s := q) (d := tr.time k)
      (Nat.zero_le _) (by linarith only [htk1, hts, hΔ]) le_rfl
      (by linarith only [htk', hts, hΔ])
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt hcount).ne'
    obtain ⟨-, j, e', hve, hvs⟩ := votersAt_iff.1 hx
    have hjk := (vote_cut_lt hrun D.hnc hve hvs htk1).2
    exact vote_extends_of_batch_at hrun D.hnc D.facts hBK (Nat.zero_le _) hy hcast hs le_rfl
      (hviab ⟨x, j, e', hve, hvs, hall x j e' hjk hve hvs⟩) hall
      (by
        have h := hcarry Set.univ fun x _ j e' hve hvs =>
          hall x j e' (vote_cut_lt hrun D.hnc hve hvs htk1).2 hve hvs
        simpa only [Set.mem_univ, true_and] using h)
      hL
  · -- `q = r`: the members of `A₀` in `K_r` cast and extend `P`; the other casters honest at
    -- `t_k` are members, look-back opponents or compromised by `z ≥ t_k`
    have hσ := D.hσ
    have hrk := D.hrk
    have hrK := ts_le_ts (sp := sp) hrk.2
    have hkz : tr.time k ≤ D.z := D.hzc _
      (by linarith only [htk', hts, hrK, hΔ]) ⟨y, k, hy, hcallk, le_rfl⟩
    have hA₀k : D.K.committee D.r ∩ D.A₀ ⊆ H (tr.time k) := fun x hx =>
      hrun.antitone hkz (D.hA₀ hx.2)
    have hall : ∀ x ∈ D.K.committee D.r ∩ D.A₀, ∀ j e', HVoteAt tr H x j e' →
        e'.msg.slot = D.r → AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P :=
      fun x hx j e' hve hvs =>
        hinvk.votes x j (vote_cut_lt hrun D.hnc hve hvs htk1).2 e' hve (by omega) (by omega)
          (Or.inr hx.2)
    have hcallr : ∃ x i, x ∈ H (tr.time i) ∧ tr.IsCall x i ∧
        sp.ts D.r + sp.Δ ≤ tr.time i :=
      ⟨y, k, hy, hcallk, by linarith only [htk1, hts, hΔ]⟩
    have hco := D.hopponentsK D.r (by omega) hrk.2 (honestCall_mono hcallr (by linarith only [hΔ]))
    have hSXv : ∀ x ∈ D.K.committee D.r ∩ D.A₀, ∃ j e', HVoteAt tr H x j e' ∧
        e'.msg.slot = D.r := by
      intro x hx
      obtain ⟨haw, hjn⟩ := OutageVoteInv.holder_ready_at D hx.2 hrk.1 hrk.2 hcallr
      have hxr : x ∈ H (sp.ts D.r + sp.Δ) := hrun.antitone
        (D.hzc _ (by linarith only [hrK, hΔ]) hcallr) (D.hA₀ hx.2)
      obtain ⟨j, e', hve, hvs, -⟩ := vote_of_awake_joined_at hrun D.hnc hxr
        (mayVote_of_committee D.facts.hGate (ts_add_delta_nonneg _) hxr hx.1) haw hjn
      exact ⟨j, e', hve, hvs⟩
    have hW : ∀ x j e', HVoteAt tr H x j e' → x ∈ H (tr.time k) → e'.msg.slot = D.r →
        x ∈ D.K.committee D.r ∩ (D.A₀ ∪ ((H D.z)ᶜ ∪ D.W)) := by
      intro x j e' hve _ hvs
      -- a caster honest at its cast is a member: the gate permits its vote
      obtain ⟨hxj, ℓ', hc'⟩ := hVoteAt_iff.1 hve
      have hxK : x ∈ D.K.committee e'.msg.slot :=
        (D.facts.hGate (tr.time j) (hrun.time_nonneg j) x hxj j
          (fun _ hk => hrun.time_mono hk.le) _).1 (mayVote_of_castAt_at hrun D.hnc hxj hc')
      rw [hvs] at hxK
      refine ⟨hxK, ?_⟩
      obtain ⟨hts', -⟩ := hve.ts_le_cast hrun D.hnc
      rw [hvs] at hts'
      have hjr := ts_le_ts (sp := sp) (show D.j₀ + 1 ≤ D.r by omega)
      have hj₁ := AC.ts_succ (sp := sp) D.j₀
      have hjk := (vote_cut_lt hrun D.hnc hve hvs htk1).2
      rcases D.holder_or_opponent hve (by linarith only [D.ha, hts', hjr, hj₁, hΔ])
          ((hrun.time_mono hjk.le).trans hkz) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have hWc : D.K.committee D.r ∩ (H (tr.time k))ᶜ ⊆
        D.K.committee D.r ∩ (D.A₀ ∪ ((H D.z)ᶜ ∪ D.W)) := fun x hx =>
      ⟨hx.1, Or.inr (Or.inl fun hxz => hx.2 (hrun.antitone hkz hxz))⟩
    have hcount : (D.K.committee D.r ∩ (D.A₀ ∪ ((H D.z)ᶜ ∪ D.W))).ncard <
        2 * (D.K.committee D.r ∩ D.A₀).ncard := by
      rw [Set.inter_union_distrib_left]
      have := Set.ncard_union_le (D.K.committee D.r ∩ D.A₀)
        (D.K.committee D.r ∩ ((H D.z)ᶜ ∪ D.W))
      omega
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt hco).ne'
    obtain ⟨j, e', hve, hvs⟩ := hSXv x hx
    exact vote_extends_of_counted_batch_at hrun D.hnc (D.facts.committeeTAt hrun D.hnc) hy hcast
      hs (hviab ⟨x, j, e', hve, hvs, hall x hx j e' hve hvs⟩) hA₀k hSXv hall hW hWc hcount
      (hcarry (D.K.committee D.r ∩ D.A₀) hall) hL

/-- **Lock safety's `hS5`**: compatibility past the lock lifetime, from the inner induction at
the cast cut. -/
theorem outage_s5_step_at
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC) :
    OutageS5StepAt D := by
  rw [outageS5StepAt_iff]
  intro i hinv y e hv hs
  have hrk := D.hrk
  exact (outage_s5_inner_at D hS i hinv i le_rfl y e hv (by omega)).voteCompat

/-- **INV at all cuts**: every vote of a slot after `r`, by a node honest at its cut, extends
`P`. -/
theorem restored_votes_extend_at
    (hS : ∀ y, ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    (hinv : ∀ i, OutageLockInv D i) :
    ∀ y k e, HVoteAt tr H y k e → D.r < e.msg.slot →
      AC.VoteExtends (tr.HonestBlocksAt H) e.msg D.P :=
  fun y k e hv hs => outage_s5_inner_at D hS k (hinv k) k le_rfl y e hv hs

end Consensus.Goldilocks.Compose.Growing

end
