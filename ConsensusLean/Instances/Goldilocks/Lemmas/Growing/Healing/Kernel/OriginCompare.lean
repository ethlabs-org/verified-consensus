module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.OriginLabel
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.HighOriginSources
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.ResetSuppliers
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Clean.HalfCommittee
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Restart
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Compatible
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Committee
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Compatible.Later
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.TargetCompare
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut

public section

/-! # Comparing high origins from strictly earlier honest votes

Each historical lock retains its own writer. Neither writer is required to survive the other
write: for equal labels the common fault budget is read at the finite horizon; otherwise the
later label's count is read at its own write, after `c_z` by the label bound
(`cutZ_le_ts_of_highOrigin_at`).
-/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp} {g ΔF a b : Time}
variable {hold : Time}

/-- Earlier vote extension compares two bounded origins, including an origin whose
write is pending but whose label's votes all precede the induction cut. -/
theorem origins_compatible_before_at
    {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold) {k : Nat}
    (hvote : ∀ x i j B, HighOrigin tr H g x i j B → tr.time i ≤ b →
      ∀ z c e, c < k → z ∈ H (tr.time c) → tr.time c ≤ b →
        AC.VoteAt tr.projAC z c e → j < e.msg.slot →
          AC.VoteExtends (tr.HonestBlocksAt H) e.msg B)
    {x z : Fin sp.n} {i j r l : Nat} {B O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrigin tr H g x i j B) (hib : tr.time i ≤ b)
    (hact : i < k ∨ ∀ c, tr.time c < sp.ts (j + 1 : Nat) → c < k)
    (hO : HighOrigin tr H g z r l O) (hrb : tr.time r ≤ b) (hrk : r < k) :
    Compatible (tr.HonestBlocksAt H) B O := by
  have hrun := hp.run
  have hac := Compose.Growing.goldilocks_ac_projection_from hrun hp.noColl
  have hU := hac.localRun.coherent
  have hPK := fun t => AC.CommitteePAt.upTo hrun.time_mono hrun.antitone hp.committeeFacts.hP t
  have hx := hrun.antitone (le_max_right _ _) ho.1
  obtain ⟨_, D, CV, _, hfl, hBD⟩ := ProposalImpl.highOrigin_raw_head_at hrun hp.noColl ho
  have hgj := ProtocolBlocks.gbar_le_of_cutZ_le sp (hp.cutZ_le_ts_of_highOrigin_at ho)
  have hjb := (ProposalImpl.ts_le_of_fastLock_at hrun hfl).trans hib
  rcases lt_trichotomy l j with hlt | rfl | hgt
  · refine Compose.Growing.compatible_of_anc_left hU hBD (AC.fastLock_compatible_of_votes
      (hac.upTo (hrun.time_nonneg i)) _ (hPK _) hx (Nat.lt_succ_self i)
      ((AC.upTo_fastLockAt hrun.time_mono).mpr ⟨le_rfl, hfl⟩)
      (hp.committee_cs2_at hgj hjb (hrun.time_nonneg i) hib) ?_)
    intro v hv c hci e hve hs
    obtain ⟨hct, hve⟩ := AC.upTo_voteAt.mp hve
    have hv := hrun.antitone hct hv
    have hck : c < k := by
      refine hact.elim (fun hi => by omega) fun ht => ht c ?_
      obtain ⟨ellv, hcast⟩ := hve
      have htc := (Compose.Growing.cast_time_at hrun hp.noColl hv hcast).2
      rw [hs] at htc
      rw [AC.ts_succ]
      linarith [sp.toParams.hΔ]
    exact hvote z r l _ hO hrb v c e hck hv (hct.trans hib) hve (by omega)
  · obtain ⟨_, D', CV', _, hfl', hOD⟩ := ProposalImpl.highOrigin_raw_head_at hrun hp.noColl hO
    exact Compose.Growing.compatible_of_anc_both hU hBD hOD
      (AC.Growing.fastLock_same_slot hac _ hPK hp.committeeFacts.hsize hx hfl
        (hrun.antitone (le_max_right _ _) hO.1) hfl'
        (reset_syncACAt hp (hi := sp.ts (l + 1 : Nat) + sp.Δ) ((AC.le_gbar g).trans hgj))
        (d := b) (fun _ => hib) hrb
        (hp.committee_cs2_at hgj hjb ((hrun.time_nonneg i).trans hib) le_rfl))
  · refine target_compatible_later_origin_before_at hp hO (Nat.lt_succ_self r) hrb hgt
      fun v c e hcr hve hs => ?_
    obtain ⟨hv, hve⟩ := Compose.Growing.hVoteAt_iff.1 hve
    exact hvote x i j _ ho hib v c e (by omega) hv
      ((hrun.time_mono (by omega)).trans hrb) hve hs

end Consensus.Goldilocks.Healing.Growing.KernelProof

end
