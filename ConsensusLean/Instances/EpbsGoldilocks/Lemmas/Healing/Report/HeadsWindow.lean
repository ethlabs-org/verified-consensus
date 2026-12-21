module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.HeadsSupply
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowProposerSupply
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ProposerNodeFloorGuard
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowStatusFamily
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.RegularRead
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallFloorWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.SlowLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowPendingAnchor
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowHeldCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowSlowCarryEff
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.WindowEffectiveCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.WarmLockLines
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.WarmWindow
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocks
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.FastLocksEff
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.NextSlotWindow
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.FinalitySlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadDeadline
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WalkHeadCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.Lemmas.Tactic.Linarith

/-! # HEAD targets of a warm proposal in report_follow's window

`heads_target_proposal_of_window` with its per-cast older-split readiness supplied by
`olderSplitReady_of_window`, from the early seed (`acHealing_report_follow_of_earlySeed`), and the
seedless route (`acHealing_report_follow_of_window_warm`): the same core
(`heads_target_proposal_of_carries`) fed by the window's warm-margin inputs, each named after the
lane export that will supply it (`WarmWindowInputs`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **Honest HEADs of a warm proposal's slot target it** in report_follow's frame window, from the
early seed (`EarlySeed`) and the kept demoted locks (`KeptDemotedLockBelow`): the status domain
input at the seed is `statusDomainInput_writtenAny` and the beacon carry
`olderFastBeaconCarry_of_earlySeed`. -/
theorem heads_target_proposal_of_frameWindow {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hbH : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀) (hseed : EarlySeed r s₀)
    {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hmarg : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N)
    (hKept : KeptDemotedLockBelow r Q) :
    HeadsTargetProposal r Q := by
  have hSD := statusDomainInput_writtenAny hh hnet hbH hW hg
  obtain ⟨i', B, hB, hcastsB, hBs₀, hBk⟩ := earlySeed_iff.mp hseed
  exact heads_target_proposal_of_window hh hnet hbH hW hg hB hcastsB hBs₀ hBk hQ hmarg hQN
    (olderFastBeaconCarry_of_earlySeed hh hnet hbH hW hg le_rfl hseed hSD hQ hmarg (by omega))
    hKept (olderSplitReady_of_window hh hnet hbH hg hQ hmarg hQN)

/-- `NetService` up to `z` gives it up to any earlier `z'`. -/
private theorem netService_mono {g z z' : Time} (h : NetService r g z) (hz : z' ≤ z) :
    NetService r g z' :=
  ⟨h.deltaF, fun x i m hx hm y j hy hc hj hd => h.message x i m hx hm y j hy hc (hj.trans hz) hd,
    fun x i B hx hB y j hy hc hj hd hF => h.block x i B hx hB y j hy hc (hj.trans hz) hd hF,
    fun x i a hx ha y j hy hc hj hd => h.signedRow x i a hx ha y j hy hc (hj.trans hz) hd⟩

/-- **Main's healing report input from the early seed and the later fast-lock carry**
(`acHealing_report_follow` with its HEAD targets from `heads_target_proposal_of_frameWindow`).
The window fast-lock carry comes from the same seed (`windowFastCarry_of_seed`); the named
inputs are the early seed of each window (`seed`) and the kept demoted locks at each warm
proposal (`kept`, `KeptDemotedLockBelow`). -/
theorem acHealing_report_follow_of_earlySeed
    (seed : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      EarlySeed r s₀)
    (kept : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i Q, HonestProposal r i Q → s₀ + 2 * ep.k ≤ Q.slot → Q.slot + 1 ≤ N →
      KeptDemotedLockBelow r Q) :
    ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
        Goldilocks.Anc (HonestBlocks r) B R ∧
        ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
        ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
          e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
        slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
        ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
          Goldilocks.Anc (HonestBlocks r) R D :=
  acHealing_report_follow (fun r g b hh hnet hcatch hb s₀ N M top J hW hg hNb i Q hB hwarm hBN =>
    heads_target_proposal_of_frameWindow hh (netService_mono hnet hNb) (hNb.trans hb) hW hg
      (seed r g b hh hnet hcatch hb s₀ N M top J hW hg hNb) hB hwarm hBN
      (kept r g b hh hnet hcatch hb s₀ N M top J hW hg hNb i Q hB hwarm hBN))
    (fun r g b s₀ N M top J => windowFastCarry_of_seed
      (fun hh hnet hcatch hb hW hg hNb => seed r g b hh hnet hcatch hb s₀ N M top J hW hg hNb))

/-! ## The seedless route -/

/-- **The seedless window inputs of the node-floor route**
(`heads_target_proposal_of_frameWindow_warm_nodeFloor`): as `WarmWindowInputs`, with the proposer's
node-form floor of every warm proposal (`ProposerNodeFloorPrev`) in place of `walkHeadViable`.
`deadlineDemotedSupport` and `keptDemotedLockBelow` are those of `WarmWindowInputs`. -/
structure WarmFloorInputs (r : (epbsSystem ep V).Run) (s₀ N : Nat) : Prop where
  proposerNodeFloor : ∀ i Q, HonestProposal r i Q → s₀ + 2 * ep.k ≤ Q.slot →
    Q.slot + 1 ≤ N → ProposerNodeFloorPrev r i Q
  deadlineDemotedSupport : ∀ i Q, HonestProposal r i Q → s₀ + 2 * ep.k ≤ Q.slot → Q.slot ≤ N →
    ∀ (k : Nat), Q.slot = k + 1 →
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
    r.2.point.HonestAt y q.time →
    ∀ p : Tally (Fintype.card V), p ∈ Reads.talliesAt r (r.2.key Q.proposer) i →
    p.kind = .proposer →
    ∀ (A : State (Fintype.card V)) (ap aq : Node) (dp dq : Node → Prop),
    WalkInput (Family.params (Reads.atCut r y j)) q false A → CastState r y j q h A →
    p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
    Goldilocks.FrameOK q.frame → BoundTree q.frame.tree →
    AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q →
    Q ∈ q.frame.viableHeads →
    (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) →
    ∀ L ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.ac.locks, L.slot < k →
      effTarget r L ≠ L.target → RunExtends r ap L.target →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card
  keptDemotedLockBelow : ∀ i Q, HonestProposal r i Q → s₀ + 2 * ep.k ≤ Q.slot →
    Q.slot + 1 ≤ N → KeptDemotedLockBelow r Q

/-- **The two demoted-lock inputs of the node-floor route**: `WarmFloorInputs` without its
proposer floor, which `proposerNodeFloorPrev_of_window` supplies in the window. -/
structure WarmDemotedInputs (r : (epbsSystem ep V).Run) (s₀ N : Nat) : Prop where
  deadlineDemotedSupport : ∀ i Q, HonestProposal r i Q → s₀ + 2 * ep.k ≤ Q.slot → Q.slot ≤ N →
    ∀ (k : Nat), Q.slot = k + 1 →
    ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
    q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
    r.2.point.HonestAt y q.time →
    ∀ p : Tally (Fintype.card V), p ∈ Reads.talliesAt r (r.2.key Q.proposer) i →
    p.kind = .proposer →
    ∀ (A : State (Fintype.card V)) (ap aq : Node) (dp dq : Node → Prop),
    WalkInput (Family.params (Reads.atCut r y j)) q false A → CastState r y j q h A →
    p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
    Goldilocks.FrameOK q.frame → BoundTree q.frame.tree →
    AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
      ((Family.params (Reads.atCut r y j)).slot q.time) Q →
    Q ∈ q.frame.viableHeads →
    (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
      ReadyPayload C A.holds (fun E => ∃ τ < q.time,
        (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) →
    ∀ L ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.ac.locks, L.slot < k →
      effTarget r L ≠ L.target → RunExtends r ap L.target →
      ∃ S E : Finset (Fin (Fintype.card V)),
        (∀ x ∈ S, x ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
            ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
              Extends q.frame ap a.target)) ∧
        (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
        q.heads.participants.card + E.card < 2 * S.card
  keptDemotedLockBelow : ∀ i Q, HonestProposal r i Q → s₀ + 2 * ep.k ≤ Q.slot →
    Q.slot + 1 ≤ N → KeptDemotedLockBelow r Q

/-- **No written lock is demoted in a valid run**: every honest exact-target ballot of an EMPTY
target has it in its walk domain or as its walk anchor (`emitted_empty_emptyOk`). -/
theorem supportersChoseTarget_of_valid (hv : (epbsSystem ep V).Valid r) (l : Lock) :
    SupportersChoseTarget r l := by
  rw [supportersChoseTarget_iff]
  intro hst
  by_cases h : ∃ y j q a, ExactTargetBallot r l y j q a
  · obtain ⟨y, j, q, a, he⟩ := h
    obtain ⟨hq, hqa, -, -, ht⟩ := exactTargetBallot_iff.mp he
    obtain ⟨aq, dq, hd, hx⟩ := emitted_empty_emptyOk hv hq hqa (ht ▸ hst)
    exact Or.inl ⟨y, j, q, a, aq, dq, he, hd, ht ▸ hx⟩
  · exact Or.inr h

theorem effTarget_eq_of_valid (hv : (epbsSystem ep V).Valid r) (l : Lock) :
    effTarget r l = l.target :=
  effTarget_eq_of_chosen (supportersChoseTarget_of_valid hv l)

/-- **The demoted-lock inputs hold vacuously in a valid run**: both are about locks whose
effective target differs from the raw target, and there are none (`effTarget_eq_of_valid`). -/
theorem warmDemotedInputs_of_valid (hv : (epbsSystem ep V).Valid r) {s₀ N : Nat} :
    WarmDemotedInputs r s₀ N where
  deadlineDemotedSupport := by
    intros
    rename_i hne _
    exact (hne (effTarget_eq_of_valid hv _)).elim
  keptDemotedLockBelow := by
    intro i Q _ _ _
    rw [keptDemotedLockBelow_iff]
    intros
    rename_i hne
    exact (hne (effTarget_eq_of_valid hv _)).elim

/-- **The node-floor window inputs from the demoted-lock inputs**: the proposer floor of every
warm proposal is `proposerNodeFloorPrev_of_window` in the window `[ts s₀, ts N + 2Δ]`. -/
theorem warmFloorInputs_of_demoted {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hin : WarmDemotedInputs r s₀ N) : WarmFloorInputs r s₀ N := by
  have hΔ := r.1.ΔAC_pos
  have hmono {u v : Nat} (huv : u ≤ v) : slotStart r u ≤ slotStart r v :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr huv) (by linarith only [hΔ])
  refine ⟨fun i Q hQ hwarm hQN => ?_, hin.deadlineDemotedSupport, hin.keptDemotedLockBelow⟩
  have hk2 := ep.two_le_k
  exact proposerNodeFloorPrev_of_window hh hW hQ (by omega) (hmono (by omega))
    (by linarith only [hmono (show Q.slot ≤ N by omega), hΔ])

/-- **Honest HEADs of a warm proposal's slot target it, from the node floor**: as
`heads_target_proposal_of_frameWindow_warm`, with the proposer's floor as a node-form input
(`ProposerNodeFloorPrev`) in place of the walk-head viability of `WarmWindowInputs`, the prefix
callbacks asked only at deadline casts (`heads_target_proposal_of_carries_at`) and supplied with no
floor (`deadline_prefix_of_frameWindow_warm_at`), and the demoted-lock support `hDem` and kept
demoted locks `hKept` of the proposal as inputs. The growing FG run of the projected trace (`run`,
supplied by `fgLocalRun`) is a premise. -/
theorem heads_target_proposal_of_frameWindow_warm_nodeFloor {g : Time} {s₀ N M : Nat} {top : Prop}
    {J : Beacon (Fintype.card V)} (hh : HealthyRun r g)
    (hn : 0 < (Model.pubOf r.1).n)
    (run : Goldilocks.Growing.FGLocalRun
      (epbsAC (FGProjection.RunCuts.sp ep r.1 hn)).genesisPayload
      (FGProjection.RunCuts.honestAt r.2)
      ((FGProjection.RunCuts.runTrace r.2 hn).HonestBlocksAt (FGProjection.RunCuts.honestAt r.2))
      (FGProjection.RunCuts.runTrace r.2 hn).projFG)
    (hnet : NetService r g (slotStart r N + 2 * r.1.ΔAC))
    (hbH : slotStart r N + 2 * r.1.ΔAC ≤ r.2.horizon)
    (hW : FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J)
    (hg : max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀)
    {i : Nat} {Q : Beacon (Fintype.card V)}
    (hQ : HonestProposal r i Q) (hwarm : s₀ + 2 * ep.k ≤ Q.slot) (hQN : Q.slot + 1 ≤ N)
    (hFB : ProposerNodeFloorPrev r i Q)
    (hDem : ∀ (k : Nat), Q.slot = k + 1 →
      ∀ (y : V) (j : Nat) (q : Tally (Fintype.card V)) (h : HeadVote (Fintype.card V)),
      q ∈ Reads.talliesAt r y j → q.emittedHead = some h → h.slot = Q.slot →
      r.2.point.HonestAt y q.time →
      ∀ p : Tally (Fintype.card V), p ∈ Reads.talliesAt r (r.2.key Q.proposer) i →
      p.kind = .proposer →
      ∀ (A : State (Fintype.card V)) (ap aq : Node) (dp dq : Node → Prop),
      WalkInput (Family.params (Reads.atCut r y j)) q false A → CastState r y j q h A →
      p.walkDomain = some (ap, dp) → q.walkDomain = some (aq, dq) →
      Goldilocks.FrameOK q.frame → BoundTree q.frame.tree →
      AC.uniqueProposal (Family.params (Reads.atCut r y j)) A q.frame
        ((Family.params (Reads.atCut r y j)).slot q.time) Q →
      Q ∈ q.frame.viableHeads →
      (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ ⟨Q.root, .pending⟩ →
        ReadyPayload C A.holds (fun E => ∃ τ < q.time,
          (⟨E.slot, E.root, E.payload⟩, τ) ∈ A.observations) id) →
      ∀ L ∈ (Reads.atCut r (r.2.key Q.proposer) i).node.ac.locks, L.slot < k →
        effTarget r L ≠ L.target → RunExtends r ap L.target →
        ∃ S E : Finset (Fin (Fintype.card V)),
          (∀ x ∈ S, x ∈ q.heads.participants ∧
            (1 < (q.heads.held.filter fun a => a.signer = x).card ∨
              ∃ a ∈ q.heads.held, a.signer = x ∧ a ∈ q.heads.support ∧
                Extends q.frame ap a.target)) ∧
          (∀ x ∈ S, 1 < (q.heads.held.filter fun a => a.signer = x).card → x ∈ E) ∧
          q.heads.participants.card + E.card < 2 * S.card)
    (hKept : KeptDemotedLockBelow r Q) :
    HeadsTargetProposal r Q := by
  have hQN' : Q.slot ≤ N := by omega
  have hX1E := x1Eff_of_window_warm hh hnet hbH hW hg
  have hX1 : ∀ l n, WrittenAny r (s₀ + ep.k) (slotStart r N + 2 * r.1.ΔAC) l n →
      (l.fast = false → ∃ v, n ≤ r.2.events.length ∧ r.2.point.HonestAt v (r.2.cutTime n) ∧
        l ∈ (Reads.atCut r v n).node.ac.locks) → ∀ a j,
      EmittedAt r a j → r.2.cutTime (j + 1) ≤ slotStart r N + 2 * r.1.ΔAC → l.slot < a.slot →
      RunExtends r (effTarget r l) a.target :=
    fun l n hw hheld => hX1E l n ⟨hw, fun hf => heldLock_iff.mpr (hheld hf)⟩
  exact heads_target_proposal_of_carries_at hh hnet hW hg hQ hwarm hQN
    (olderSlowCarryEff_of_window_warm hh hnet hbH hW hg hQ hwarm hQN' hX1E)
    (fastLocksComparableEff_of_carry hh.1.1 hh.1.2
      (olderFastBeaconCarry_of_window_warm hh hnet hbH hW hg le_rfl hQ hwarm hQN')
      (olderFastStatusCarryEff_of_window_warm_nodeFloor hh hnet hbH hW hg hX1 hQ hQN' hwarm hFB
        (olderWindowLockLine_of_window_warm hh hnet hbH hW hg hQ hQN' hwarm))
      (nextSlotFastCarryEff_of_window_warm_nodeFloor hh hnet hg le_rfl hQ hwarm hQN hFB
        (windowLockLineEff_of_window_warm hh hnet hbH hW hg hQ hQN hwarm)))
    (deadlinePrefixCallbacksAt_iff.mpr fun k hk y j q h hq hqh hhs hy ht p hp hpk A ap aq dp dq hA
      hCS hpd hqd hFrame hBound hQu hQV hReady =>
      deadline_prefix_of_frameWindow_warm_at hh hn run hnet hbH hg hX1 hQ hk hQN' hwarm hq hqh hhs
        hy ht hp hpk hA hCS hpd hqd hFrame hBound hQu hQV hReady
        (hDem k hk y j q h hq hqh hhs hy p hp hpk A ap aq dp dq hA hCS hpd hqd hFrame hBound hQu
          hQV hReady))
    hKept (olderSplitReady_of_window hh hnet hbH hg hQ hwarm hQN)

/-- **Main's healing report input on the node-floor route**: as
`acHealing_report_follow_of_window_warm`, with the HEAD targets from
`heads_target_proposal_of_frameWindow_warm_nodeFloor` and the window inputs `WarmFloorInputs`. The
projected FG run of a clean run (`run`) is a premise; `fgLocalRun` supplies it. -/
theorem acHealing_report_follow_of_window_warm_nodeFloor
    (run : ∀ (r : (epbsSystem ep V).Run) (hn : 0 < (Model.pubOf r.1).n), CleanRun r →
      Goldilocks.Growing.FGLocalRun
        (epbsAC (FGProjection.RunCuts.sp ep r.1 hn)).genesisPayload
        (FGProjection.RunCuts.honestAt r.2)
        ((FGProjection.RunCuts.runTrace r.2 hn).HonestBlocksAt
          (FGProjection.RunCuts.honestAt r.2))
        (FGProjection.RunCuts.runTrace r.2 hn).projFG)
    (windowFastCarry_of_window_warm : ∀ (r : (epbsSystem ep V).Run) g b s₀ N M top J,
      WindowFastCarry r g b s₀ N M top J)
    (warm : ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      WarmFloorInputs r s₀ N) :
    ∀ (r : (epbsSystem ep V).Run) g b, HealthyRun r g → NetService r g b →
      CatchRun r g (2 * r.1.ΔAC) → b ≤ r.2.horizon → ∀ s₀ N M top J,
      FrameWindow r (slotStart r s₀) (slotStart r N + 2 * r.1.ΔAC) M top J →
      max g 0 + 4 * r.1.ΔAC ≤ slotStart r s₀ → slotStart r N + 2 * r.1.ΔAC ≤ b →
      ∀ i B, HonestProposal r i B → s₀ + 2 * ep.k ≤ B.slot → B.slot + 1 ≤ N →
      ∀ y, r.2.point.HonestAt y (slotStart r (B.slot + 1) + 2 * r.1.ΔAC) →
      ∃ j p Φ E R, ReportEntry r y j p Φ E ∧ R ∈ Φ.tree ∧ eraseBlock R = E ∧
        R ∈ HonestBlocks r ∧ slotStart r B.slot ≤ evtTime r j ∧
        evtTime r j ≤ slotStart r (B.slot + 1) + 2 * r.1.ΔAC ∧
        Goldilocks.Anc (HonestBlocks r) B R ∧
        ∀ w k, r.2.point.HonestAt w (evtTime r k) → ∀ e ∈ eventLog r w k, ∀ ℓ, e.cut = .ac ℓ →
        ℓ.call = .proposal → ∀ d h, ((epbsAC (Family.params (Reads.atCut r w k))).proposal
          e.acPre ℓ.frame (evtTime r k)).2 = some (d, h) →
        slotStart r (B.slot + 3) ≤ evtTime r k → evtTime r k ≤ slotStart r N →
        ∃ D ∈ ℓ.frame.tree, eraseBlock D = d.head ∧ D ∈ HonestBlocks r ∧
          Goldilocks.Anc (HonestBlocks r) R D :=
  acHealing_report_follow (fun r g b hh hnet hcatch hb s₀ N M top J hW hg hNb i Q hQ hwarm hQN =>
    have hn : 0 < (Model.pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨r.2.key Q.proposer⟩
    have hin := warm r g b hh hnet hcatch hb s₀ N M top J hW hg hNb
    heads_target_proposal_of_frameWindow_warm_nodeFloor hh hn (run r hn hh.1)
      (netService_mono hnet hNb) (hNb.trans hb) hW hg hQ hwarm hQN
      (hin.proposerNodeFloor i Q hQ hwarm hQN)
      (hin.deadlineDemotedSupport i Q hQ hwarm (by omega))
      (hin.keptDemotedLockBelow i Q hQ hwarm hQN))
    windowFastCarry_of_window_warm

end Consensus.EpbsGoldilocks

end
