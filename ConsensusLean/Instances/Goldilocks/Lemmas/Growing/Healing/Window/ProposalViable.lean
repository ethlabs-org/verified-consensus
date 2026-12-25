module
import ConsensusLean.ProtocolBlocks.Lemmas.Frame.Viability
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.CutBase
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.CutStore
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AgreeSetting
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ConsumeBase
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.WitnessFamily
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FollowProposal
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FreshVotesRelay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.EarlyWitness
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Report.FullFrameWitness
public import ConsensusLean.Instances.Goldilocks.Spec.Run.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Goldilocks
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Model
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.FG.Store.View
public import ConsensusLean.Instances.Goldilocks.Spec.Node.Handlers
public import ConsensusLean.Instances.Goldilocks.Spec.Node.State
public import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.HealingEdges
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameKey
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.PrefixBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.PreAdvance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Cut.Reset
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.CallLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FrameLag
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AnchorPrefix
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.M1.FreshLock
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Records
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Client
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
public import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.HeldCertificates
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.StoreCache

public section

/-! # Proposal viability over the P-U frame window

An honest proposal on a viable parent keeps the witness of a frame window
(`proposal_window_witness`), so it is viable at the honest calls and casts of the window. The
heights come from `ProtocolBlocks/Lemmas/Healing/FG/ProposalHeight`. -/

namespace Consensus.Goldilocks.Healing.Growing.KernelProof

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Time → Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- The viable proposal parent transfers its primed-window witness to its child. -/
theorem proposal_window_witness
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr)
    {lo hi : Time} {M u : Nat} {isTop : Prop}
    {J B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hwin : Generic.FrameWindow tr H lo hi M isTop J)
    {z : Fin sp.n} {kB : Nat} (hz : z ∈ H (sp.ts u)) (hdes : z = proposer u)
    (hB : tr.ProposesAt z kB B) (hBs : B.slot = u)
    (hlo : lo ≤ sp.ts u) (hhi : sp.ts u ≤ hi)
    {b : Time} (hf : CertsAgree tr H b) (hub : sp.ts u ≤ b) :
    M - 1 ≤ ((tr.state z (kB + 1)).fg.σ B.root).h ∧
      (isTop → ((tr.state z (kB + 1)).fg.σ B.root).h = M - 1 →
        Anc (tr.HonestBlocksAt H) J B) := by
  have htime : tr.time kB = sp.ts u := by
    simpa only [sp.slotTime_eq, hBs, ACParams.ts] using hB.2.2
  have hzk : z ∈ H (tr.time kB) := htime ▸ hz
  have ht := hrun.time_nonneg kB
  obtain ⟨_, ip, ell, d, pay, hc, hcall, hd, hti, hpar, _⟩ :=
    Healing.honestProposalRun_of_proposesAt (hrun.upTo ht) (hnc.upTo _) hzk hdes
      ⟨(RunTrace.upTo_ownBlockAt _).mpr ⟨le_rfl, hB.1⟩, hB.2⟩ hBs
  rw [← hdes] at hc hd
  rw [RunTrace.upTo_projAC] at hc hd
  have hip : tr.time ip = sp.ts u := hti
  replace hd : (AC.acProposal sp (tr.projAC.state z ip) ell.frame (tr.time ip)).2 =
      some (d, pay) := by
    rwa [Trace.upTo_state tr.projAC z fun q hq =>
      (hrun.time_mono hq.le).trans (hip.trans htime.symm).le] at hd
  replace hc := ((Trace.upTo_callAt tr.projAC).mp hc).2
  have hzi : z ∈ H (tr.time ip) := hip ▸ hz
  have hle : ∀ q < ip, tr.time q ≤ tr.time ip := fun _ hq => hrun.time_mono hq.le
  have hle' : ∀ q < kB + 1, tr.time q ≤ tr.time kB := fun q hq => hrun.time_mono (by omega)
  -- the parent carries the window's witness clause in the store of the proposal call
  have hv := Healing.Growing.proposal_parent_viable_full_frame_at hrun hnc hzi hf (hip ▸ hub) hc
    hcall (hip.trans (by rw [sp.slotTime_eq]; rfl)) hd
  obtain ⟨hD, hDJ⟩ := early_witness_viable hrun hwin hzi (hip ▸ hlo) (hip ▸ hhi) hc hv
  rw [Compose.Growing.frame_of_projAC_at hrun hzi hc, Node.frame_eq,
    Store.toFrame_viableHeads] at hv
  -- the child is above it in the store after the proposal's own block call
  have hBm := (Consensus.Goldilocks.Growing.LocalRun.accept_of_proposesAt hrun.toLocalRun hnc
    hrun.genesis_root_ok (fun y => Compose.requirements_from sp (hrun.vstart y)) hzk hB).2.1
  have hDB : Anc (tr.HonestBlocksAt H) d.head B :=
    .single ⟨⟨z, ip, _, hrun.time_nonneg ip, hle, hzi, hv.1⟩, ⟨z, kB + 1, _, ht, hle', hzk, hBm⟩,
      hpar⟩
  have hh := Healing.h_le_of_store_anc (fg_reachable_at hrun ht hle' hzk)
    (store_anc_of_honest_anc_at hrun hnc ht hle' hzk hDB hBm)
  rw [← σ_eq_honest_at hrun hnc (hrun.time_nonneg ip) hle hzi ht hle' hzk hv.1
    (mem_of_honest_anc_at hrun hnc ht hle' hzk hDB hBm)] at hh
  exact ⟨hD.trans hh, fun htop heq => (hDJ htop (by omega)).trans hDB⟩

/-- Relay or early membership preserves the primed proposal witness at an honest call. -/
theorem proposal_viable_at_call_with_early_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    {g b hi : Time} {u M : Nat} {isTop : Prop}
    {J P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts u) hi M isTop J)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) (hsvc : ACResetService tr H g)
    (hf : CertsAgree tr H b)
    (hnr : NoRestartAfter tr H (gbar g)) (hgu : gbar g ≤ sp.ts u)
    (hphi : sp.ts u + sp.Δ ≤ hi) (hib : hi ≤ b)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts u + sp.Δ)) (hdes : z = proposer u)
    {kP : Nat} (hP : tr.ProposesAt z kP P) (hPs : P.slot = u)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hlo : sp.ts u ≤ tr.time i) (hhi : tr.time i ≤ hi)
    (hearly : tr.time i < sp.ts u + sp.Δ → P ∈ ell.frame.tree) :
    P ∈ ell.frame.tree ∧ ell.frame.Anc ell.frame.F P ∧ P ∈ ell.frame.viableHeads := by
  have hΔ := sp.toParams.hΔ
  have htime : tr.time kP = sp.ts u := by
    simpa only [sp.slotTime_eq, hPs, ACParams.ts] using hP.2.2
  have hzu : z ∈ H (sp.ts u) := hrun.antitone (by linarith) hz
  have hzk : z ∈ H (tr.time kP) := htime ▸ hzu
  -- the proposer accepts `P` at the AC call after the proposal, with the window's witness clause
  obtain ⟨hacc, hPm, -⟩ := Consensus.Goldilocks.Growing.LocalRun.accept_of_proposesAt
    hrun.toLocalRun hnc hrun.genesis_root_ok
    (fun y => Compose.requirements_from sp (hrun.vstart y)) hzk hP
  obtain ⟨ella, hca, hblock, hta⟩ :=
    Consensus.Goldilocks.Growing.LocalRun.accept_next hrun.toLocalRun hzk hacc
  rw [htime] at hta
  have hza : z ∈ H (tr.time (kP + 1)) := hta ▸ hzu
  have hw := proposal_window_witness hrun hnc hframe hzu hdes hP hPs le_rfl (by linarith) hf
    (by linarith)
  have hFP := hframe.finalized_below_descendant_at hrun hnc hy hza hza hf (hhi.trans hib)
    (by linarith) hlo hhi hPm hw hPm .refl
  have hfi := Compose.Growing.frame_of_projAC_at hrun hy hc
  have hFP' : Anc (tr.HonestBlocksAt H) ell.frame.F P := by rwa [hfi]
  have hPy : P ∈ ell.frame.tree := by
    by_cases ht : tr.time i < sp.ts u + sp.Δ
    · exact hearly ht
    obtain ⟨q, hqi, haq, _⟩ := accepted_relay_before_at hrun hsvc hnr hza
      ⟨ella, Compose.projAC_callAt.2 hca, hblock⟩ (hgu.trans hta.ge) hy hc
      (hta ▸ not_lt.mp ht) hFP'
    exact Compose.Growing.mem_tree_of_acceptAt_at hrun hnc hy haq hqi hc hFP'
  have hPyi : P ∈ (tr.state y i).fg.tree := (hfi ▸ hPy).1
  have hv := (windowWitness_of_frameWindow hrun hnc hframe hf hib hza hPm hw).held y i hy hlo hhi
    hPyi
  have hstore := store_anc_of_honest_anc_at hrun hnc (hrun.time_nonneg i)
    (fun q hq => hrun.time_mono hq.le) hy hFP hPyi
  refine ⟨hPy, ?_⟩
  rw [hfi]
  exact ⟨Anc.restrict .refl hstore, hPyi, hstore, hv.2⟩

/-- Late calls obtain proposal membership from relay. -/
theorem proposal_viable_at_call_primed_at'
    {ini : Fin sp.n → (goldilocksNode sp).State}
    {g b hi : Time} {u M : Nat} {isTop : Prop}
    {J P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts u) hi M isTop J)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) (hsvc : ACResetService tr H g)
    (hf : CertsAgree tr H b)
    (hnr : NoRestartAfter tr H (gbar g)) (hgu : gbar g ≤ sp.ts u)
    (hphi : sp.ts u + sp.Δ ≤ hi) (hib : hi ≤ b)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts u + sp.Δ)) (hdes : z = proposer u)
    {kP : Nat} (hP : tr.ProposesAt z kP P) (hPs : P.slot = u)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} (hc : tr.projAC.CallAt y i ell)
    (hlo : sp.ts u + sp.Δ ≤ tr.time i) (hhi : tr.time i ≤ hi) :
    P ∈ ell.frame.tree ∧ ell.frame.Anc ell.frame.F P ∧ P ∈ ell.frame.viableHeads := by
  exact proposal_viable_at_call_with_early_at hframe hrun hnc hsvc hf hnr hgu hphi hib
    hz hdes hP hPs hy hc (by linarith [sp.toParams.hΔ]) hhi
    (fun h => absurd h (not_lt.mpr hlo))

/-- An honest cast retains the proposal in its voter-domain viable tree. -/
theorem proposal_viable_at_cast_primed_at'
    {ini : Fin sp.n → (goldilocksNode sp).State}
    {g b : Time} {s₀ p M : Nat} {isTop : Prop}
    {J P : AC.Blk sp.n (List (FG.Att sp.n))}
    (hframe : Generic.FrameWindow tr H (sp.ts s₀) (sp.ts p + sp.Δ) M isTop J)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : Compose.NoCollRun dg tr) (hsvc : ACResetService tr H g)
    (hf : CertsAgree tr H b)
    (hnr : NoRestartAfter tr H (gbar g))
    (hm : gbar g ≤ sp.ts s₀) (hsp : s₀ ≤ p) (hp0 : 0 < p)
    (hpb : sp.ts p + sp.Δ ≤ b)
    {z : Fin sp.n} (hz : z ∈ H (sp.ts p + sp.Δ)) (hdes : z = proposer p)
    {kP : Nat} (hP : tr.ProposesAt z kP P) (hPs : P.slot = p)
    {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ell e) (hes : e.msg.slot = p) :
    P ∈ ell.frame.viableHeads ∧
      P ∈ ell.frame.viableTree (AC.voterBlockTree sp e.readPoint ell.frame p) := by
  have hri := (Compose.Growing.goldilocks_ac_projection_from hrun hnc).upTo
    (hrun.time_nonneg i)
  have hci := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  obtain ⟨hpT, hhigh⟩ := Compose.Growing.cast_time_at hrun hnc hy hc
  rw [hes] at hpT hhigh
  have hts : sp.ts s₀ ≤ sp.ts p := (AC.ts_le_iff sp).2 (by exact_mod_cast hsp)
  obtain ⟨hPy, hroot, hv⟩ := proposal_viable_at_call_with_early_at
    (hframe.mono hts le_rfl) hrun hnc hsvc hf hnr (hm.trans hts) le_rfl hpb
    hz hdes hP hPs hy hc.1 hpT hhigh (fun hearly => by
      obtain ⟨Q, hQ, hQs, _⟩ :=
        AC.cast_proposal hri.localRun hy hci (by rw [hes]; exact hearly)
      rw [hes] at hQs
      exact proposal_frame_unique_at hrun hnc hz hdes hP hPs hp0 hy hc.1
        hhigh hQ hQs ▸ hQ)
  have hdom : P ∈ AC.voterBlockTree sp e.readPoint ell.frame p :=
    ⟨hPy, Or.inr ⟨P, hPy, hPs, .refl⟩⟩
  exact ⟨hv, Frame.mem_viableTree_iff.mpr ⟨hdom, hroot, P, hdom, hv, .refl⟩⟩

end Consensus.Goldilocks.Healing.Growing.KernelProof

end
