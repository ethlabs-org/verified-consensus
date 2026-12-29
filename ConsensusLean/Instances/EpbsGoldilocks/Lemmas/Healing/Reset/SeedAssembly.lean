module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimeStatements
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Report.ClosePrefix
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Progress
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.Arithmetic.ProposerGap
import ConsensusLean.Lemmas.Blocks.Facts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import Mathlib.Tactic.Ring
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healthy.ReadCuts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Progress
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Window
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Cache
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Unrestricted.Proposes
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.Instances.EpbsGoldilocks.Proofs.FGProjection.Main
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.BlockService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.StoreFacts
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client

public section

/-! # The fixed anchor's seed height

Assembles `FinalAnchorSeed` from the report cover and crossed-parent suppliers, the opening
unanimity and old-origin suppliers, healed ancestry, and the high-target cover. Every honest
validator reports at the opening's close; under the cover each report either crosses (and the
anchor's parent is already high) or yields a row for the opening's entry, served to the
anchor's proposer before its proposal. -/

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

open Goldilocks

open Goldilocks in
/-- A logged signature carries its signer's own validator index. -/
theorem signAt_val {v : Fin (Fintype.card V)} {k : Nat} {a : FG.Att (Fintype.card V)}
    (hs : SignAt r (r.2.key v) k a) : a.val = v := by
  obtain ⟨q, -, B, Λ', hatt⟩ := signAt_attest hs
  unfold Store.attest at hatt
  obtain ⟨hval, -⟩ := FG.Record.createAtt_some hatt
  have hn : 0 < (Model.pubOf r.1).n := Fin.pos v
  rw [hval]
  change (r.2.stateBefore k (r.2.key v)).st.key = v
  rw [FGProjection.RunCuts.key_stateBefore r.2 hn]
  exact r.2.key.symm_apply_apply v

end Consensus.EpbsGoldilocks

end
