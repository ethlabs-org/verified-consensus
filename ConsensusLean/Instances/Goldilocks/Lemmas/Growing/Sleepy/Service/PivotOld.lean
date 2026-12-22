module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Count
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.OldOrigin
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.OldPass
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.StockGeometry
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.PivotBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ReadPoint
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Walk
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.LockStore.Chain
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.ProposalCall
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Committee

public section

/-! # Goldilocks under `Sleepy` with growing faults: the proposal walk passes the old origins

The σ-copies of the first half of `Compose/Service/Pivot`: the old origins of slot `s`
(`OldOrigin`, by nodes honest at their event), the relay of honest heads to the slot's proposer,
and the walk's children towards an old origin. The proposer is honest at its proposal cut
(`t_s`); the voters, writers and relaying nodes are honest at their own cuts.

The counts in `proposal_best_toward_from` are at the proposer's cut, `d = t_s`, inside the
slot-`(s−1)` committee `K (s − 1)`: the pool's validators honest at `d` cast their votes (Lemma G,
`pool_vote_at`) and have one vote in it, the others are members of `K (s − 1)` in `(H d)ᶜ` (P);
the honest slot-`(s−1)` batch is `VotersAt (s − 1) d`, which outnumbers `K (s − 1) ∩ (H d)ᶜ`
(`faults_lt_voters`, `d = t_{s−1} + 4Δ`); an optimistic origin of label `s − 1` has
`3/4 · committeeSize` counted seats of `K (s − 1)` against
`2 |K (s − 1) ∩ (H d)ᶜ| < committeeSize`. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

/-- A block held while honest with the genesis root is below every block held while honest. -/
theorem honestAt_genesis_root_anc {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hU : Coherent (tr.HonestBlocksAt H)) {B C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB : B ∈ tr.HonestBlocksAt H) (hr : B.root = sp.genesisRoot) (hC : C ∈ tr.HonestBlocksAt H) :
    Anc (tr.HonestBlocksAt H) B C := by
  rw [honestAt_eq_genesis hrun hU hB hr]
  exact (honestAt_genesis_anc hrun hC).2

/-- The proposer's restarts up to its proposal are at or before `t_{s−1}` (lifted at the
proposal's time). -/
theorem proposal_call_restarts_at {ini} (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {p : Fin sp.n} {i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay)) :
    ∀ c ≤ i, tr.projAC.RestartAt p c →
      tr.projAC.time c ≤ sp.ts ((sp.slot (tr.time i) : Int) - 1) :=
  SleepyKernel.proposal_call_restarts_with hrun
  (goldilocks_ac_projection_from hrun hnc) hp hc hcall hd

/-- **The head of a vote of a slot before `s`, cast by a node honest then, reaches the proposer**
of slot `s`: its voter accepted it (or it is genesis) by `t_{s−1} + Δ`, and
`proposer_relay_from`, under the service from `a` with its catch-up before
`a + κ ≤ max (t_{s−1} + 3Δ) 0`. -/
theorem proposer_accepts_head_from {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b)
    {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b)
    (hκ : a + κ ≤ max (sp.ts ((s : Int) - 1) + 3 * sp.Δ) 0)
    {x : Fin sp.n} {j : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : HVoteAt tr H x j e) (hes : e.msg.slot + 1 ≤ s)
    {Hd : AC.Blk sp.n (List (FG.Att sp.n))} (hHd : Hd ∈ tr.HonestBlocksAt H)
    (hHdr : Hd.root = e.msg.head) (hFHd : Anc (tr.HonestBlocksAt H) ℓp.frame.F Hd) :
    Hd ∈ ℓp.frame.tree ∧ AC.AcceptedBefore tr.projAC p Hd (sp.ts ((s : Int) - 1) + 3 * sp.Δ) ∧
      Hd.slot ≤ e.msg.slot :=
  SleepyKernel.proposer_accepts_head_from_with hrun (goldilocks_ac_projection_from hrun hnc) hsync
    (SleepyKernel.stock_geometry hrun hnc b) hp hc hcall hd hti hb hκ hv hes hHd hHdr hFHd

/-- **The proposer holds every old origin of label `≥ ρ`, or it is below its `Σ.F`**, under the
service from `a ≤ t_ρ` with its catch-up before `a + κ ≤ max (t_{s−1} + 3Δ) 0` and the counts
from `σ₀ ≤ ρ`, given that the proposal's `Σ.F` is compatible with every origin of a label in
`[ρ, s)` (`hFc`): an old origin has a supporting vote of a slot before `s` by a node honest at it
(`honest_supporter_at`), whose head reaches the proposer when `Σ.F` is below the origin
(`proposer_accepts_head_from`); otherwise it is below `Σ.F`. -/
theorem proposal_holds_old_from {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {a κ b : Time} (hsync : SleepyServiceFrom tr H ΔF a κ b) {σ₀ : Nat}
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K σ₀ b) {ρ : Nat} (hσρ : σ₀ ≤ ρ) (haρ : a ≤ sp.ts ρ)
    {p : Fin sp.n} {s i : Nat} (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b)
    (hκ : a + κ ≤ max (sp.ts ((s : Int) - 1) + 3 * sp.Δ) 0)
    (hFc : ∀ O m, OriginWithin tr H O m b → ρ ≤ m → m < s →
      Compatible (tr.HonestBlocksAt H) ℓp.frame.F O) :
    ∀ O, OldOriginAbove tr H ρ s O →
      O ∈ ℓp.frame.tree ∨ Anc (tr.HonestBlocksAt H) O ℓp.frame.F :=
  SleepyKernel.proposal_holds_old_from_with hrun (goldilocks_ac_projection_from hrun hnc) hsync
    (SleepyKernel.stock_geometry hrun hnc b) stock_tickCalendar hKB hBK hσρ haρ hp hc hcall hd hti
        hb
    hκ hFc

/-- **The proposer holds every old origin, or it is below its `Σ.F`** (the form from `ρ = 0` and
`a = κ = 0`): `Σ.F`, on the origin chain, is compatible with every origin (S1). -/
theorem proposal_holds_old_at {ini}
    (hrun : Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {b : Time} (hsync : SleepyServiceBefore tr H ΔF b)
    (hinv : SleepyInvariantUpTo tr H b) {p : Fin sp.n} {s i : Nat}
    (hp : p ∈ H (tr.time i))
    {ℓp : ACLabel (goldilocksNode sp)} {d : DutyHead sp.n (List (FG.Att sp.n)) (Payload sp.n)}
    {pay : Payload sp.n} (hc : tr.projAC.CallAt p i ℓp) (hcall : ℓp.call = .proposal)
    (hd : (AC.acProposal sp (tr.projAC.state p i) ℓp.frame (tr.time i)).2 = some (d, pay))
    (hti : tr.time i = sp.ts s) (hb : tr.time i ≤ b)
    {K : AC.CommitteeDict sp.n} (hKB : CommitteeFacts tr H K)
    (hBK : CommitteeBoundsFrom tr H K 0 b) :
    ∀ O, OldOrigin tr H s O → O ∈ ℓp.frame.tree ∨ Anc (tr.HonestBlocksAt H) O ℓp.frame.F :=
  SleepyKernel.proposal_holds_old_at_with hrun (goldilocks_ac_projection_from hrun hnc) hsync
    (SleepyKernel.stock_geometry hrun hnc b) stock_tickCalendar hinv hp hc hcall hd hti hb hKB hBK

end Consensus.Goldilocks.Compose.Growing

end
