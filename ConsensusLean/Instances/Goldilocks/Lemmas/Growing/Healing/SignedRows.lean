module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.ProposalJustifiesSigned
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Heights
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Deadline
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.UpTo
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Signed rows at an honest proposal, under growing faults

The justification from signed attestations under growing faults. The proposer is honest at its
proposal cut and read on the prefix through it; each signer is honest at `v + hold`, where `v`
bounds its signing and `hold ≥ 0` is the release hold of the signed-row service: so it is honest at
its signing and, after it, through `max (time i) g + hold ≤ v + hold`, which is all the delivery of
its row (`ResetService.signedRow`) and its validity need:

* `justify_of_signed_rows'_upTo_at`: target rows signed by `v`, whose signers pass at the parent's
  chain, justify the height of the parent's state at the proposal. -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload gbar)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}

/-- The proposer's side of an honest proposal on the prefix through its cut. The FG projection
of the prefix is a local run, whose store after the cut holds `X` and its parent `Pr` with their
states. A row for `Pr`'s entry signed by `v`, by a signer honest at `v + hold` with `hold ≥ 0`,
names its signer and reached the proposer before the cut (which has no restart after `ḡ`), so it
is in `X`'s payload or on `Pr`'s chain. -/
private theorem signed_rows_placed_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini) {g ΔF v b hold : Time}
    (hs : HSSharedUpTo tr H dg g ΔF b hold) (hhold : 0 ≤ hold) (hv : gbar g ≤ v)
    {p : Fin sp.n} {kX : Nat} (hp : p ∈ H (tr.time kX))
    {X Pr : AC.Blk sp.n (List (FG.Att sp.n))}
    (hX : tr.ProposesAt p kX X) (hvx : v + ΔF ≤ tr.time kX) (hkb : tr.time kX ≤ b)
    (hpar : X.parent = some Pr.root) (hPr : Pr ∈ (tr.state p kX).fg.tree) :
    FGLocalRun (goldilocksNode sp).genesisPayload (H (tr.time kX))
        ((tr.upTo (tr.time kX)).HonestBlocks (H (tr.time kX))) (tr.upTo (tr.time kX)).projFG ∧
      X ∈ ((tr.upTo (tr.time kX)).projFG.store p (kX + 1)).tree ∧
      Pr ∈ ((tr.upTo (tr.time kX)).projFG.store p (kX + 1)).tree ∧
      (tr.post kX).fg.σ X.root = ((tr.upTo (tr.time kX)).projFG.store p (kX + 1)).σ X.root ∧
      (tr.state p kX).fg.σ Pr.root =
        ((tr.upTo (tr.time kX)).projFG.store p (kX + 1)).σ Pr.root ∧
      ∀ y k att, y ∈ H (v + hold) → tr.SignAt y k att → tr.time k ≤ v →
        att.h = ((tr.state p kX).fg.σ Pr.root).h → att.T = ((tr.state p kX).fg.σ Pr.root).Th →
        att.val = y ∧ (att ∈ X.fgPayload ∨
          ((tr.upTo (tr.time kX)).projFG.store p (kX + 1)).OnChain Pr att) := by
  have hst : (tr.upTo (tr.time kX)).state p kX = tr.state p kX :=
    RunTrace.upTo_state_of_le hrun.time_mono le_rfl
  have hX' : (tr.upTo (tr.time kX)).ProposesAt p kX X :=
    ⟨(RunTrace.upTo_ownBlockAt _).mpr ⟨le_rfl, hX.1⟩, hX.2⟩
  obtain ⟨hfg, hXt, hPrt, hσX, hσPr, hplace⟩ := Healing.proposal_rows_placed
    (hrun.upTo (hrun.time_nonneg kX)) (hs.noColl.upTo _) hp hX' hpar (by rw [hst]; exact hPr)
  rw [hst] at hσPr hplace
  refine ⟨hfg, hXt, hPrt, hσX, hσPr, fun y k att hy hsig hk hah haT => ?_⟩
  have hyk : y ∈ H (tr.time k) := hrun.antitone (by linarith) hy
  have hg : max (tr.time k) g ≤ v := max_le hk ((AC.le_gbar g).trans hv)
  have hdl : ∀ j ≤ kX, tr.deadline p j (max (tr.time k) g) ΔF ≤ v + ΔF := fun j hj =>
    (Compose.deadline_le_of_restarts (tr := tr) (c := j)
      (fun r hr hrs => hs.noRestart p r (hrun.antitone (hrun.time_mono (hr.trans hj)) hp) hrs
        ((hrun.time_mono (hr.trans hj)).trans hkb)) _ ΔF).trans
        (add_le_add_left (max_le hg hv) ΔF)
  obtain ⟨acc, hcall⟩ := hX.1.1
  obtain ⟨k', hk', hproc, hlt⟩ := hs.sync.signedRow y k att hyk hsig
    (fun _ _ _ _ _ => hrun.antitone (by linarith) hy) p kX hp ⟨_, hcall⟩ hkb
    (by linarith [hdl kX le_rfl])
  have htime : tr.time k' < tr.time kX := hlt.trans_le ((hdl k' hk').trans hvx)
  exact ⟨Healing.signAt_val (hrun.upTo (hrun.time_nonneg k)).toLocalRun hyk
      ((RunTrace.upTo_signAt _).mpr ⟨le_rfl, hsig⟩),
    hplace att ⟨k', lt_of_not_ge fun h => (hrun.time_mono h).not_gt htime,
      (RunTrace.upTo_processAttAt _).mpr ⟨htime.le, hproc⟩⟩ hah haT⟩

/-- A delivered signed row is either in the actual proposal or already counted
as progress at its parent. This supplies selected crossing without choosing a quorum. -/
theorem signed_row_progress_upTo_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini) {g ΔF v b hold : Time}
    (hs : HSSharedUpTo tr H dg g ΔF b hold) (hhold : 0 ≤ hold) (hv : gbar g ≤ v)
    {p : Fin sp.n} {kX : Nat} (hp : p ∈ H (tr.time kX))
    {X Pr : AC.Blk sp.n (List (FG.Att sp.n))}
    (hX : tr.ProposesAt p kX X) (hvx : v + ΔF ≤ tr.time kX) (hkb : tr.time kX ≤ b)
    (hpar : X.parent = some Pr.root) (hPr : Pr ∈ (tr.state p kX).fg.tree)
    {y : Fin sp.n} {k : Nat} {att : FG.Att sp.n}
    (hy : y ∈ H (v + hold)) (hsig : tr.SignAt y k att) (hk : tr.time k ≤ v)
    (hah : att.h = ((tr.state p kX).fg.σ Pr.root).h)
    (haT : att.T = ((tr.state p kX).fg.σ Pr.root).Th) :
    y ∈ ((tr.state p kX).fg.σ Pr.root).prog ∨
      ∃ a ∈ X.fgPayload, a.val = y ∧ a.h = ((tr.state p kX).fg.σ Pr.root).h ∧
        a.T = ((tr.state p kX).fg.σ Pr.root).Th := by
  obtain ⟨hfg, _, hPrt, _, hσPr, hplace⟩ :=
    signed_rows_placed_at hrun hs hhold hv hp hX hvx hkb hpar hPr
  obtain ⟨hav, ha | ⟨Z, _, hZ, ha⟩⟩ := hplace y k att hy hsig hk hah haT
  · exact Or.inr ⟨att, ha, hav, hah, haT⟩
  · apply Or.inl
    rw [hσPr, ← hav]
    exact (ProtocolBlocks.rows_prog (Goldilocks.Store.store_reachable hfg hp (kX + 1))
      hPrt Z hZ att ha).2 (hσPr ▸ hah) (hσPr ▸ haT)

/-- **An honest proposal justifies the height of its parent's state** from target
attestations signed by `v`, whose signers pass the test of the proposal, each by a signer honest at
`v + hold` (so at its signing), delivered by the HS premises with release hold `hold ≥ 0` through
the horizon. -/
theorem justify_of_signed_rows'_upTo_at
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini) {g ΔF v b hold : Time}
    (hs : HSSharedUpTo tr H dg g ΔF b hold) (hhold : 0 ≤ hold) (hv : gbar g ≤ v)
    {p : Fin sp.n} {kX : Nat} (hp : p ∈ H (tr.time kX))
    {X Pr : AC.Blk sp.n (List (FG.Att sp.n))}
    (hX : tr.ProposesAt p kX X) (hvx : v + ΔF ≤ tr.time kX) (hkb : tr.time kX ≤ b)
    (hpar : X.parent = some Pr.root)
    (S : Finset (Fin sp.n))
    (hS : sp.toParams.quorum.On (((tr.state p kX).fg.σ Pr.root).chain ++ [X.fgView]) S)
    (hsig : ∀ y ∈ S, ∃ k att, y ∈ H (v + hold) ∧ tr.SignAt y k att ∧ tr.time k ≤ v ∧
      att.h = ((tr.state p kX).fg.σ Pr.root).h ∧
      att.T = ((tr.state p kX).fg.σ Pr.root).Th ∧ att.timeout = false ∧
      (((tr.state p kX).fg.σ Pr.root).previousHeightJustified →
        (((tr.state p kX).fg.σ Pr.root).hj, ((tr.state p kX).fg.σ Pr.root).J) ∈
          ((tr.state p kX).fg.σ Pr.root).pending →
        att.fin = some (((tr.state p kX).fg.σ Pr.root).hj, ((tr.state p kX).fg.σ Pr.root).J))) :
    ((tr.post kX).fg.σ X.root).hj = ((tr.state p kX).fg.σ Pr.root).h ∧
      ((tr.post kX).fg.σ X.root).J = ((tr.state p kX).fg.σ Pr.root).Th ∧
      (((tr.state p kX).fg.σ Pr.root).previousHeightJustified →
        ((tr.post kX).fg.σ X.root).hF = ((tr.state p kX).fg.σ Pr.root).hj) := by
  have hX' : (tr.upTo (tr.time kX)).ProposesAt p kX X :=
    ⟨(RunTrace.upTo_ownBlockAt _).mpr ⟨le_rfl, hX.1⟩, hX.2⟩
  obtain ⟨Pr', hpar', hPr'⟩ := Healing.proposal_parent_held (hrun.upTo (hrun.time_nonneg kX))
    (hs.noColl.upTo _) hp hX'
  rw [RunTrace.upTo_state_of_le hrun.time_mono le_rfl] at hPr'
  have hr : Pr'.root = Pr.root := Option.some.inj (hpar'.symm.trans hpar)
  obtain ⟨hfg, hXt, hPrt, hσX, hσPr, hplace⟩ :=
    signed_rows_placed_at hrun hs hhold hv hp hX hvx hkb hpar' hPr'
  rw [← hr] at hS hsig ⊢
  have := Healing.justify_step' hfg hp hXt hPrt hpar' S (hσPr ▸ hS) fun y hy => by
    obtain ⟨k, att, hyk, hsg, hk, hah, haT, hto, hfin⟩ := hsig y hy
    obtain ⟨hav, ha⟩ := hplace y k att hyk hsg hk hah haT
    exact ⟨att, hav, hσPr ▸ hah, hσPr ▸ haT, hto, hσPr ▸ hfin, ha⟩
  rw [← hσX, ← hσPr] at this
  exact this

end Consensus.Goldilocks.Healing.Growing

end
