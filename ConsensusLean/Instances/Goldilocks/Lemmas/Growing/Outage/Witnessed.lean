module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.S5Walk
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.S5Carry
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.G4
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.EmbedKept
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.FrameNamed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Count
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Family
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Frame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.VoteFrame
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Emission
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Basic
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Trace
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Outage under growing faults: the witnessed frame argument in the outage run

The witnessed G4 (`Witnessed/G4`) at a restored vote of the outage run, with the stores of the run
read with their dependency store `K` (`KStore.ofKept`, `wReachable_ofKept`). Under the witnessed
timeout an honest crossing row may name a block of `K` off the reader's chain, so G4 goes through
the named block of that row, not the carrier's entry (G3′ fails under the rule). The three bridges:

* **universe** (`witnessedRead_at`): `U = tr.HonestBlocksAt H`, honesty and the fault bound at
  `t_i`, cuts `≤ i`; `occurrence` is collision resistance over the honest `K`s
  (`honestKept_root_inj`).
* **source support** (`rows_sourced_witnessed_at`): each row's signing record is the entry its
  signer held at the signing cut (`row_signed_entry_at`); it lies below the row's supported source
  (`rows_supported_at`), so it is compatible with `P` and below a supported head.
* **frozen domain** (`frozenDomain_at`): `voterBlockTree` at the vote's read point; `heads` from
  timed receiver service (`honest_head_accepted_after_at`, `accepted_voter_tree_at`).

`viable_at_vote_witnessed_at` is G4 as `ViableAtVote.inl`: under Hi, or under Lo with a supported
head above `P`. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- The supported heads of a restored vote of slot `q + 1`: the honest blocks with the head of a
vote of slot `≤ q` by a node honest at its cast. -/
def SupportedHeads (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n)) (q : Nat) :
    Set (AC.Blk sp.n (List (FG.Att sp.n))) :=
  {W | W ∈ tr.HonestBlocksAt H ∧
    ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot ≤ q ∧ W.root = e'.msg.head}

theorem mem_supportedHeads {q : Nat} {W : AC.Blk sp.n (List (FG.Att sp.n))} :
    W ∈ SupportedHeads tr H q ↔ W ∈ tr.HonestBlocksAt H ∧
      ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot ≤ q ∧ W.root = e'.msg.head := Iff.rfl

/-- **The universe bridge.** The stores of the run up to cut `i`, read with `K`, with honesty at
`t_i` and `U = tr.HonestBlocksAt H`. -/
theorem witnessedRead_at (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) (i : Nat) :
    KStore.WitnessedRead (goldilocksNode sp).genesisPayload
      (fun x k => KStore.ofKept (tr.state x k).fg) (H (tr.time i)) i (tr.HonestBlocksAt H) where
  reachable x hx k hk := KStore.wReachable_ofKept (Healing.Growing.fg_reachable_at hrun
    (hrun.time_nonneg i) (fun k' hk' => hrun.time_mono (show k' ≤ i by omega)) hx)
  tree_sub x hx k hk := fun B hB => ⟨x, k, tr.time i, hrun.time_nonneg i,
    fun k' hk' => hrun.time_mono (show k' ≤ i by omega), hx, by rwa [KStore.ofKept_tree] at hB⟩
  coherent := honestBlocksAt_coherent hrun hnc
  rooted _ hB := (honestAt_genesis_anc hrun hB).2
  occurrence B hB C hC he := by
    have key : ∀ {B}, B ∈ tr.HonestBlocksAt H ∪
        KStore.HonestKept (fun x k => KStore.ofKept (tr.state x k).fg) (H (tr.time i)) i →
        B ∈ honestKept tr H := by
      rintro B (hB | hB)
      · exact honestBlocks_subset_kept hrun.toLocalRun hB
      · obtain ⟨x, hx, k, hk, hBK⟩ := KStore.mem_honestKept.1 hB
        rw [KStore.ofKept_keptSet] at hBK
        exact mem_honestKept.2 ⟨x, k, tr.time i, hrun.time_nonneg i,
          fun k' hk' => hrun.time_mono (show k' ≤ i by omega), hx, hBK⟩
    exact honestKept_root_inj hrun.toLocalRun hnc (key hB) (key hC) he

/-- **The signing record of an honest row** at a cut `i` of a node honest at `t_i`: its signer,
honest at `t_i`, held at an earlier cut the entry the row names, at the row's height. -/
theorem row_signed_entry_at (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} {i : Nat} (hy : y ∈ H (tr.time i))
    {X : AC.Blk sp.n (List (FG.Att sp.n))} (hX : X ∈ (tr.state y i).fg.tree) {a : FG.Att sp.n}
    (ha : a ∈ X.fgPayload) (hav : a.val ∈ H (tr.time i)) :
    ∃ k < i, ∃ E ∈ (tr.state a.val k).fg.tree, E.root = a.T ∧
      ((tr.state a.val k).fg.σ E.root).h = a.h ∧
      ((tr.state a.val k).fg.σ E.root).Th = E.root := by
  obtain ⟨m, hmi, -, k, hkm, ⟨src, hc⟩, hvk⟩ := honest_row_signed_before_at hrun hnc hy hX ha hav
  exact ⟨k, hkm.trans hmi, FrameGeometry.entry_of_createAtt
    (hrun.toLocalRun.reachable_at (hrun.time_nonneg k) (fun _ h => hrun.time_mono h.le) hvk)
    (hrun.cutLaw a.val k _ hc hvk).1⟩

variable (D : OutageLockPremises tr H proposer dg ini)

/-- **The source bridge.** At a restored vote of slot `q + 1` by `y` honest at its cut `i`, the
rows of `y`'s tree by validators honest at `t_i` have signing records (the signer's entry) whose
blocks are supported: below the supported source of the row (`rows_supported_at`). -/
theorem rows_sourced_witnessed_at {i : Nat} (hinv : OutageLockInv D i) {y : Fin sp.n}
    (hy : y ∈ H (tr.time i)) {ℓ : ACLabel (goldilocksNode sp)}
    {e : AC.Em sp (List (FG.Att sp.n))} (hc : AC.CastAt tr.projAC y i ℓ e) {q : Nat}
    (hs : e.msg.slot = q + 1) :
    KStore.HonestRowsSourcedW (fun x k => KStore.ofKept (tr.state x k).fg) (H (tr.time i)) i
      (KStore.SupportedSource (tr.HonestBlocksAt H) D.P (SupportedHeads tr H q)) y i := by
  have hrun := D.hrun
  have hU := D.coherent
  have hd := hrun.time_nonneg i
  have hle : ∀ {k}, k ≤ i → ∀ k' < k, tr.time k' ≤ tr.time i :=
    fun hk k' hk' => hrun.time_mono (show k' ≤ i by omega)
  refine KStore.honestRowsSourcedW_iff.2 fun X hX a ha hav => ?_
  rw [KStore.ofKept_tree] at hX
  obtain ⟨src, ⟨hcomp, x, k, e', hv, hs', Hd, hHd, hHdr, hsHd⟩, x', k', hx', hk', hst, hT⟩ :=
    honestRowsSourcedAt_iff.1 (rows_supported_at D hinv hy hc hs) X hX a ha hav
  obtain ⟨k₀, hk₀, E, hE, hEr, hEh, hET⟩ := row_signed_entry_at hrun D.hnc hy hX ha hav
  -- the entry of the supported source is the signer's entry
  have hR' := Healing.Growing.fg_reachable_at hrun hd (hle hk') hx'
  obtain ⟨⟨E', hE', hE'r, hE'src, -, -⟩, -⟩ := Store.entry_state_of_source _ _ _ _ hR' src hst
  have hsub : (tr.state x' k').fg.tree ⊆ tr.HonestBlocksAt H :=
    fun Z hZ => ⟨x', k', tr.time i, hd, hle hk', hx', hZ⟩
  obtain rfl : E' = E := hU.1 (hsub hE') ⟨a.val, k₀, tr.time i, hd, hle hk₀.le, hav, hE⟩
    (hE'r.trans (hT.trans hEr.symm))
  have hEsrc : Anc (tr.HonestBlocksAt H) E' src := hE'src.mono hsub
  have hRk := Healing.Growing.fg_reachable_at hrun hd (hle hk₀.le) hav
  refine ⟨E', KStore.supportedSource_iff.2 ⟨compatible_of_anc_left hU hEsrc hcomp, Hd,
    ⟨hHd, x, k, e', hv, hs', hHdr⟩, hEsrc.trans hsHd⟩,
    KStore.rowSource_iff.2 ⟨k₀, hk₀.le, by rwa [KStore.ofKept_tree], ?_, ?_⟩⟩
  · rw [KStore.ofKept_σ, hRk.keptσ_eq hE, hET, hEr]
  · rw [KStore.ofKept_σ, hRk.keptσ_eq hE, hEh]

/-- **The frozen-domain bridge.** At a vote of slot `q + 1 ≥ r + 1` by `y` honest at its cut `i`,
with receiver service from `b₁`, the voter block tree at the vote's read point is a frozen domain
for the supported heads. -/
theorem frozenDomain_at {i : Nat} {y : Fin sp.n} (hy : y ∈ H (tr.time i))
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) {q : Nat} (hs : e.msg.slot = q + 1) (hrq : D.r ≤ q) :
    KStore.FrozenDomain (fun x k => KStore.ofKept (tr.state x k).fg) (tr.HonestBlocksAt H) y i
      (SupportedHeads tr H q) (AC.voterBlockTree sp e.readPoint ℓ.frame (q + 1)) := by
  have hrun := D.hrun
  have hd := hrun.time_nonneg i
  have hr := (acRun_upTo hrun D.hnc hd).localRun
  have hcT : AC.CastAt (tr.projAC.upTo (tr.time i)) y i ℓ e := AC.upTo_castAt.mpr ⟨le_rfl, hc⟩
  have hfr : ℓ.frame = Node.frame (tr.state y i) := frame_of_projAC_at hrun hy hc.1
  have hR := Healing.Growing.fg_reachable_at hrun hd (fun _ hk => hrun.time_mono hk.le) hy
  have hFr := KStore.ofKept_toFrame hR
  have hg : D.b₁ ≤ sp.ts q + sp.Δ := by
    have := ts_le_ts (sp := sp) hrq
    linarith only [this, D.hr.1]
  refine ⟨fun W hW => ?_, fun W hW B hB hBW => ?_, fun W hW hFW => ?_⟩
  · have := hW.1
    rw [hfr] at this
    rw [hFr]
    exact this
  · rw [hFr] at hB
    have hBW' : (Node.frame (tr.state y i)).Anc B W := by
      have h : (tr.state y i).fg.Anc B W := by
        simpa only [Store.Anc, KStore.ofKept_tree] using hBW
      exact Anc.restrict hB.2 h
    rw [← hfr] at hBW'
    rw [← hs] at hW ⊢
    exact AC.voterBlockTree_ancU hr.toU hrun.vstart hy hcT W hW B hBW'
  · obtain ⟨hWU, x, k, e', hv, hs', hWr⟩ := hW
    rw [KStore.ofKept_F] at hFW
    have hFW' : Anc (tr.HonestBlocksAt H) ℓ.frame.F W := by
      rw [hfr]
      exact hFW
    exact accepted_voter_tree_at hrun D.hnc hy hc hs hWU
      (honest_head_accepted_after_at hrun D.hnc hS hg hy hc hs hv hs' hWU hWr hFW') hFW'

/-- **G4 under the witnessed frame argument, in the outage run** (`ViableAtVote.inl`): at a vote
of slot `q + 1 ≥ r + 1` above `Σ.F` by `y` honest at its cut `i`, with receiver service from `b₁`,
`P` is in the viable tree of the voter block tree under Hi, and under Lo when a vote of slot
`≤ q` of a node honest at its cast extends `P`. -/
theorem viable_at_vote_witnessed_at {i : Nat} (hinv : OutageLockInv D i) {y : Fin sp.n}
    (hy : y ∈ H (tr.time i))
    (hS : ReceiverServiceAfterAt H (tr.HonestBlocksAt H) D.b₁ y tr.projAC)
    {ℓ : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y i ℓ e) {q : Nat} (hs : e.msg.slot = q + 1) (hrq : D.r ≤ q)
    (hFP : Anc (tr.HonestBlocksAt H) (tr.state y i).fg.F D.P)
    (hcase : HiAt tr H D.P y i ∨ ∃ x k e', HVoteAt tr H x k e' ∧ e'.msg.slot ≤ q ∧
      AC.VoteExtends (tr.HonestBlocksAt H) e'.msg D.P) :
    AC.ViableAtVote ℓ e (q + 1) D.P := by
  have hrun := D.hrun
  have hU := D.coherent
  have hw := witnessedRead_at hrun D.hnc i
  have hf := D.two_faults_lt_at hy ⟨_, projAC_callAt.1 hc.1⟩
  have hsrc := rows_sourced_witnessed_at D hinv hy hc hs
  have hFz := frozenDomain_at D hy hS hc hs hrq
  have hfr : ℓ.frame = Node.frame (tr.state y i) := frame_of_projAC_at hrun hy hc.1
  have hR := Healing.Growing.fg_reachable_at hrun (hrun.time_nonneg i)
    (fun _ hk => hrun.time_mono hk.le) hy
  have hFP' : Anc (tr.HonestBlocksAt H) (KStore.ofKept (tr.state y i).fg).F D.P := by
    rw [KStore.ofKept_F]; exact hFP
  have hres : D.P ∈ (KStore.ofKept (tr.state y i).fg).toFrame.viableTree
      (AC.voterBlockTree sp e.readPoint ℓ.frame (q + 1)) := by
    by_cases hHi : HiAt tr H D.P y i
    · obtain ⟨hPJ, hJP⟩ := hiAt_iff.1 hHi
      rw [← KStore.ofKept_J] at hPJ hJP
      exact KStore.viable_in_frozen_of_hi hw hy le_rfl hFz hFP' hf hsrc
        ⟨hPJ, fun he => hJP (by rw [he])⟩
    · obtain ⟨x, k, e', hv, hs', Hd, hHd, hHdr, hPHd⟩ := hcase.resolve_left hHi
      refine KStore.viable_in_frozen_of_lo hw hy le_rfl hFz hFP' hf hsrc (fun ⟨hPJ, hne⟩ => ?_)
        ⟨Hd, ⟨hHd, x, k, e', hv, hs', hHdr⟩, hPHd⟩
      rw [KStore.ofKept_J] at hPJ hne
      refine hHi (hiAt_iff.2 ⟨hPJ, fun hr => hne ?_⟩)
      have hJU : (tr.state y i).fg.J ∈ tr.HonestBlocksAt H :=
        ⟨y, i, tr.time i, hrun.time_nonneg i, fun _ hk => hrun.time_mono hk.le, hy,
          (Store.cache_invariants _ _ _ _ hR).2.1⟩
      have hPU : D.P ∈ tr.HonestBlocksAt H := by
        by_cases he : D.P = (tr.state y i).fg.J
        · exact he ▸ hJU
        · exact (Anc.mem hPJ he).1
      exact hU.1 hPU hJU hr.symm
  rw [KStore.ofKept_toFrame hR] at hres
  left
  have key : ∀ S, D.P ∈ (Node.frame (tr.state y i)).viableTree S →
      D.P ∈ ℓ.frame.viableTree S := fun S h => hfr ▸ h
  exact key _ hres

end Consensus.Goldilocks.Compose.Growing

end
