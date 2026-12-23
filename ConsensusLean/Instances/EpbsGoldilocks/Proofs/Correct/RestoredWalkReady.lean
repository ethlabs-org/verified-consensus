module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Certificates
public import ConsensusLean.Instances.EpbsGoldilocks.Proofs.Correct.Persists
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.RestoredCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.EarlierFullReady
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.VoterDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.EarlyCut
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotStore
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.LineViable
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Cache
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RecordTransport
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.EffTargetLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares

/-! # The restored cast walk: domain and FULL readiness

At a restored cast `v` (slot `s + 1`, reader `y`, emitting entry `p` of event `i`) after an
emitted predecessor `u` of slot `s`, every FULL node of the cast frame below a node `P ⪯ u.target`
has a ready payload in the emitting walk's input state `A`, sampled before `ts (s + 1) + Δ`, and
the walk's recorded domain holds every node below `P` (`restored_cast_walk_domain_ready_of`).

The frame is the erasure of the store before the call, so a FULL frame node below `P` is the
erasure of an honest stored block whose FULL node is below `u.target` in the run. The
predecessor's FULL sources reach the cast event's starting cut in time
(`restored_full_ready_at_cut`), with a sample before the cast's event, which is at most
`ts (s + 1) + Δ`; the walk's input state `A` keeps the cut's envelopes and observations. The domain
holds the line through a frozen viable head above `P`'s block (`frozen_viable_line`). -/

public section

namespace Consensus.ProtocolBlocks

open Consensus.Goldilocks

section ViableNamed

variable {Pr : Consensus.Goldilocks.Params} {ACP : Type} {acp₀ : ACP}
  {st : Consensus.Goldilocks.Store Pr ACP}

/-- **A block whose line is honestly targeted is viable, or has a viable honestly named block
above it.** If every certificate of the store has a row with `G`, and every such row names a
block comparable with `Pb`, then `Pb` is viable, or some viable block above `Pb` is the block named
by such a row: the entry of the height below the top (or `Σ.J` when the justification
is at that height), itself a height entry at the height below the top. -/
theorem viable_or_named_above (hr : st.Reachable acp₀) {G : FG.Att Pr.n → Prop}
    (hG : st.CertRows G) {Pb : NodeBlock Pr ACP} (hPb : Pb ∈ st.tree)
    (hT : ∀ Y ∈ st.tree, ∀ a ∈ Y.fgPayload, G a → 0 < a.h →
      ∀ E ∈ st.tree, E.root = a.T → st.Anc E Pb ∨ st.Anc Pb E) :
    st.IsViable Pb ∨ ∃ E ∈ st.tree, st.Anc Pb E ∧ st.IsViable E ∧
      (st.σ E.root).h + 1 = st.hmax ∧ (st.σ E.root).Th = E.root ∧
      ∃ Y ∈ st.tree, ∃ a ∈ Y.fgPayload, G a ∧ a.T = E.root := by
  have hcoh := (Goldilocks.Store.accepted_tree Pr ACP acp₀ _ hr).2.1
  obtain ⟨-, hJt, -, ⟨K, hK, hKJ, hKj⟩, -, ⟨X, hX, hXh⟩, -⟩ :=
    Goldilocks.Store.cache_invariants _ _ _ _ hr
  by_cases hm : st.hmax ≤ (st.σ Pb.root).h
  · exact Or.inl (Or.inl hm)
  push Not at hm
  have hP1 := hj_lt_h hr hPb
  have hjm := hj_lt_hmax_of_reachable hr
  by_cases hj : st.hj + 1 < st.hmax
  · -- the honest entry of the height below the top
    obtain ⟨Z, -, hZX, hZh, Y, hY, a, ha, haH, hah, haT⟩ :=
      entry_att_of_lt hr hG hX (st.hmax - 1) (by omega) (by omega)
    obtain ⟨E, hE, hEX, hEh, hET⟩ :=
      Goldilocks.Store.entry_at_height Pr ACP hr hX (h := st.hmax - 1) (by omega) (by omega)
    have hZT : (st.σ Z.root).Th = E.root := by
      rcases Anc.total hcoh hZX hEX with h | h
      · exact (Healing.Th_eq_of_anc hr h (by omega)).symm.trans hET
      · exact (Healing.Th_eq_of_anc hr h (by omega)).trans hET
    rcases hT Y hY a ha haH (by omega) E hE (hZT ▸ haT).symm with hEP | hPE
    · have := Healing.h_le_of_store_anc hr hEP
      exact Or.inl (Or.inr ⟨by omega, Or.inl hj⟩)
    · exact Or.inr ⟨E, hE, hPE, Or.inr ⟨by omega, Or.inl hj⟩, by omega, hET, Y, hY, a, ha, haH,
        hZT ▸ haT⟩
  · -- the justification, an honest entry at the height below the top
    obtain ⟨J', hJ', hJr, hJK, hcase⟩ := Goldilocks.Store.J_entry_hj Pr ACP hr hK
    obtain rfl : J' = st.J := hcoh.1 hJ' hJt (hJr.trans hKJ)
    rcases hcase with ⟨-, h0⟩ | ⟨hJh, hJT⟩
    · omega
    obtain ⟨Y, hY, a, ha, haH, hah, haT⟩ := J_honest_att hr hG (H := 0) (by omega)
    rcases hT Y hY a ha haH hah st.J hJt haT.symm with hJP | hPJ
    · have := Healing.h_le_of_store_anc hr hJP
      exact Or.inl (Or.inr ⟨by omega, Or.inr hJP⟩)
    · exact Or.inr ⟨st.J, hJt, hPJ, Or.inr ⟨by omega, Or.inr .refl⟩, by omega, hJT, Y, hY, a, ha,
        haH, haT⟩

end ViableNamed

end Consensus.ProtocolBlocks

namespace Consensus.EpbsGoldilocks.Correct

open Goldilocks ProtocolBlocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

open Classical FGProjection.RunCuts in
/-- **A frozen viable line above a protected node.** At a call `(y, i, p)` of an honest reader,
let the blocks below `X`'s block `Bx` be stamped in `A` before the freeze. Then the call frame has
a viable head `W` above `Bx` whose whole line is in the voter walk's domain set; for a
non-PENDING `X`, `W` is `X`'s block or above `X` with `X`'s binding. `W` is `Bx` when viable;
otherwise `timing` supplies a viable block above `Bx` (with `X` below it when `X` is not
PENDING) whose line is stamped before the freeze or below a current-slot block. -/
theorem frozen_viable_line (clean : CleanRun r)
    {y : V} {i p : Nat} (hi : HonestCut r y (i + 1)) {X : Node} {Bx : Beacon (Fintype.card V)}
    (hBx : Bx ∈ (fgBeforeCall r y i p).tree) (hBxr : Bx.root = X.root)
    (hFBx : (fgBeforeCall r y i p).Anc (fgBeforeCall r y i p).F Bx)
    {A : State (Fintype.card V)} {t : Time}
    (early : ∀ B ∈ (fgBeforeCall r y i p).tree, (fgBeforeCall r y i p).Anc B Bx →
      A.targetStamp ⟨B.root, .pending⟩ < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze
        (Family.params (Reads.atCut r y i)) ((Family.params (Reads.atCut r y i)).slot t)))
    (timing : ¬ (fgBeforeCall r y i p).IsViable Bx →
      ∃ W ∈ (fgBeforeCall r y i p).tree, (fgBeforeCall r y i p).Anc (fgBeforeCall r y i p).F W ∧
        (fgBeforeCall r y i p).IsViable W ∧ (fgBeforeCall r y i p).Anc Bx W ∧
        (X.status ≠ .pending → RunExtends r X ⟨W.root, .pending⟩) ∧
        ∀ B ∈ (fgBeforeCall r y i p).tree, (fgBeforeCall r y i p).Anc B W →
          A.targetStamp ⟨B.root, .pending⟩ < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze
            (Family.params (Reads.atCut r y i)) ((Family.params (Reads.atCut r y i)).slot t)) ∨
          ∃ C ∈ (fgBeforeCall r y i p).tree,
            (fgBeforeCall r y i p).Anc (fgBeforeCall r y i p).F C ∧
            C.slot = (Family.params (Reads.atCut r y i)).slot t ∧
            (fgBeforeCall r y i p).Anc B C) :
    let st := fgBeforeCall r y i p
    let Φ := eraseFrame st.toFrame
    ∃ W ∈ Φ.tree, W ∈ Φ.viableHeads ∧ Φ.Anc (eraseBlock Bx) W ∧
      (∀ B ∈ Φ.tree, Φ.Anc B W →
        B ∈ voterDomainSet (Family.params (Reads.atCut r y i)) A Φ t) ∧
      (X.status ≠ .pending → W.root = X.root ∨ Extends Φ X ⟨W.root, .pending⟩) := by
  intro st Φ
  let sp := Family.params (Reads.atCut r y i)
  have hr := reachable_fgBeforeCall (r := r) y i p
  have hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) st.toFrame.tree :=
    fun _ h _ h' e => (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1.1 h.1 h'.1 e
  -- the line below a block of the frame, from pre-freeze stamps or current-slot blocks above
  have lineBelow : ∀ {Z : Beacon (Fintype.card V)}, Z ∈ st.tree → st.Anc st.F Z →
      (∀ B ∈ st.tree, st.Anc B Z → A.targetStamp ⟨B.root, .pending⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ C ∈ st.tree, st.Anc st.F C ∧ C.slot = sp.slot t ∧ st.Anc B C) →
      ∀ B ∈ Φ.tree, Φ.Anc B (eraseBlock Z) → B ∈ voterDomainSet sp A Φ t := by
    rintro Z hZ hFZ hst _ ⟨B, hB, rfl⟩ hBZ
    obtain ⟨Z₀, hZ₀, hZe, hBZ₀⟩ := anc_of_anc_erase hinj hB hBZ
    obtain rfl : Z₀ = Z := hinj hZ₀ ⟨hZ, hFZ⟩ (root_of_erase hZe)
    have hmem : eraseBlock B ∈ Φ.tree := ⟨B, hB, rfl⟩
    rw [voterDomainSet_eq (sp := sp) (A := A) (Φ := Φ) (t := t)]
    split
    · exact hmem
    refine voterSet_iff.mpr ⟨hmem, ?_⟩
    rcases hst B hB.1 (Goldilocks.Anc.mono (fun _ h => h.1) hBZ₀) with hs | ⟨C, hC, hFC, hCs, hBC⟩
    · exact Or.inl hs
    · exact Or.inr ⟨eraseBlock C, ⟨C, ⟨hC, hFC⟩, rfl⟩, hCs,
        anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict hB.2 hBC)⟩
  have hBxF : Bx ∈ st.toFrame.tree := ⟨hBx, hFBx⟩
  by_cases hv : st.IsViable Bx
  · exact ⟨eraseBlock Bx, ⟨Bx, hBxF, rfl⟩, ⟨Bx, ⟨hBx, hFBx, hv⟩, rfl⟩, .refl,
      lineBelow hBx hFBx (fun B hB h => Or.inl (early B hB h)), fun _ => Or.inl hBxr⟩
  obtain ⟨W, hW, hFW, hWv, hBxW, hbind, hline⟩ := timing hv
  have hWF : W ∈ st.toFrame.tree := ⟨hW, hFW⟩
  refine ⟨eraseBlock W, ⟨W, hWF, rfl⟩, ⟨W, ⟨hW, hFW, hWv⟩, rfl⟩,
    anc_erase (Φ := st.toFrame) (Goldilocks.Anc.restrict hFBx hBxW),
    lineBelow hW hFW hline, fun hs => Or.inr ?_⟩
  exact frame_extends_of_runExtends (honestBlocks_root_inj clean) hr
    (fgBeforeCall_honestBlocks clean.1 (Nat.lt_of_succ_le hi.1) hi.2)
    ⟨eraseBlock Bx, ⟨Bx, hBxF, rfl⟩, hBxr⟩ ⟨eraseBlock W, ⟨W, hWF, rfl⟩, rfl⟩ (hbind hs)

open Classical in
/-- **Domain and FULL readiness of the restored cast walk** (the two conjuncts of
`restored_cast_walk_domain_ready`) for the fixed origin `P`. A FULL frame node below `P` is below
the predecessor's target, so its payload is ready at the cast's starting cut
(`restored_full_ready_at_cut`), which the walk's input `A` keeps. A frozen viable line rises above
`P`'s block (`frozen_viable_line`), so the recorded domain holds every node below `P`
(`dq_on_line`); a FULL target supplies its own readiness and stamp. Inputs beyond
the cast: the cast cut's pools in `A`; the predecessor's refined path from `P` and its target's
block in the store before the freeze; the pre-freeze stamps below `P`'s block (`early`); when
that block is not viable, a viable block above it (with `P`'s binding when `P` is not PENDING)
whose line is stamped before the freeze or below a current-slot block (`timing`); and a FULL
target's stamp. -/
theorem restored_cast_walk_domain_ready_of (clean : CleanRun r) {b₁ : Time}
    (post : PostStopService r b₁)
    {v u : HeadVote (Fintype.card V)} {i p j : Nat} {q : Tally (Fintype.card V)} {P : Node}
    (hq : q ∈ Reads.talliesAt r (r.2.key v.signer) i) (hqv : q.emittedHead = some v)
    (cast : HonestHeadAt r (r.2.key v.signer) i p v)
    (prior : EmittedAt r u j) (slot : v.slot = u.slot + 1)
    (restore : b₁ ≤ 4 * r.1.ΔAC * u.slot + r.1.ΔAC)
    (path : RunExtends r P u.target)
    (above : Extends q.frame ⟨q.frame.F.root, .pending⟩ P)
    {e : LogEntry (Family.params (Reads.atCut r (r.2.key v.signer) i))}
    {ℓ : ACLabel (epbsAC (Family.params (Reads.atCut r (r.2.key v.signer) i)))}
    (he : (eventLog r (r.2.key v.signer) i)[p]? = some e) (hc : e.cut = .ac ℓ)
    (hqf : q.frame = eraseFrame ℓ.frame) {A : State (Fintype.card V)}
    (hWI : WalkInput (Family.params (Reads.atCut r (r.2.key v.signer) i)) q false A)
    (hKeep : ∀ x ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.blocks,
      x ∈ A.blocks ∨ (eraseBlock x.1, x.2) ∈ A.blocks)
    (hEnv : ∀ x ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.envelopes, x ∈ A.envelopes)
    (hObs : ∀ x ∈ (Reads.atCut r (r.2.key v.signer) i).node.ac.observations,
      x ∈ A.observations)
    {k : Nat} (hki : k ≤ i) {B₀ : Beacon (Fintype.card V)}
    (hB₀ : B₀ ∈ (Reads.atCut r (r.2.key v.signer) k).node.fg.tree)
    (hB₀r : B₀.root = u.target.root)
    (hkf : r.2.cutTime k < Goldilocks.AC.freeze (Family.params (Reads.atCut r (r.2.key v.signer) i))
      ((Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time))
    (pathF : Extends q.frame P u.target)
    (early : ∀ Bx ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree, Bx.root = P.root →
      ∀ B ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree,
      (fgBeforeCall r (r.2.key v.signer) i p).Anc B Bx →
      A.targetStamp ⟨B.root, .pending⟩ < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze
        (Family.params (Reads.atCut r (r.2.key v.signer) i))
        ((Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time)))
    (timing : ∀ Bx ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree, Bx.root = P.root →
      ¬ (fgBeforeCall r (r.2.key v.signer) i p).IsViable Bx →
      ∃ W ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree,
        (fgBeforeCall r (r.2.key v.signer) i p).Anc (fgBeforeCall r (r.2.key v.signer) i p).F W ∧
        (fgBeforeCall r (r.2.key v.signer) i p).IsViable W ∧
        (fgBeforeCall r (r.2.key v.signer) i p).Anc Bx W ∧
        (P.status ≠ .pending → RunExtends r P ⟨W.root, .pending⟩) ∧
        ∀ B ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree,
          (fgBeforeCall r (r.2.key v.signer) i p).Anc B W →
          A.targetStamp ⟨B.root, .pending⟩ < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze
            (Family.params (Reads.atCut r (r.2.key v.signer) i))
            ((Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time)) ∨
          ∃ C ∈ (fgBeforeCall r (r.2.key v.signer) i p).tree,
            (fgBeforeCall r (r.2.key v.signer) i p).Anc
              (fgBeforeCall r (r.2.key v.signer) i p).F C ∧
            C.slot = (Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time ∧
            (fgBeforeCall r (r.2.key v.signer) i p).Anc B C)
    (fullStamp : u.target.status = .full →
      A.targetStamp u.target < Goldilocks.AC.ETime.of (Goldilocks.AC.freeze
        (Family.params (Reads.atCut r (r.2.key v.signer) i))
        ((Family.params (Reads.atCut r (r.2.key v.signer) i)).slot q.time))) :
    let sp := Family.params (Reads.atCut r (r.2.key v.signer) i)
    (∀ a d, q.walkDomain = some (a, d) → ∀ z, Extends q.frame z P → d z) ∧
      (∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ P →
        ReadyPayload C A.holds (fun E => ∃ t < sp.ts (sp.slot q.time) + sp.Δ,
          (⟨E.slot, E.root, E.payload⟩, t) ∈ A.observations) id) := by
  intro sp
  have hv := clean.1
  set y := r.2.key v.signer
  obtain ⟨hi, hy, _⟩ := honestHeadAt_iff.mp cast
  have hi' : HonestCut r y (i + 1) := ⟨Nat.succ_le_of_lt hi, hy⟩
  have hsub : (fgBeforeCall r y i p).tree ⊆ HonestBlocks r := fgBeforeCall_honestBlocks hv hi hy
  have hframe : q.frame = eraseFrame (fgBeforeCall r y i p).toFrame := by
    rw [hqf, acCall_frame_eq_replay he hc]
  have hslot : sp.slot q.time = v.slot := (cast_times hv hq hqv (by omega)).1
  have ready : ∀ C ∈ q.frame.tree, Extends q.frame ⟨C.root, .full⟩ P →
      ReadyPayload C A.holds (fun E => ∃ t < sp.ts (sp.slot q.time) + sp.Δ,
        (⟨E.slot, E.root, E.payload⟩, t) ∈ A.observations) id := by
    intro C hC hCP
    have hrun := (runExtends_of_tally hv hi hy hq hCP).trans path
    have awake := cast_awakeOnClosed hv hq hqv hy
    rw [slot, Nat.add_sub_cancel] at awake
    rw [hframe] at hC
    obtain ⟨D, ⟨hD, -⟩, rfl⟩ := hC
    obtain ⟨E, ⟨t, ht⟩, bind, τ, hτ, hobs⟩ :=
      restored_full_ready_at_cut clean post cast prior slot restore awake (hsub hD) hrun
    refine ⟨E, ⟨t, hEnv _ ht⟩, bind, τ, ?_, hObs _ hobs⟩
    rw [hslot]
    exact hτ.trans_le (head_cast_sends hv hq hqv).2.2.2
  refine ⟨fun aq dq hqd => ?_, ready⟩
  -- `P`'s block `Bx` in the call store and the frozen viable head `W` above it
  obtain ⟨-, -, -, -, -, -, hinj, -⟩ := walkInput_of_head_cast_lower r hv hq hqv
  obtain ⟨hFrame, -, -⟩ := castFrame_line hv hq hqv
  obtain ⟨Bq, hBq, hBqr⟩ := root_of_extends ⟨_, cast_frame_F_mem r hv hq hqv, rfl⟩ above
  have hBq' := hBq
  rw [hframe] at hBq'
  obtain ⟨Bx, ⟨hBx, hFBx⟩, rfl⟩ := hBq'
  obtain ⟨W, hW, hWv, hBW, frozen, hTopW⟩ := frozen_viable_line (t := q.time) clean hi' hBx
    hBqr hFBx (early Bx hBx hBqr) (timing Bx hBx hBqr)
  rw [← hframe] at hW hWv hBW frozen hTopW
  have line {B : Beacon (Fintype.card V)} (hB : B ∈ q.frame.tree) (h : q.frame.Anc B W) :
      B ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time) :=
    ⟨frozen B hB h, hFrame B hB, W, frozen W hW .refl, hWv, h⟩
  have hViable : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .pending⟩ P →
      B ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time) := by
    intro B hB hBP
    obtain ⟨D, hD, hDr, hBD⟩ := anc_of_extends hinj hB hBP
    obtain rfl : D = eraseBlock Bx := hinj hD hBq (hDr.trans hBqr.symm)
    exact line hB (hBD.trans hBW)
  have hTop : P.status ≠ .pending → ∀ B ∈ q.frame.tree, B.root = P.root →
      B ∈ q.frame.viableHeads ∨
        ∃ C ∈ q.frame.viableTree (voterDomainSet sp A q.frame q.time), ChildBinds B C P.status := by
    intro hs B hB hBr
    by_cases hWB : W.root = B.root
    · obtain rfl : W = B := hinj hW hB hWB
      exact Or.inl hWv
    have hPW : Extends q.frame ⟨B.root, P.status⟩ ⟨W.root, .pending⟩ := by
      rw [hBr]
      exact (hTopW hs).resolve_left (hBr ▸ hWB)
    obtain ⟨st, C, hC, hbind, hst, hCW⟩ := extends_child hinj hB hPW hWB
    obtain ⟨D, hD, hDr, hCD⟩ := anc_of_extends hinj hC hCW
    obtain rfl : D = W := hinj hD hW hDr
    exact Or.inr ⟨C, line hC hCD, hst.resolve_left hs ▸ hbind⟩
  -- FULL nodes: below the target's PENDING form by the early cut, or the FULL target itself
  have hB₀h : B₀ ∈ HonestBlocks r :=
    honestBlocks_of_cut hv (honestCut_of_le hv (hki.trans (Nat.le_succ i)) hi') hB₀
  have hB₀s := (emitted_target_shape hv clean.2 prior hB₀h hB₀r).1
  have checks := cast_full_checks_of_early_cut hv hq hqv (by omega) hki hB₀ (by omega) hKeep hEnv
    hObs hkf hinj
  have full : ∀ B ∈ q.frame.tree, Extends q.frame ⟨B.root, .full⟩ P →
      ReadyPayload B A.holds A.sampled id ∧ A.targetStamp ⟨B.root, .full⟩ <
        Goldilocks.AC.ETime.of (Goldilocks.AC.freeze sp (sp.slot q.time)) ∧
      AC.freshFullReady sp A q.frame (sp.slot q.time) ⟨B.root, .full⟩ := by
    intro B hB hBP
    have h : Extends q.frame ⟨B.root, .full⟩ ⟨B₀.root, u.target.status⟩ := by
      rw [hB₀r]
      exact hBP.trans pathF
    by_cases hs : u.target.status = .pending
    · exact checks B hB (hs ▸ h)
    rcases extends_split_cases hs h with he | he
    swap
    · exact checks B hB he
    have hu : (⟨B.root, .full⟩ : Node) = u.target := by rw [he, hB₀r]
    obtain ⟨E, hEh, bind, t, -, hobs⟩ := ready B hB hBP
    refine ⟨⟨E, hEh, bind, t, hobs⟩, hu ▸ fullStamp (congrArg Node.status hu).symm, ?_⟩
    -- a FULL target is of an earlier slot, so it is not fresh
    intro D hD hDs hDz
    rw [hframe] at hD
    obtain ⟨E, ⟨hE, -⟩, rfl⟩ := hD
    obtain ⟨hEs, hEp⟩ := emitted_target_shape hv clean.2 prior (hsub hE)
      (congrArg Node.root (hDz.symm.trans hu))
    have hne : E.slot ≠ u.slot := fun h => hs (hEp h)
    have hDs' : E.slot + 1 = sp.slot q.time := hDs
    omega
  have hx : ∃ B ∈ q.frame.tree, B.root = P.root := ⟨_, hBq, hBqr⟩
  have fullNode {z : Node} (hz : Extends q.frame z P) (hzf : z.status = .full) :
      ∃ B ∈ q.frame.tree, z = ⟨B.root, .full⟩ := by
    obtain ⟨B, hB, hBr⟩ := root_of_extends_left hx hz
    exact ⟨B, hB, by rw [hBr, ← hzf]⟩
  refine dq_on_line hWI hqd hinj hx hViable (fun B hB h => (full B hB h).1) hTop
    (fun z hz hzf => ?_) (fun z hz => ?_)
  · obtain ⟨B, hB, rfl⟩ := fullNode hz hzf
    exact Or.inr (Or.inl (full B hB hz).2.1)
  · by_cases hzf : z.status = .full
    · obtain ⟨B, hB, rfl⟩ := fullNode hz hzf
      exact (full B hB hz).2.2
    · exact fun D _ _ hDz => (hzf (by rw [hDz])).elim

end Consensus.EpbsGoldilocks.Correct

end
