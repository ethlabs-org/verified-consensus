module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.ReadCoverage
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.OpeningBatch
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastPayload
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Walk
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The raw walk at a healed read

Reader-state facts at an honest read cut used by the raw-head coverage of the healed read point
(`HealedHeadCovers`), stated for a general node `x` with its suppliers as premises: the live anchor
is comparable with `x` once every stored lock target held in the frame is comparable with `x` in the
run (`anchor_comparable_of_locks`); a node below the anchor is covered by the raw head, in
particular a protected prefix. For the opening, the reader's unexpired locks after its deadline are
comparable with it (`locks_comparable_opening`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The anchor at an honest cut is comparable with a frame node comparable with every live
lock.** If `x`'s block is in the cut's frame and every stored lock, unexpired at `t` and rooted
in the frame, has its target comparable with `x` in the run, then `x` is comparable with the
anchor in the frame (live targets are frame prefixes of such targets). -/
theorem anchor_comparable_of_locks (hclean : CleanRun r) {y : V} {k : Nat}
    (hcut : HonestCut r y k) {x : Node}
    (hxΦ : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = x.root)
    (t : Time)
    (hlocks : ∀ l ∈ (Reads.atCut r y k).node.ac.locks,
      (Family.params (Reads.atCut r y k)).slot t ≤ l.expiry →
      (∃ B ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, B.root = l.target.root) →
      CompatibleNodes r x l.target) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) x
        (AC.anchor (Family.params (Reads.atCut r y k)) (Reads.atCut r y k).node.ac
          (Goldilocks.Node.frame (Reads.atCut r y k).node) t) ∨
      Extends (Goldilocks.Node.frame (Reads.atCut r y k).node)
        (AC.anchor (Family.params (Reads.atCut r y k)) (Reads.atCut r y k).node.ac
          (Goldilocks.Node.frame (Reads.atCut r y k).node) t) x := by
  obtain ⟨-, hR, -, hanch⟩ := rawFrame_wellFormed r y k
  have local' {a b : Node}
      (ha : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = a.root)
      (hb : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, X.root = b.root)
      (h : RunExtends r a b) : Extends (Goldilocks.Node.frame (Reads.atCut r y k).node) a b := by
    obtain ⟨A, hA, hAr⟩ := ha
    obtain ⟨B, hB, hBr⟩ := hb
    exact extends_of_eraseFrame (extends_frame_of_run hclean hcut
      ⟨eraseBlock A, ⟨A, hA, rfl⟩, hAr⟩ ⟨eraseBlock B, ⟨B, hB, rfl⟩, hBr⟩ h)
  exact AC.anchor_comparable (sp := Family.params (Reads.atCut r y k))
    (A := (Reads.atCut r y k).node.ac) (t := t) (hanch x hxΦ)
    (fun l hl' => AC.live_comparable hR
      (fun l hl hexp hlΦ => (hlocks l hl hexp hlΦ).imp (local' hxΦ hlΦ) (local' hlΦ hxΦ)) hl')

/-- **The anchor of a reader past the opening's slot is comparable with the opening**
(`anchor_comparable_of_locks`, `locks_comparable_opening`), when the opening is in the frame. -/
theorem opening_anchor_comparable (hclean : CleanRun r) {g aR z : Time} {i : Nat}
    {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B)
    (margin : max g 0 + 4 * r.1.ΔAC ≤ evtTime r i)
    (deadline : evtTime r i + 6 * r.1.ΔAC ≤ z)
    (hD : DrainedFrom r g rh aR B.slot z) (unanimous : OpeningHeadUnanimous r B z)
    {y : V} {j : Nat} (hjc : HonestCut r y j) (hjz : r.2.cutTime j ≤ z)
    (hσ : B.slot + 1 ≤ (Family.params (Reads.atCut r y j)).slot (Reads.atCut r y j).time)
    (hBΦ : ∃ X ∈ (Goldilocks.Node.frame (Reads.atCut r y j).node).tree, X.root = B.root) :
    Extends (Goldilocks.Node.frame (Reads.atCut r y j).node) ⟨B.root, .pending⟩
        (AC.anchor (Family.params (Reads.atCut r y j)) (Reads.atCut r y j).node.ac
          (Goldilocks.Node.frame (Reads.atCut r y j).node) (Reads.atCut r y j).time) ∨
      Extends (Goldilocks.Node.frame (Reads.atCut r y j).node)
        (AC.anchor (Family.params (Reads.atCut r y j)) (Reads.atCut r y j).node.ac
          (Goldilocks.Node.frame (Reads.atCut r y j).node) (Reads.atCut r y j).time)
        ⟨B.root, .pending⟩ := by
  exact anchor_comparable_of_locks hclean hjc hBΦ _ fun l hl hexp _ =>
    locks_comparable_opening hclean hB margin deadline hD unanimous hjc hjz hl
      (hσ.trans hexp)

/-- **The raw walk's domain and splits on the line to a viable beacon.** At a cut whose frame holds
`b` in its viable tree, `b` of a slot at most the cut clock's: every node
between any `a` and `⟨b, PENDING⟩` is in the domain (`AC.domain_of_line`, FULL nodes by
`regular_full_line_ready`), and every resolved node strictly between them is of an older slot,
held in payload when FULL and one slot old (the `hdom` and `hsplit` premises of
`headReadAtCut_extends_of_majority`). -/
theorem walk_line_of_viable (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat}
    (hk : k ≤ r.2.events.length) {b : Beacon (Fintype.card V)}
    (hb : b ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree)
    (hbv : b ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).viableTree
      (Goldilocks.Node.frame (Reads.atCut r y k).node).tree)
    (hbs : b.slot ≤ (Family.params (Reads.atCut r y k)).slot (Reads.atCut r y k).time)
    (a : Node) :
    let L := Reads.atCut r y k
    let sp := Family.params L
    let Φ := Goldilocks.Node.frame L.node
    (∀ u, Extends Φ a u → Extends Φ u ⟨b.root, .pending⟩ → AC.domain sp L.node.ac Φ Φ.tree u) ∧
      ∀ C ∈ Φ.tree, ∀ st, st ≠ .pending → Extends Φ a ⟨C.root, st⟩ →
        Extends Φ ⟨C.root, st⟩ ⟨b.root, .pending⟩ → C.slot < sp.slot L.time ∧
          (sp.slot L.time = C.slot + 1 → st = .full → FullHeld L.node.ac.holds id C) := by
  intro L sp Φ
  obtain ⟨hTree, hRoot, hF, hanch⟩ := rawFrame_wellFormed r y k
  obtain ⟨-, -, W, hW, hWv, hbW⟩ := hbv
  have hLine : ∀ B ∈ Φ.tree, Φ.Anc Φ.F B → Φ.Anc B b → B ∈ Φ.viableTree Φ.tree :=
    fun B hB hFB hBb => ⟨hB, hFB, W, hW, hWv, hBb.trans hbW⟩
  have hFull := regular_full_line_ready hv hk (v := y) b
  refine ⟨fun u _ hub => ?_, fun C hC st hst _ hCb => ?_⟩
  · have hu : ∃ B ∈ Φ.tree, B.root = u.root := by
      rcases hub.cases_head with h | ⟨w, ⟨A, hA, hAr, -⟩, -⟩
      · exact ⟨b, hb, by rw [h]⟩
      · exact ⟨A, hA, hAr⟩
    exact AC.domain_of_line hTree hRoot hF hb hLine hFull (hanch u hu) hub
  · have hne : (⟨b.root, Status.pending⟩ : Node).root ≠ C.root := by
      intro he
      have hback : Extends Φ ⟨C.root, .pending⟩ ⟨C.root, st⟩ :=
        split_extends hC .pending st (fun h => (h rfl).elim)
      rw [← he] at hCb hback
      have := extends_antisymm hTree hRoot hCb hback
      simp only [Node.mk.injEq] at this
      exact hst this.2
    obtain ⟨st', D, hD, hbind, hist, hDb⟩ := extends_child hRoot hC hCb hne
    have hCD : C.slot < D.slot := hbind.2.1
    obtain ⟨E, hE, hEr, hDE⟩ := anc_of_extends hRoot hD hDb
    obtain rfl : E = b := hRoot hE hb hEr
    have hr := (AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)).1
    have hgeo : ∀ {P Q : Beacon (Fintype.card V)}, Goldilocks.ParentIn Φ.tree P Q →
        P.slot < Q.slot := by
      intro P Q ⟨hP, hQ, hpar⟩
      exact (Goldilocks.Store.accepted_tree _ _ _ _ hr).2.1.2 P hP.1 Q hQ.1 hpar
    have hDs : D.slot ≤ E.slot := slot_le_of_frame_anc hgeo hDE
    refine ⟨lt_of_lt_of_le hCD (hDs.trans hbs), fun _ hfull => ?_⟩
    subst hfull
    obtain ⟨P, hP, hPb, -⟩ := hFull C hC hCb
    exact ⟨P, hP, hPb⟩

end Consensus.EpbsGoldilocks

end
