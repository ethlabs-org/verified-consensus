module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStepFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LocalPath
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Frame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomainFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.WalkFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The cast step above a FULL candidate, from a viability witness

Two slots after `b` the high left entries above `b` may lie on branches through different
children of `b`, so no single block need be above all of them. The witness of the cast step is
instead `ViableWitnessFull`: `b` is viable, or a child of `b` binding its payload has a viable
descendant below a block of the cast slot (from FullDomain's `viable_or_child`,
`castStore_viableWitnessFull`). The state step (`AC.tryHead_target_extends_of_viable_full`) and
the run step (`castBallot_above_full_of_viable`) put `⟨b, FULL⟩` in the walk domain through it. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

namespace AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams}

/-- **A viability witness on `⟨b, FULL⟩`'s side** at the store `st` for the cast slot `s`: `b` is
viable, or a child `c` of `b` binding `b`'s payload has a viable descendant `W`, itself below a
block of slot `s`. -/
def ViableWitnessFull (st : Goldilocks.Store sp.toParams (Header sp.n)) (b : Beacon sp.n)
    (s : Nat) : Prop :=
  st.IsViable b ∨ ∃ c ∈ st.tree, ChildBinds b c .full ∧ st.Anc b c ∧
    ∃ W ∈ st.tree, st.Anc c W ∧ st.IsViable W ∧ ∃ D ∈ st.tree, st.Anc W D ∧ D.slot = s

theorem viableWitnessFull_iff {st : Goldilocks.Store sp.toParams (Header sp.n)}
    {b : Beacon sp.n} {s : Nat} : ViableWitnessFull st b s ↔
    st.IsViable b ∨ ∃ c ∈ st.tree, ChildBinds b c .full ∧ st.Anc b c ∧
      ∃ W ∈ st.tree, st.Anc c W ∧ st.IsViable W ∧ ∃ D ∈ st.tree, st.Anc W D ∧ D.slot = s :=
  Iff.rfl

/-- A viable store descendant `W` of `b` in `S` puts every block of `S` between `F` and `b` in
the viable tree of `S` (ProposalViability's private `line_mem_viableTree_of_viable`). -/
theorem line_viableTree_of_viable {P : Goldilocks.Params} {ACP : Type}
    {st : Goldilocks.Store P ACP} {S : Set (NodeBlock P ACP)} {b W : NodeBlock P ACP}
    (hFb : st.Anc st.F b) (hW : W ∈ st.tree) (hWS : W ∈ S) (hbW : st.Anc b W)
    (hv : st.IsViable W) :
    ∀ B ∈ S, st.toFrame.Anc st.toFrame.F B → st.toFrame.Anc B b →
      B ∈ st.toFrame.viableTree S := by
  have hbW' : st.toFrame.Anc b W := by
    change Goldilocks.Anc st.toFrame.tree b W
    rw [Goldilocks.Store.toFrame_tree]
    exact Goldilocks.Anc.restrict hFb hbW
  intro B hBS hFB hBb
  have hWv : W ∈ st.toFrame.viableHeads := by
    rw [Goldilocks.Store.toFrame_viableHeads]
    exact ⟨hW, hFb.trans hbW, hv⟩
  exact ⟨hBS, hFB, W, hWS, hWv, hBb.trans hbW'⟩

variable {A : State sp.n} {t : Time}

/-- **An honest later-slot HEAD vote is at or above `⟨b, FULL⟩`, from a viability witness on
its FULL side.** -/
theorem tryHead_target_extends_of_viable_full {st : Goldilocks.Store sp.toParams (Header sp.n)}
    {acp₀ : Header sp.n} (hr : st.Reachable acp₀)
    (hTree : (eraseFrame st.toFrame).tree.Finite)
    (hRoot₀ : Set.InjOn (fun B : Beacon sp.n => B.root) st.toFrame.tree)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) (eraseFrame st.toFrame).tree)
    (hF : (eraseFrame st.toFrame).F ∈ (eraseFrame st.toFrame).tree)
    (hAnch : ∀ y : Node, (∃ B ∈ (eraseFrame st.toFrame).tree, B.root = y.root) →
      Extends (eraseFrame st.toFrame) ⟨(eraseFrame st.toFrame).F.root, .pending⟩ y)
    {b : Beacon sp.n} (hb : b ∈ st.tree) (hFbs : st.Anc st.F b)
    (hbs : b.slot + 1 < sp.slot t)
    (hVW : ViableWitnessFull st b (sp.slot t))
    (hS : let Φ := eraseFrame st.toFrame
      let S := {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ <
        ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
          ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C}
      eraseBlock b ∈ S ∧ ∀ B ∈ st.tree, st.Anc st.F B → st.Anc B b → eraseBlock B ∈ S)
    (hFull : let Φ := eraseFrame st.toFrame
      ∀ B ∈ Φ.tree, Extends Φ ⟨B.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload B A.holds A.sampled id ∧
      (A.targetStamp ⟨B.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Extends Φ ⟨B.root, .full⟩ ⟨C.root, .pending⟩) ∧
      freshFullReady sp A Φ (sp.slot t) ⟨B.root, .full⟩)
    (hTopReady : ReadyPayload b A.holds A.sampled id)
    (hTopStamp : A.targetStamp ⟨b.root, .full⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
      ∃ C ∈ (eraseFrame st.toFrame).tree, C.slot = sp.slot t ∧
        Extends (eraseFrame st.toFrame) ⟨b.root, .full⟩ ⟨C.root, .pending⟩)
    (seats Hn : Finset (Fin sp.n)) (hHs : Hn ⊆ seats)
    (hFault : 2 * (seats \ Hn).card < seats.card)
    (hPart : (views sp A (eraseFrame st.toFrame) t false).participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ a ∈ (views sp A (eraseFrame st.toFrame) t false).held,
      a.signer = k ∧ a ∈ (views sp A (eraseFrame st.toFrame) t false).support ∧
      Extends (eraseFrame st.toFrame) ⟨b.root, .full⟩ a.target ∧
      ∀ a' ∈ (views sp A (eraseFrame st.toFrame) t false).held, a'.signer = k → a' = a)
    (hAnchor : ∀ a d, (walk sp A (eraseFrame st.toFrame) t false).1.tallies.head?.bind
      Tally.walkDomain = some (a, d) →
      Extends (eraseFrame st.toFrame) ⟨b.root, .full⟩ a ∨
        Extends (eraseFrame st.toFrame) a ⟨b.root, .full⟩)
    (hReady : ∀ C ∈ (eraseFrame st.toFrame).tree,
      Extends (eraseFrame st.toFrame) ⟨C.root, .full⟩ ⟨b.root, .pending⟩ →
      ReadyPayload C A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (hTopObs : ReadyPayload b A.holds (fun p => ∃ u < sp.ts (sp.slot t) + sp.Δ,
        (⟨p.slot, p.root, p.payload⟩, u) ∈ A.observations) id)
    (self : Fin sp.n) :
    ∀ e ∈ (tryHead sp A (eraseFrame st.toFrame) t self).2, ∀ a, e.msg = .head a →
      Extends (eraseFrame st.toFrame) ⟨b.root, .full⟩ a.target := by
  obtain ⟨hbS, hLineS⟩ := hS
  have hFt : st.F ∈ st.toFrame.tree := by
    obtain ⟨hFm, -⟩ := Goldilocks.Store.cache_invariants _ _ _ _ hr
    exact ⟨hFm, .refl⟩
  have frame_anc : ∀ {X Y : Beacon sp.n}, st.Anc st.F X → st.Anc X Y →
      st.toFrame.Anc X Y := by
    intro X Y hFX hXY
    change Goldilocks.Anc st.toFrame.tree X Y
    rw [Goldilocks.Store.toFrame_tree]
    exact Goldilocks.Anc.restrict hFX hXY
  have hbt : b ∈ st.toFrame.tree := ⟨hb, hFbs⟩
  have hbΦ : eraseBlock b ∈ (eraseFrame st.toFrame).tree := ⟨b, hbt, rfl⟩
  -- a block below a block of the cast slot is in the frozen domain
  have inS : ∀ {X D : Beacon sp.n}, st.Anc st.F X → st.Anc X D → D ∈ st.tree →
      D.slot = sp.slot t → eraseBlock X ∈ {B ∈ (eraseFrame st.toFrame).tree |
        A.targetStamp ⟨B.root, .pending⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
          ∃ C ∈ (eraseFrame st.toFrame).tree, C.slot = sp.slot t ∧
            (eraseFrame st.toFrame).Anc B C} := by
    intro X D hFX hXD hD hDs
    have hX : X ∈ st.tree := by
      rcases Relation.ReflTransGen.cases_head hXD with h | ⟨_, hp, _⟩
      · exact h ▸ hD
      · exact hp.1
    refine ⟨⟨X, ⟨hX, hFX⟩, rfl⟩, Or.inr ⟨eraseBlock D,
      ⟨D, ⟨hD, hFX.trans hXD⟩, rfl⟩, hDs, anc_erase (frame_anc hFX hXD)⟩⟩
  -- the viable witness `W` above `b` in the frozen domain, and the top of the domain
  obtain ⟨W, hW, hbW, hWS, hWv, hTopB⟩ : ∃ W ∈ st.tree, st.Anc b W ∧
      eraseBlock W ∈ {B ∈ (eraseFrame st.toFrame).tree |
        A.targetStamp ⟨B.root, .pending⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
          ∃ C ∈ (eraseFrame st.toFrame).tree, C.slot = sp.slot t ∧
            (eraseFrame st.toFrame).Anc B C} ∧ st.IsViable W ∧
      (W = b ∨ ∃ c ∈ st.tree, ChildBinds b c .full ∧ st.Anc b c ∧ st.Anc c W ∧
        eraseBlock c ∈ {B ∈ (eraseFrame st.toFrame).tree |
          A.targetStamp ⟨B.root, .pending⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
            ∃ C ∈ (eraseFrame st.toFrame).tree, C.slot = sp.slot t ∧
              (eraseFrame st.toFrame).Anc B C}) := by
    rcases hVW with hv | ⟨c, hc, hbind, hbc, W, hW, hcW, hv, D, hD, hWD, hDs⟩
    · exact ⟨b, hb, .refl, hbS, hv, Or.inl rfl⟩
    · have hFc := hFbs.trans hbc
      exact ⟨W, hW, hbc.trans hcW, inS (hFc.trans hcW) hWD hD hDs, hv,
        Or.inr ⟨c, hc, hbind, hbc, hcW, inS hFc (hcW.trans hWD) hD hDs⟩⟩
  have hFG := line_viableTree_of_viable
    (S := {B ∈ st.toFrame.tree | eraseBlock B ∈ _}) hFbs hW ⟨⟨hW, hFbs.trans hbW⟩, hWS⟩ hbW hWv
  -- the line to `⟨b, PENDING⟩` in the walk domain
  have hPend : ∀ a d, (walk sp A (eraseFrame st.toFrame) t false).1.tallies.head?.bind
      Tally.walkDomain = some (a, d) → ∀ x, Extends (eraseFrame st.toFrame)
        ⟨(eraseFrame st.toFrame).F.root, .pending⟩ x →
        Extends (eraseFrame st.toFrame) x ⟨b.root, .pending⟩ → d x := by
    refine walkDomain_of_line hTree hRoot hF (b := eraseBlock b) hbΦ ?_ hFull
    intro B hB hFB hBb
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    obtain ⟨B₁, hB₁, hB₁e, hFB₁⟩ := anc_of_anc_erase hRoot₀ hFt hFB
    obtain ⟨b₁, hb₁, hb₁e, hBb₁⟩ := anc_of_anc_erase hRoot₀ hB₁ (hB₁e ▸ hBb)
    have hb₁ : b₁ = b := hRoot₀ hb₁ hbt (root_of_erase hb₁e)
    subst hb₁
    have hBS := hLineS B₁ hB₁.1 hB₁.2 (Goldilocks.Anc.mono (fun _ h => h.1) hBb₁)
    rw [hB₁e] at hBS
    exact viableTree_erase hRoot₀ hFt hbt hFG ⟨B₀, hB₀, rfl⟩ hBS hFB hBb
  -- `⟨b, FULL⟩` in the frozen domain
  have hTop : domain sp A (eraseFrame st.toFrame) {B ∈ (eraseFrame st.toFrame).tree |
      A.targetStamp ⟨B.root, .pending⟩ < ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨
        ∃ C ∈ (eraseFrame st.toFrame).tree, C.slot = sp.slot t ∧
          (eraseFrame st.toFrame).Anc B C} ⟨b.root, .full⟩ := by
    have hbV := viableTree_erase hRoot₀ hFt hbt hFG hbΦ hbS (anc_erase (frame_anc hFt.2 hFbs))
      .refl
    rcases hTopB with rfl | ⟨c, hc, hbind, hbc, hcW, hcS⟩
    · exact ⟨eraseBlock W, hbV, rfl, Or.inr ⟨fun _ => hTopReady, Or.inl ⟨W, ⟨hW, hFbs, hWv⟩, rfl⟩⟩⟩
    · have hFc := hFbs.trans hbc
      have hct : c ∈ st.toFrame.tree := ⟨hc, hFc⟩
      have hFGc := line_viableTree_of_viable
        (S := {B ∈ st.toFrame.tree | eraseBlock B ∈ _}) hFc hW ⟨⟨hW, hFc.trans hcW⟩, hWS⟩ hcW hWv
      exact ⟨eraseBlock b, hbV, rfl, Or.inr ⟨fun _ => hTopReady, Or.inr ⟨eraseBlock c,
        viableTree_erase hRoot₀ hFt hct hFGc ⟨c, hct, rfl⟩ hcS (anc_erase (frame_anc hFt.2 hFc))
          .refl, hbind⟩⟩⟩
  have hTopFresh : freshFullReady sp A (eraseFrame st.toFrame) (sp.slot t) ⟨b.root, .full⟩ := by
    intro B hB hBs hx
    have hBr : B.root = (eraseBlock b).root := (congrArg Node.root hx).symm
    obtain rfl := hRoot hB hbΦ hBr
    exact absurd hBs (by change b.slot + 1 ≠ sp.slot t; omega)
  have hDom := walkDomain_full_of_pending hPend hTop hTopStamp hTopFresh
  refine tryHead_target_extends_full hTree hRoot hF (b := eraseBlock b) hbΦ hbs
    (hAnch _ ⟨_, hbΦ, rfl⟩) seats Hn hHs hFault hPart hVotes
    (fun a d h => ⟨hAnchor a d h, hDom a d h⟩) hAnch ?_ self
  intro C hC hCb
  rcases extends_full_cases hCb with h | h
  · have hCr : C.root = (eraseBlock b).root := congrArg Node.root h
    obtain rfl := hRoot hC hbΦ hCr
    exact hTopObs
  · exact hReady C hC h

end AC

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An honest cast two slots after `b` is at or above `⟨b, FULL⟩`, from a viability witness.**
The FULL form of `castBallot_above`, with `hLine` giving `ViableWitnessFull` at every store the
cast can have read. -/
theorem castBallot_above_full_of_viable (hv : (epbsSystem ep V).Valid r) {v : V} {j : Nat}
    (hjl : j < r.2.events.length) (hvh : r.2.point.HonestAt v (r.2.cutTime (j + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j)
    {a : HeadVote (Fintype.card V)} (ha : q.emittedHead = some a)
    {b : Beacon (Fintype.card V)} (hb : b ∈ (Reads.atCut r v j).node.fg.tree)
    (hbF : (Reads.atCut r v (j + 1)).node.fg.Anc (Reads.atCut r v (j + 1)).node.fg.F b)
    (hbs : b.slot + 1 < (Family.params (Reads.atCut r v j)).slot q.time)
    (hLine : ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
        (Header (Fintype.card V)),
      st.Reachable (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload →
      BoundTree st.tree → q.frame = eraseFrame st.toFrame →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree →
      (∀ X ∈ st.tree, ∀ Y ∈ st.tree, (Reads.atCut r v (j + 1)).node.fg.Anc X Y → st.Anc X Y) →
      (∀ B ∈ st.tree, st.σ B.root = (Reads.atCut r v (j + 1)).node.fg.σ B.root) →
      b ∈ st.tree →
      AC.ViableWitnessFull st b ((Family.params (Reads.atCut r v j)).slot q.time))
    (hReady : ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams
        (Header (Fintype.card V)),
      q.frame = eraseFrame st.toFrame → (Reads.atCut r v j).node.fg.tree ⊆ st.tree →
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree → ∀ A : State (Fintype.card V),
      (Reads.atCut r v j).node.ac.heads ⊆ A.heads →
      (∀ e ∈ (Reads.atCut r v j).node.ac.blocks, e ∈ A.blocks ∨ (eraseBlock e.1, e.2) ∈ A.blocks) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.envelopes, x ∈ A.envelopes) →
      (∀ x ∈ (Reads.atCut r v j).node.ac.observations, x ∈ A.observations) →
      WalkInput (Family.params (Reads.atCut r v j)) q false A →
      CastReady (Family.params (Reads.atCut r v j)) st A q.time b ∧
        CastReadyTop (Family.params (Reads.atCut r v j)) st A q.time b)
    (seats Hn : Finset (Fin (Fintype.card V))) (hHs : Hn ⊆ seats)
    (hFault : 2 * (seats \ Hn).card < seats.card)
    (hPart : q.heads.participants ⊆ seats)
    (hVotes : ∀ k ∈ Hn, ∃ c ∈ q.heads.held, c.signer = k ∧ c ∈ q.heads.support ∧
      Extends q.frame ⟨b.root, .full⟩ c.target ∧ ∀ c' ∈ q.heads.held, c'.signer = k → c' = c)
    (hAnchor : ∀ x d, q.walkDomain = some (x, d) →
      Extends q.frame ⟨b.root, .full⟩ x ∨ Extends q.frame x ⟨b.root, .full⟩) :
    RunExtends r ⟨b.root, .full⟩ a.target := by
  obtain ⟨st, hr, hbt, hf, hlo, hhi, hFF, hanc, hσ⟩ := Family.castStore_in_cut hq ha
  obtain ⟨A, ⟨l1, l2, l3, l4⟩, -, -, -, -, -, hWI, -, -, -, -, ⟨self, e, he, hem⟩, -⟩ :=
    walkInput_of_head_cast_lower r hv hq ha
  have hbst : b ∈ st.tree := hlo hb
  have hFb : st.Anc st.F b := hanc _ (Goldilocks.Store.cache_invariants _ _ _ st hr).1 _ hbst
    (hFF.trans hbF)
  have hWit := hLine st hr hbt hf hhi hanc hσ hbst
  obtain ⟨hCR, hTop⟩ := hReady st hf hlo hhi A l1 l2 l3 l4 hWI
  obtain ⟨hS, hFull, hRd⟩ := castReady_iff.mp hCR
  obtain ⟨hTopReady, hTopStamp, hTopObs⟩ := castReadyTop_iff.mp hTop
  have hV : AC.views (Family.params (Reads.atCut r v j)) A q.frame q.time false = q.heads := by
    have := congrArg (fun l : List (Tally _) => l.head?.map Tally.heads) hWI
    simpa [AC.walk] using this
  have hwd : (AC.walk (Family.params (Reads.atCut r v j)) A q.frame q.time
      false).1.tallies.head?.bind Tally.walkDomain = q.walkDomain := by rw [hWI]; rfl
  rw [hf] at hV hwd hAnchor hVotes
  have hcoh := (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1
  have hR₀ : Set.InjOn (fun B : Beacon _ => B.root) st.toFrame.tree := fun X hX Y hY h =>
    hcoh.1 hX.1 hY.1 h
  have hext := AC.tryHead_target_extends_of_viable_full (A := A) (t := q.time) hr
    (AC.erase_finite hr) hR₀ (AC.erase_injOn hr) (AC.erase_F_mem hr) (AC.erase_anchored hbt)
    hbst hFb hbs hWit hS hFull hTopReady hTopStamp seats Hn hHs hFault
    (hV ▸ hPart) (hV ▸ hVotes) ?_ hRd hTopObs self e (hf ▸ he) a hem
  · have hsub := store_subset_honestBlocks hv (by omega : j + 1 ≤ r.2.events.length) hvh
    have hloc : LocalExtends (Reads.atCut r v (j + 1)) ⟨b.root, .full⟩ a.target :=
      localExtends_iff.mpr (extends_of_erase (Ψ := st.toFrame)
        (Φ := ⟨(Reads.atCut r v (j + 1)).node.fg.tree, (Reads.atCut r v (j + 1)).node.fg.F, ∅⟩)
        (fun X hX => hhi hX.1) hext)
    exact runExtends_of_local hsub (hsub (hhi hbst)) hloc
  · intro x d hd
    exact hAnchor x d (hwd.symm.trans hd)

end Consensus.EpbsGoldilocks

end
