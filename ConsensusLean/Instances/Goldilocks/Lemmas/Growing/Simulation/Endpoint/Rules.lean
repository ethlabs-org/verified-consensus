module
public import ConsensusLean.Lemmas.Model.Accepted
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Defs
public import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Chains
public import ConsensusLean.Milestones.Shape.Claims
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Groups
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.NoColl
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Publication
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.State
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Simulation.Wire
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Regimes.Outputs
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.BlockView
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.ReadTransport
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.RunSchedule
import ConsensusLean.Instances.Goldilocks.Lemmas.Simulation.Transport
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Reach
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.FGChain.Accountable.Results
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Safety

public section

/-! # What the rules of a run give, whatever is forged

The rows of Goldilocks that assume nothing about signatures: `rules_nested` (final is a prefix of
confirmed), `rules_finalMonotone` (final never rolls back) and `rules_finalAccountable` (conflicting
final reads convict a third, or nodes saw a hash collision). They follow from the handlers' cut law
at each node alone: its finality store is reachable, and an accepted block is in its view. -/

namespace Consensus.Goldilocks.Compose

open Node

variable {P : Params} {A : NodeAC P}

/-- **The laws of one node of a trace**: it starts from an initial state, each call obeys the
handlers and belongs to an event, and what arrives passed the wire checks and came from the slot's
proposer. Nothing is said about signatures or about other nodes. -/
structure NodeLaws (proposer : Nat → Fin P.n) (dg : Digest (List (FG.Att P.n)) A.Payload)
    (tr : RunTrace A) (y : Fin P.n) : Prop where
  init : ∃ ac, tr.init y = Node.initWith A ac
  cutLaw : ∀ i c, tr.CallAt y i c → CutStep y (tr.time i) (tr.state y i) c (tr.post i)
  grouped : ∀ i c, tr.CallAt y i c → ∃ j e, tr.InGroup proposer dg y j i (tr.time i) e
  wire : ∀ j t e, tr.GroupAt proposer dg y j t e → WireOK dg e
  credential : ∀ j t B, tr.GroupAt proposer dg y j t (.block B) → B.proposer = proposer B.slot

namespace NodeLaws

variable {proposer : Nat → Fin P.n} {dg : Digest (List (FG.Att P.n)) A.Payload}
  {tr : RunTrace A} {y : Fin P.n}

/-- The node's finality store is reachable. -/
theorem reachable (h : NodeLaws proposer dg tr y) (i : Nat) :
    (tr.state y i).fg.Reachable A.genesisPayload := by
  induction i with
  | zero =>
    obtain ⟨ac, h0⟩ := h.init
    rw [Trace.state, h0]
    exact .refl
  | succ i ih =>
    by_cases hc : ∃ c, tr.CallAt y i c
    · obtain ⟨c, hc⟩ := hc
      rw [tr.state_succ_of_call hc]
      exact (chain_fg y (.cons (h.cutLaw i c hc) (.nil _)) ih).1
    · rw [tr.state_succ_of_not fun c h => hc ⟨c, h⟩]
      exact ih

/-- The node's tree only grows, and its finalized block moves only to a descendant. -/
theorem mono (h : NodeLaws proposer dg tr y) {i j : Nat} (hij : i ≤ j) :
    (tr.state y i).fg.tree ⊆ (tr.state y j).fg.tree ∧
      (tr.state y j).fg.Anc (tr.state y i).fg.F (tr.state y j).fg.F := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨subset_rfl, .refl⟩
  | succ j _ ih =>
    by_cases hc : ∃ c, tr.CallAt y j c
    · obtain ⟨c, hc⟩ := hc
      obtain ⟨-, hT, hF⟩ := chain_fg y (.cons (h.cutLaw j c hc) (.nil _)) (h.reachable j)
      rw [tr.state_succ_of_call hc]
      exact ⟨ih.1.trans hT, (Anc.mono hT ih.2).trans hF⟩
    · rw [tr.state_succ_of_not fun c h => hc ⟨c, h⟩]
      exact ih

/-- A block of the node's tree is genesis or was accepted by the node before. -/
theorem tree_cases (h : NodeLaws proposer dg tr y) {i : Nat} {X : A.Blk}
    (hX : X ∈ (tr.state y i).fg.tree) :
    X = P.genesisBlock A.genesisPayload ∨ ∃ k < i, tr.AcceptAt y k X :=
  tree_cases_of h.init.choose_spec h.cutLaw hX

/-- A block that the node accepted has its digest as root, its slot's proposer, and is not
genesis. -/
theorem accept_facts (h : NodeLaws proposer dg tr y) {k : Nat} {X : A.Blk}
    (hk : tr.AcceptAt y k X) :
    X.RootOk dg ∧ X.proposer = proposer X.slot ∧ X.root ≠ P.genesisRoot := by
  obtain ⟨j, e, hg, hjk, hkj⟩ := h.grouped k _ hk
  have hl := (hg.2.1 (k - j) (by omega)).2.2.2.2
  rw [Nat.add_sub_cancel' hjk, hk.2] at hl
  have hx := (List.getElem?_eq_getElem (by omega)).trans hl.symm
  have hroot : X.root ≠ P.genesisRoot := fun hr => by
    obtain ⟨-, -, -, hnew, -⟩ := Store.onBlock_eq_some (h.cutLaw k _ hk).2.1
    have hG := (Store.accepted_tree _ _ _ _ (h.reachable k)).2.2.1
    change (tr.state y k).fg.blocks P.genesisRoot = some _ at hG
    rw [← hr, hnew] at hG
    cases hG
  rcases exec_block proposer dg y _ _ e hx with
    ⟨rfl, -⟩ | ⟨x, due, rfl, -, hp, d, p, -, rfl, -⟩
  · exact ⟨(h.wire j _ _ hg).1, h.credential j _ X hg, hroot⟩
  · exact ⟨rfl, hp.2.2.symm, hroot⟩

/-- The blocks that the nodes `H` hold at any time. -/
def Held (tr : RunTrace A) (H : Set (Fin P.n)) : Set A.Blk :=
  {B | ∃ y ∈ H, ∃ i, B ∈ (tr.state y i).fg.tree}

theorem mem_held {H : Set (Fin P.n)} {B : A.Blk} :
    B ∈ Held tr H ↔ ∃ y ∈ H, ∃ i, B ∈ (tr.state y i).fg.tree := by rfl

/-- Without a collision, the blocks that nodes hold form one tree. -/
theorem coherent {H : Set (Fin P.n)} (h : ∀ y ∈ H, NodeLaws proposer dg tr y)
    (hnc : NoCollRun dg tr) : Coherent (Held tr H) := by
  have cases {X : A.Blk} (hX : X ∈ Held tr H) : X = P.genesisBlock A.genesisPayload ∨
      tr.Occurs X ∧ X.RootOk dg ∧ X.proposer = proposer X.slot ∧ X.root ≠ P.genesisRoot := by
    obtain ⟨y, hy, i, hX⟩ := hX
    exact ((h y hy).tree_cases hX).imp_right fun ⟨k, _, hk⟩ =>
      ⟨⟨y, k, true, hk⟩, (h y hy).accept_facts hk⟩
  have inj : Set.InjOn Block.root (Held tr H) := by
    intro X hX Y hY hr
    rcases cases hX with rfl | ⟨hx, hro, hpr, hng⟩ <;>
      rcases cases hY with rfl | ⟨hy, hro', hpr', hng'⟩
    · rfl
    · exact absurd hr.symm hng'
    · exact absurd hr hng
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hnc X (Or.inr hx) Y (Or.inr hy) (by rw [← hro, ← hro', hr])
    obtain ⟨r, pa, sl, pp, inp, fp, ap⟩ := X
    obtain ⟨r', pa', sl', pp', inp', fp', ap'⟩ := Y
    simp only at hr h₁ h₂ h₃ h₄ h₅ hpr hpr'
    subst hr h₁ h₂ h₃ h₄ h₅
    rw [hpr, hpr']
  refine ⟨inj, fun Y hY X hX hp => ?_⟩
  obtain ⟨y, hy, i, hXt⟩ := hX
  obtain ⟨-, coh, -, hanc⟩ := Store.accepted_tree _ _ _ _ ((h y hy).reachable i)
  rcases Relation.ReflTransGen.cases_tail (hanc X hXt) with rfl | ⟨Z, -, hZ, -, hZX⟩
  · cases hp
  · obtain rfl : Z = Y := inj ⟨y, hy, i, hZ⟩ hY (Option.some.inj (hZX.symm.trans hp))
    exact coh.2 Z hZ X hXt hZX

end NodeLaws
end Consensus.Goldilocks.Compose

namespace Consensus.Goldilocks.Simulation

open AsChainShape Blocks Shape Node
open Consensus.Model (pubOf)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V} (S : Setup)
  (rho : Model.Run (compiled (goldilocks S)) E) (hn : 1 ≤ Fintype.card V)

/-- Every node that is honest at the start obeys its laws, whatever is forged. -/
theorem simTraceAt_nodeLaws (hv : rho.StructuralValid) {y : Fin (Fintype.card V)}
    (hy : y ∈ honestKeys S rho) :
    Compose.NodeLaws (runProposer S rho hn) (digestOf S rho) (simTraceAt S rho hn) y where
  init := ⟨_, by rw [simTraceAt_eq]; exact simTrace_init_eq S rho hn y⟩
  cutLaw := simTraceAt_cutLaw S rho hn hv y
  grouped := simTraceAt_grouped S rho hn hv y
  wire := simTraceAt_wire S rho hn hv y
  credential := by
    rw [simTraceAt_eq]
    exact simTrace_proposerCredential S rho hn hv y hy

omit [DecidableEq V] in
/-- A node honest at a cut was honest at the start. -/
theorem honest_start (hv : rho.StructuralValid) {v : V} {i : Nat}
    (hh : v ∉ rho.faultyAt (rho.cutTime i)) : rho.ownKey v ∈ honestKeys S rho := by
  rw [mem_honestKeys_iff, show rho.key (rho.ownKey v) = v from rho.key.apply_symm_apply v]
  refine fun h => hh (rho.faultyAt_mono ?_ h)
  cases i with
  | zero => exact le_rfl
  | succ k =>
    cases he : rho.events[k]? with
    | none => simp only [Model.Run.cutTime, he]; exact le_rfl
    | some e =>
      simp only [Model.Run.cutTime, he]
      exact (hv.in_horizon e (List.mem_of_getElem? he)).1

/-- **Final is a prefix of confirmed**, in every honest read. -/
theorem rules_nested (hv : rho.StructuralValid) :
    (chainTrace rho).Nested .finalized .confirmed := by
  intro v i hi hh
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hr := (simTraceAt_nodeLaws S rho hn hv (honest_start S rho hv hh)).reachable
    (cutMap S rho hn i)
  have hΦ := Store.frame_realization _ _ _ _ hr
  have hC := (Regimes.ac_tips
    (A := ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).ac)
    hΦ (stateAt S rho hn v i).now).1
  have ha := hΦ.rooted.2 _ hC
  rw [read_eq_out S rho hn, read_eq_out S rho hn]
  simp only [outOf, simTraceAt_state_all S rho hn hv v i hi]
  exact chainTo_prefix hr (ha.mono (fun _ h => h.1))

/-- **Final never rolls back**, while the node is honest. -/
theorem rules_finalMonotone (hv : rho.StructuralValid) :
    (chainTrace rho).Monotone .finalized 0 := by
  intro v i j hi hij hj _ hh
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hl := simTraceAt_nodeLaws S rho hn hv (honest_start S rho hv hh)
  have hri := hl.reachable (cutMap S rho hn i)
  obtain ⟨hT, hF⟩ := hl.mono (cutMap_mono S rho hn hij)
  rw [read_eq_out S rho hn, read_eq_out S rho hn]
  simp only [outOf]
  rw [simTraceAt_state_all S rho hn hv v i hi.1, simTraceAt_state_all S rho hn hv v j hj.1,
    chainTo_mono hri hT (Store.cache_invariants _ _ _ _ hri).1]
  exact chainTo_prefix (hl.reachable _) hF

/-- An attestation in a block that a node holds is in the node's view. -/
theorem rules_att_in_view (hv : rho.StructuralValid) {v : V} {i : Nat}
    (hy : rho.ownKey v ∈ honestKeys S rho) {B : Blk (S.params (pubOf E) hn)}
    (hB : B ∈ ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn i)).fg.tree)
    {a : FG.Att (Fintype.card V)} (ha : a ∈ B.fgPayload) : attObj a ∈ rho.ViewIdx v i := by
  rcases (simTraceAt_nodeLaws S rho hn hv hy).tree_cases hB with rfl | ⟨k, hk, hacc⟩
  · simp [Params.genesisBlock] at ha
  · rw [simTraceAt_eq] at hacc
    have hb := accepted_in_view_of_releases S rho hn hv
      (fun he hp r hr => (tick_block_vote_releases_at S rho hn hv he hp r hr).1) hacc hk
    obtain ⟨j, o, hj, ho, hc⟩ := rho.mem_viewIdx_iff.mp hb
    refine rho.mem_viewIdx_iff.mpr ⟨j, o, hj, ho, hc.trans (.step ?_ (.refl _))⟩
    change attObj a ∈ payloadObjs B.fgPayload B.acPayload
    exact List.mem_map.mpr ⟨a, ha, rfl⟩

/-- **Conflicting final reads convict `2q − n` validators**, from the two readers' own views, or
nodes saw a hash collision. -/
theorem rules_finalAccountable [S.Stock] (hv : rho.StructuralValid) (hc : ¬ rho.HashCollision)
    {u v : V} {i j : Nat} (hi : i ≤ rho.events.length) (hj : j ≤ rho.events.length)
    (hu : u ∉ rho.faultyAt (rho.cutTime i)) (hv' : v ∉ rho.faultyAt (rho.cutTime j)) :
    Consensus.Compatible ((chainTrace rho).read .finalized u i)
        ((chainTrace rho).read .finalized v j) ∨
      2 * (S.params (pubOf E) hn).toParams.q - Fintype.card V ≤
        (convicted rho.Slashable (rho.ViewIdx u i ∪ rho.ViewIdx v j)).card := by
  classical
  have hyu := honest_start S rho hv hu
  have hyv := honest_start S rho hv hv'
  have hU := Compose.NodeLaws.coherent (H := honestKeys S rho)
    (fun y hy => simTraceAt_nodeLaws S rho hn hv hy) (noCollRun_simTraceAt S rho hn hv hc)
  have hri := (simTraceAt_nodeLaws S rho hn hv hyu).reachable (cutMap S rho hn i)
  have hrj := (simTraceAt_nodeLaws S rho hn hv hyv).reachable (cutMap S rho hn j)
  have hsi := fun B (hB : B ∈ ((simTraceAt S rho hn).state (rho.ownKey u)
    (cutMap S rho hn i)).fg.tree) => (⟨_, hyu, _, hB⟩ : B ∈ Compose.NodeLaws.Held _ _)
  have hsj := fun B (hB : B ∈ ((simTraceAt S rho hn).state (rho.ownKey v)
    (cutMap S rho hn j)).fg.tree) => (⟨_, hyv, _, hB⟩ : B ∈ Compose.NodeLaws.Held _ _)
  obtain ⟨c₁, σ₁, h₁, hF₁, hU₁, hc₁, X₁, hX₁, hb₁⟩ :=
    Store.finalized_chain_of_reachable hri hU hsi
  obtain ⟨c₂, σ₂, h₂, hF₂, hU₂, hc₂, X₂, hX₂, hb₂⟩ :=
    Store.finalized_chain_of_reachable hrj hU hsj
  by_cases hcomp : Compatible (Compose.NodeLaws.Held (simTraceAt S rho hn) (honestKeys S rho))
      ((simTraceAt S rho hn).state (rho.ownKey u) (cutMap S rho hn i)).fg.F
      ((simTraceAt S rho hn).state (rho.ownKey v) (cutMap S rho hn j)).fg.F
  · left
    rw [read_eq_out S rho hn, read_eq_out S rho hn]
    simp only [outOf]
    rw [simTraceAt_state_all S rho hn hv u i hi, simTraceAt_state_all S rho hn hv v j hj]
    exact chainTo_compatible hri hrj hU hsi hsj (Store.cache_invariants _ _ _ _ hri).1
      (Store.cache_invariants _ _ _ _ hrj).1 hcomp
  · right
    obtain ⟨W, hW, hWv⟩ := FG.accountable_safety (S.params (pubOf E) hn).toParams.fg c₁ c₂ σ₁ σ₂
      h₁ h₂ (fun h => hcomp (hc₂ _ hU₁ (hF₁ ▸ h))) (fun h => hcomp (hc₁ _ hU₂ (hF₂ ▸ h)).symm)
    have hmem : ∀ a ∈ (S.params (pubOf E) hn).toParams.fg.chainAtts c₁ ++
        (S.params (pubOf E) hn).toParams.fg.chainAtts c₂,
        attObj a ∈ rho.ViewIdx u i ∪ rho.ViewIdx v j := by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨Y, hY, -, haY⟩ := hb₁ a ha
        exact Or.inl (rules_att_in_view S rho hn hv hyu hY haY)
      · obtain ⟨Y, hY, -, haY⟩ := hb₂ a ha
        exact Or.inr (rules_att_in_view S rho hn hv hyv hY haY)
    refine hW.trans (convicted_count S rho W fun k hk => ?_)
    obtain ⟨a, ha, b, hb, hak, hab⟩ := hWv k hk
    exact ⟨a, b, hmem a ha, hmem b hb, hak, hab⟩

end Consensus.Goldilocks.Simulation

end
