module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.QuorumFree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeEffect
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Handlers

/-! # Stored blocks carry their proposal's declaration

`Family.ingest` (Spec/Family.lean) records, for an accepted proposal item, the declaration
`⟨held, heads.support ∩ held⟩` of its header's HEAD view, `held` the held entries of the
previous slot, at the beacon's root, just before the block call. A later record at the same
root needs that root to be absent from the store, so once the block is stored its declaration
stays (`DeclCorrespondence`): no AC call, restart or erasure rewrites declarations. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks.AC (ACParams)

section AC

variable {sp : ACParams}

theorem receive_declarations (A : State sp.n) (t : Time) (m : Message sp.n) :
    (AC.receive sp A t m).declarations = A.declarations := by
  cases m <;> simp only [AC.receive] <;> (try split) <;> rfl

theorem optimistic_declarations (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    (AC.optimistic sp A Φ t).declarations = A.declarations := by
  classical
  unfold AC.optimistic AC.record
  dsimp only
  split <;> split_ifs <;> rfl

private theorem tryHead_decl (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tryHead sp A Φ t k).1.declarations = A.declarations := by
  unfold AC.tryHead
  dsimp only
  generalize hw : AC.walk sp A Φ t false = w
  obtain ⟨U, H, d⟩ := w
  have hU : U.declarations = A.declarations := by
    rw [← show (AC.walk sp A Φ t false).1.declarations = A.declarations from rfl, hw]
  split
  · rfl
  split
  · rfl
  split
  · exact hU
  rw [optimistic_declarations, receive_declarations]
  exact hU

private theorem tick_decl (A : State sp.n) (Φ : Frame sp.n) (t : Time) (k : Fin sp.n) :
    (AC.tick sp A Φ t k).1.declarations = A.declarations := by
  classical
  have hreg : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)).declarations =
      A.declarations := by
    split
    · rfl
    · unfold AC.regular
      dsimp only
      split
      · rfl
      · simp only [AC.record]
        split_ifs <;> rfl
  unfold AC.tick
  dsimp only
  split
  · rfl
  split
  · exact tryHead_decl A Φ t k
  split
  · generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hreg
    split
    · exact (receive_declarations _ _ _).trans hreg
    · exact hreg
  · rfl

/-- **No AC call rewrites the declarations.** -/
theorem step_declarations (A : State sp.n) (Ψ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (c : (epbsAC sp).Call) :
    ((epbsAC sp).step self A Ψ t c).1.declarations = A.declarations := by
  classical
  cases c with
  | tick => exact tick_decl _ _ _ _
  | proposal =>
    change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.declarations = A.declarations
    unfold AC.proposal
    dsimp only
    split <;> rfl
  | toFG => rfl
  | restart => rfl
  | message m =>
    exact (tryHead_decl _ _ _ _).trans
      ((optimistic_declarations _ _ _).trans (receive_declarations _ _ _))
  | block B =>
    refine (tryHead_decl _ _ _ _).trans ((optimistic_declarations _ _ _).trans ?_)
    split <;> rfl

end AC

section Family

open Family
variable {ep : EpbsParams} {p : Model.Public}

/-- Every stored block's root carries the block's declaration. -/
def DeclCorrespondence (L : Local ep p) : Prop :=
  ∀ X ∈ L.node.fg.tree, L.node.ac.declarations X.root = declOf X

theorem DeclCorrespondence.keep {L U : Local ep p} (h : DeclCorrespondence L)
    (hf : U.node.fg.blocks = L.node.fg.blocks)
    (hd : U.node.ac.declarations = L.node.ac.declarations) : DeclCorrespondence U := by
  intro X hX
  rw [hd]
  exact h X (by change L.node.fg.blocks X.root = some X; rw [← hf]; exact hX)

/-- The erased frame of a node with a declaration correspondence: each block's root carries it. -/
theorem DeclCorrespondence.frame {L : Local ep p} (h : DeclCorrespondence L)
    {B : Beacon p.n} (hB : B ∈ (eraseFrame (Goldilocks.Node.frame L.node)).tree) :
    L.node.ac.declarations B.root = declOf B := by
  obtain ⟨D, hD, rfl⟩ := hB
  exact (h D hD.1).trans (declOf_erase D).symm

theorem DeclCorrespondence.onBlock {L : Local ep p} (h : DeclCorrespondence L)
    (B : Beacon p.n) (hB : L.node.ac.declarations B.root = declOf B) : DeclCorrespondence
    {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1} := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · exact h
  split
  · exact h
  rename_i fg hfg
  obtain ⟨-, hu⟩ := store_onBlock_blocks hfg
  intro X hX
  change (Goldilocks.Node.acCall L.key {L.node with fg := fg} L.time (.block B)).1.ac.declarations
    X.root = declOf X
  change fg.blocks X.root = some X at hX
  rw [show (Goldilocks.Node.acCall L.key {L.node with fg := fg} L.time (.block B)).1.ac.declarations
    = L.node.ac.declarations from step_declarations (sp := params L) _ _ _ _ _]
  by_cases hr : X.root = B.root
  · rw [hu, hr, Function.update_self] at hX
    obtain rfl := Option.some.inj hX
    exact hB
  · rw [hu, Function.update_of_ne hr] at hX
    exact h X hX

/-- Recording a declaration at a root absent from the store keeps the correspondence. -/
theorem DeclCorrespondence.update {L U : Local ep p} (h : DeclCorrespondence L) {ρ : Nat}
    (hn : L.node.fg.blocks ρ = none) (d : Declaration p.n Node)
    (hf : U.node.fg = L.node.fg)
    (hd : U.node.ac.declarations = Function.update L.node.ac.declarations ρ d) :
    DeclCorrespondence U := by
  intro X hX
  change U.node.fg.blocks X.root = some X at hX
  rw [hf] at hX
  have hne : X.root ≠ ρ := by
    intro e
    rw [e, hn] at hX
    cases hX
  exact (congrFun hd X.root).trans ((Function.update_of_ne hne d _).trans (h X hX))

private theorem acCall_declarations {hn : 0 < p.n} (k : Fin p.n) (st : NodeSt ep p hn) (t c) :
    (Goldilocks.Node.acCall k st t c).1.ac.declarations = st.ac.declarations :=
  step_declarations (sp := clock ep p hn) _ _ _ _ _

/-- Every step of the node keeps the correspondence: a block's declaration is installed first. -/
private theorem declCorrespondence_node {hn : 0 < p.n} (k : Fin p.n) :
    NodeInv (ep := ep) (hn := hn) k fun st =>
      ∀ X, st.fg.blocks X.root = some X → st.ac.declarations X.root = declOf X := by
  intro st st' hs h
  cases hs with
  | call t c => exact fun X hX => (congrFun (acCall_declarations k st t c) _).trans (h X hX)
  | attestation a =>
    exact fun X hX => h X (by rwa [← (Goldilocks.Store.onAttestation_fields st.fg a).1])
  | block t B hB =>
    have old {X : Beacon p.n} (hX : st.fg.blocks X.root = some X) :
        Function.update st.ac.declarations B.root (declOf B) X.root = declOf X := by
      refine (Function.update_of_ne (fun e => ?_) _ _).trans (h X hX)
      rw [e, hB.fresh] at hX
      cases hX
    unfold Goldilocks.Node.onBlock
    split
    · exact fun X => old
    split
    · exact fun X => old
    rename_i fg hfg
    intro X hX
    refine (congrFun (acCall_declarations k _ t (.block B)) _).trans ?_
    change fg.blocks X.root = some X at hX
    rw [(store_onBlock_blocks hfg).2] at hX
    by_cases hr : X.root = B.root
    · rw [hr, Function.update_self] at hX
      cases hX
      exact Function.update_self ..
    · rw [Function.update_of_ne hr] at hX
      exact old hX
  | _ => exact h

/-- The handlers and the duties keep the correspondence. -/
theorem declCorrespondence_inv (hn : 0 < p.n) :
    DutyInv (ep := ep) (p := p) AnyObj DeclCorrespondence :=
  NodeInv.duty (hn := hn) declCorrespondence_node

theorem DeclCorrespondence.init (k : Fin p.n) (own : Role → Bool) :
    DeclCorrespondence (Family.init ep p k own) := by
  let a := epbsAC (clock ep p (Nat.zero_lt_of_lt k.isLt))
  let G := (clock ep p (Nat.zero_lt_of_lt k.isLt)).toParams.genesisBlock a.genesisPayload
  intro B hB
  change (if B.root = ep.genesisRoot then some G else none) = some B at hB
  split at hB
  · obtain rfl := Option.some.inj hB
    change (⟨∅, ∅⟩ : Declaration p.n Node) = declOf G
    exact (declOf_eq (n := p.n) G).symm
  · cases hB

end Family

section Run

open Model
variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} (r : (epbsSystem ep V).Run)

/-- **Every stored block of every node at every cut carries its declaration.** -/
theorem declCorrespondence_atCut (v : V) (i : Nat) :
    DeclCorrespondence (Reads.atCut r v i) :=
  (declCorrespondence_node _).stateBefore (rho := r.2)
    (hn := Nat.zero_lt_of_lt (r.2.ownKey v).isLt) (fun own => DeclCorrespondence.init _ own) i

end Run

end Consensus.EpbsGoldilocks

end
