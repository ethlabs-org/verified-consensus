module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd

/-! # Stored blocks carry their proposal's declaration

`Family.ingest` (Spec/Family.lean) records, for an accepted proposal item, the declaration
`⟨held, heads.support ∩ held⟩` of its header's HEAD view, `held` the held entries of the
previous slot, at the beacon's root, just before the block call. A later record at the same
root needs that root to be absent from the store, so once the block is stored its declaration
stays (`DeclCorrespondence`): no AC call, restart or erasure rewrites declarations. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks.AC (ACParams)

/-- The declaration a proposal's header carries for its beacon: the held entries of the
previous slot, and their resolved part. -/
def declOf {n : Nat} (B : Beacon n) : Declaration n Node :=
  ⟨B.acPayload.heads.held.filter fun v => v.slot + 1 = B.slot,
    B.acPayload.heads.support ∩ B.acPayload.heads.held.filter fun v => v.slot + 1 = B.slot⟩

theorem declOf_eq {n : Nat} (B : Beacon n) : declOf B =
    ⟨B.acPayload.heads.held.filter fun v => v.slot + 1 = B.slot,
      B.acPayload.heads.support ∩ B.acPayload.heads.held.filter fun v => v.slot + 1 = B.slot⟩ := by
  rfl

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

theorem proposal_declarations (A : State sp.n) (Ψ : Frame sp.n) (t : Time) :
    ((epbsAC sp).proposal A Ψ t).1.declarations = A.declarations := by
  classical
  change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.declarations = A.declarations
  unfold AC.proposal
  dsimp only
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
  exact h D hD.1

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

theorem DeclCorrespondence.onMessage {L : Local ep p} {origin : Option (Wire.Object p.n)}
    (h : DeclCorrespondence L) (m : Message p.n) : DeclCorrespondence
    (Family.publish L origin (Goldilocks.Node.onMessage L.key L.node L.time m)) :=
  h.keep rfl (step_declarations (sp := params L) _ _ _ _ _)

theorem DeclCorrespondence.ingest {L : Local ep p} (h : DeclCorrespondence L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    DeclCorrespondence (Family.ingest L o ds) :=
  ingest_ind h (fun _ _ _ _ _ => h) (fun _ _ => h)
    (fun _ m _ _ _ r =>
      DeclCorrespondence.onMessage (L := {L with seen := o :: L.seen, relay := r})
        (origin := some o) h m)
    (fun _ a _ _ _ _ _ => h.keep (Goldilocks.Store.onAttestation_fields L.node.fg a).1 rfl)
    (fun _ _ _ hc _ _ _ => by
      obtain ⟨i, k, s, dg, -, -, -, rfl, hn, hs, -, -, -, rfl⟩ := hc
      refine DeclCorrespondence.onBlock (fun X hX => ?_) _ ?_
      · change L.node.fg.blocks X.root = some X at hX
        have hne : X.root ≠ (i.beacon ep.genesisRoot dg k).root := fun e => by
          rw [← e, hX] at hn; cases hn
        exact (Function.update_of_ne hne _ _).trans (h X hX)
      · refine (Function.update_self ..).trans ?_
        rw [declOf_eq, ← hs]
        rfl)

theorem DeclCorrespondence.release {L : Local ep p} (h : DeclCorrespondence L) :
    DeclCorrespondence (Family.release L) := by
  unfold Family.release
  dsimp only
  split <;> exact h

theorem DeclCorrespondence.retry {L : Local ep p} (h : DeclCorrespondence L) (k : Nat) :
    DeclCorrespondence (Family.retry k L) := by
  classical
  induction k generalizing L with
  | zero => exact h
  | succ k ih =>
    unfold Family.retry
    split
    · exact h
    · rename_i e he
      have h' : DeclCorrespondence {L with pending := L.pending.erase e} := h
      exact ih (h'.ingest e.1 e.2).release

theorem DeclCorrespondence.noteProposals {L : Local ep p} (h : DeclCorrespondence L)
    (os : List (Wire.Object p.n)) (ds : List (Wire.Item p.n × Nat)) :
    DeclCorrespondence (Family.noteProposals L os ds) := h

theorem DeclCorrespondence.process {L : Local ep p} (h : DeclCorrespondence L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    DeclCorrespondence (Family.process L o ds) := by
  unfold Family.process
  exact List.foldlRecOn (motive := DeclCorrespondence) _ _ (h.noteProposals o.parts ds)
    fun _ hu x _ => ((hu.ingest x ds).release).retry _

theorem DeclCorrespondence.recordOwn {L : Local ep p} (h : DeclCorrespondence L)
    (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) :
    DeclCorrespondence (Family.recordOwn L o ds) :=
  Family.recordOwn_ind ((h.noteProposals [o] ds).ingest o ds)
    (fun _ h => h.release) (fun k _ h => h.retry k)

theorem DeclCorrespondence.act {L : Local ep p} (h : DeclCorrespondence L)
    (d : Duty) : DeclCorrespondence (Family.act L d).1 := by
  classical
  cases d with
  | tick t => exact h.keep rfl (step_declarations (sp := params L) _ _ _ _ _)
  | receive t =>
    exact List.foldlRecOn (motive := DeclCorrespondence) L.inbox _
      (show DeclCorrespondence {L with time := t, inbox := []} from h)
      fun _ hu (o, ds) _ => hu.process o ds
  | retry => exact h.retry _
  | release => exact h.release
  | propose s =>
    simp only [Family.act]
    split <;>
      exact h.keep (U := {L with node := (Goldilocks.Node.acProposal L.node L.time).1}) rfl
        (proposal_declarations (sp := params L) _ _ _)
  | offer s => simp only [Family.act]; split <;> exact h
  | attest =>
    simp only [Family.act]
    split
    · exact h
    · split
      · exact h.keep (U := {L with node := (Goldilocks.Node.acToFG L.node L.time).1}) rfl rfl
      · split <;>
          exact h.keep (U := {L with node := (Goldilocks.Node.acToFG L.node L.time).1}) rfl rfl

theorem DeclCorrespondence.init (k : Fin p.n) (own : Role → Bool) :
    DeclCorrespondence (Family.init ep p k own) := by
  let a := epbsAC (clock ep p (Nat.zero_lt_of_lt k.isLt))
  let G := (clock ep p (Nat.zero_lt_of_lt k.isLt)).toParams.genesisBlock a.genesisPayload
  intro B hB
  change (if B.root = ep.genesisRoot then some G else none) = some B at hB
  split at hB
  · obtain rfl := Option.some.inj hB
    change (⟨∅, ∅⟩ : Declaration p.n Node) = declOf G
    unfold declOf
    rfl
  · cases hB

end Family

section Run

open Model
variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} (r : (epbsSystem ep V).Run)

/-- **Every stored block of every node at every cut carries its declaration.** -/
theorem declCorrespondence_atCut (v : V) (i : Nat) :
    DeclCorrespondence (Reads.atCut r v i) := by
  change DeclCorrespondence (r.2.stateBefore i v).st
  induction i with
  | zero => exact DeclCorrespondence.init _ _
  | succ i ih =>
    cases he : r.2.events[i]? with
    | none =>
      have hlen : r.2.events.length ≤ i := List.getElem?_eq_none_iff.mp he
      unfold Run.stateBefore at ih ⊢
      rwa [List.take_of_length_le (hlen.trans (Nat.le_succ i)), ← List.take_of_length_le hlen]
    | some e =>
      rw [r.2.stateBefore_succ he]
      by_cases hw : e.node = v
      · cases e with
        | tick w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.tick_invariant DeclCorrespondence _ v t (fun _ d _ h => h.act d)
            (fun _ o ds _ h => h.recordOwn o ds) ih
        | deliver w o t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact r.2.deliver_invariant DeclCorrespondence _ v o t (fun _ d _ h => h.act d)
            (fun _ x ds _ h => h.recordOwn x ds) ih
        | restart w t =>
          change w = v at hw
          subst w
          rw [Run.step, Function.update_self]
          exact ih.keep rfl rfl
      · cases e <;> simp only [Event.node] at hw <;>
        rw [Run.step, Function.update_of_ne (Ne.symm hw)] <;> exact ih

end Run

end Consensus.EpbsGoldilocks

end
