module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Roles
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.CallLog
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.Reads
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

public section

/-! # The role flags of a node's AC state are those of its initialisation

No node handler changes `mayHead` or `mayPtc` (`*_roles`). -/

namespace Consensus.EpbsGoldilocks

open Family Wire

namespace Family

variable {ep : EpbsParams} {p : Model.Public}

/-- The AC role flags of a node. -/
def roles (L : Local ep p) : (Nat → Bool) × (Nat → Bool) :=
  (L.node.ac.mayHead, L.node.ac.mayPtc)

theorem roles_eq (L : Local ep p) : roles L = (L.node.ac.mayHead, L.node.ac.mayPtc) := by rfl

theorem acCall_roles' {sp : Goldilocks.AC.ACParams} (self : Fin sp.n)
    (st : Goldilocks.NodeState (epbsAC sp)) (t : Time) (c) :
    ((Goldilocks.Node.acCall self st t c).1.ac.mayHead,
      (Goldilocks.Node.acCall self st t c).1.ac.mayPtc) = (st.ac.mayHead, st.ac.mayPtc) := by
  obtain ⟨h₁, h₂⟩ := (AC.sameRoles_iff _ _).mp
    (AC.step_roles sp self st.ac (Goldilocks.Node.frame st) t c)
  exact Prod.ext h₁ h₂

theorem acCall_roles (L : Local ep p) (st : Goldilocks.NodeState (epbsAC (params L)))
    (t : Time) (c) : ((Goldilocks.Node.acCall L.key st t c).1.ac.mayHead,
      (Goldilocks.Node.acCall L.key st t c).1.ac.mayPtc) = (st.ac.mayHead, st.ac.mayPtc) := by
  exact acCall_roles' (sp := params L) L.key st t c

theorem transition_onMessage_roles (L : Local ep p) (m : Message p.n) :
    roles (transition L (Goldilocks.Node.onMessage L.key L.node L.time m)) = roles L :=
  acCall_roles L L.node L.time _

theorem transition_onBlock_roles (L : Local ep p) (B) :
    roles (transition L (Goldilocks.Node.onBlock L.key L.node L.time B)) = roles L := by
  unfold transition Goldilocks.Node.onBlock roles
  dsimp only
  split
  · rfl
  · split
    · rfl
    · exact acCall_roles L _ L.time _

theorem roles_publish (L : Local ep p) (o) (r) :
    roles (publish L o r) = roles (transition L r) := by rfl

/-- Every step of the node keeps the role flags. -/
private theorem roles_inv (R : (Nat → Bool) × (Nat → Bool)) :
    DutyInv (ep := ep) (p := p) AnyObj fun L => roles L = R where
  pending _ _ _ := trivial
  step {L _} s h := by
    cases s with
    | message origin m => exact (transition_onMessage_roles L m).trans h
    | block o ds B d => exact (transition_onBlock_roles (declared L d) B).trans h
    | _ => exact h
  own {L _} s h := by
    cases s with
    | tick t => exact (acCall_roles L L.node t .tick).trans h
    | proposal => exact (acCall_roles L L.node L.time .proposal).trans h
    | toFG => exact (acCall_roles L L.node L.time .toFG).trans h
    | _ => exact h

theorem ingest_roles (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    roles (ingest L o ds) = roles L := (roles_inv _).ingest rfl trivial

theorem release_roles (L : Local ep p) : roles (release L) = roles L := (roles_inv _).release rfl

theorem act_roles (L : Local ep p) (d : Duty) : roles (act L d).1 = roles L :=
  (roles_inv _).act_state (fun _ h => h) rfl d fun _ _ => ⟨rfl, fun _ _ _ _ => trivial⟩

end Family

section Run

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]

/-- **The role flags at every cut are those the selection gave at initialisation.** -/
theorem roles_atCut (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    (Reads.atCut r y k).node.ac.mayHead = (fun s => decide (r.2.ownKey y ∈ r.2.sel (.c1 s))) ∧
      (Reads.atCut r y k).node.ac.mayPtc = (fun s => decide (r.2.ownKey y ∈ r.2.sel (.ptc s))) := by
  suffices h : Family.roles (Reads.atCut r y k) =
      ((fun s => decide (r.2.ownKey y ∈ r.2.sel (.c1 s))),
      (fun s => decide (r.2.ownKey y ∈ r.2.sel (.ptc s)))) from
    ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  refine RunInv.stateBefore (rho := r.2) (v := y) (I := fun L => Family.roles L = _)
    { Family.roles_inv _ with
      digests := fun _ _ _ => trivial
      inbox := fun _ _ _ _ _ => trivial
      drain := fun h => h
      receive_start := fun _ h => h
      clock := fun _ _ h => h
      deliver := fun _ h => h
      restart := fun {L} k t h => (Family.acCall_roles' k L.node t .restart).trans h } ?_ k
  exact Prod.ext (funext fun s => r.2.holds_eq y (.c1 s))
    (funext fun s => r.2.holds_eq y (.ptc s))

end Run

end Consensus.EpbsGoldilocks

end
