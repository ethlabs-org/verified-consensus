module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.SeenLog
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.ItemLog
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

public section

/-! # Every pooled FG attestation is well formed and signed in a seen object

A lone attestation enters the pool only in its canonical form. A block supplies the same
object in its carried list. Both paths give membership in the parts of a seen object, as
required by the release check. -/

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- The canonical object of `a` occurs among the parts of a seen object. -/
def AttOk (S : List (Object p.n)) (a : Goldilocks.FG.Att p.n) : Prop :=
  a.WellFormed ∧ ∃ z ∈ S, attObj a ∈ z.parts

theorem attOk_iff (S : List (Object p.n)) (a : Goldilocks.FG.Att p.n) : AttOk S a ↔
    a.WellFormed ∧ ∃ z ∈ S, attObj a ∈ z.parts := Iff.rfl

theorem AttOk.mono {S S' : List (Object p.n)} {a : Goldilocks.FG.Att p.n} (h : AttOk S a)
    (hs : S ⊆ S') : AttOk S' a := by
  obtain ⟨hw, z, hz, rest⟩ := h
  exact ⟨hw, z, hs hz, rest⟩

/-- Every pooled attestation is well formed and backed by a seen object. -/
def AttsSeen (L : Local ep p) : Prop := ∀ a ∈ L.node.fg.atts, AttOk L.seen a

theorem attsSeen_iff (L : Local ep p) : AttsSeen L ↔ ∀ a ∈ L.node.fg.atts, AttOk L.seen a :=
  Iff.rfl

theorem AttsSeen.of_sub {L U : Local ep p} (h : AttsSeen L) (hs : L.seen ⊆ U.seen)
    (ha : ∀ a ∈ U.node.fg.atts, a ∈ L.node.fg.atts ∨ AttOk U.seen a) : AttsSeen U := by
  intro a hU
  rcases ha a hU with hL | hok
  · exact (h a hL).mono hs
  · exact hok

theorem AttsSeen.of_eq {L U : Local ep p} (h : AttsSeen L) (hs : L.seen ⊆ U.seen)
    (ha : U.node.fg.atts = L.node.fg.atts) : AttsSeen U :=
  h.of_sub hs fun _ hU => Or.inl (ha ▸ hU)

/-- Publishing a block call keeps `AttsSeen` when the block's payload attestations are
supported by `L`'s seen objects. -/
theorem AttsSeen.publish_onBlock {L : Local ep p} (h : AttsSeen L)
    (o : Option (Object p.n)) (B : Beacon p.n) (hB : ∀ a ∈ B.fgPayload, AttOk L.seen a) :
    AttsSeen (publish L o (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · exact h.of_eq (fun _ hx => hx) rfl
  split
  · exact h.of_eq (fun _ hx => hx) rfl
  · rename_i fg' hfg
    obtain ⟨-, -, -, -, -, -, -, -, hatts⟩ := Goldilocks.Store.onBlock_fields hfg
    refine h.of_sub (fun _ hx => hx) fun a ha => ?_
    rcases hatts a ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr (hB a ha)

/-- **Every step of the node keeps `AttsSeen`**: a pooled attestation comes from the seen object
itself, or from an accepted item's checked payload. -/
private theorem attsSeen_inv : DutyInv (ep := ep) (p := p) AnyObj AttsSeen where
  pending _ _ _ := trivial
  own s h := by cases s <;> exact h
  step {L _ _} s h := by
    cases s with
    | take o => exact h.of_eq (fun _ hx => List.mem_cons_of_mem _ hx) rfl
    | attestation o a ho hm ha hw hb =>
      refine h.of_sub (fun _ hx => hx) fun b hb' => ?_
      rcases (Goldilocks.Store.onAttestation_fields L.node.fg a).2.2 b hb' with hb' | hba
      · exact Or.inl hb'
      · rw [hba]
        refine Or.inr ⟨hw, o, ho, ?_⟩
        have he : o = attObj a := by
          cases o
          simp only [Model.Obj.auth, Model.Obj.msg, Model.Obj.carried] at ha hm hb
          rw [ha, hm, hb]; rfl
        rw [he]
        exact CallLog.mem_parts_self _
    | block o ds B d ho _ hc =>
      obtain ⟨i, k, s, dg, -, -, -, rfl, -, -, -, ⟨_, env, _, _, _, hcar, _⟩, hatts, _⟩ := hc
      refine AttsSeen.publish_onBlock (L := declared L d) h (some o) _ fun a ha => ?_
      refine ⟨hatts a ha, o, ho, ?_⟩
      apply Model.Obj.Contains.step _ (Model.Obj.Contains.refl _)
      rw [hcar]
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩)))
    | _ => exact h

theorem AttsSeen.act {L : Local ep p} (h : AttsSeen L) (d : Duty) : AttsSeen (Family.act L d).1 :=
  attsSeen_inv.act_state (fun _ h => h) h d fun _ _ => ⟨h, fun _ _ _ _ => trivial⟩

theorem AttsSeen.recordOwn {L : Local ep p} (h : AttsSeen L) (o : Object p.n)
    (ds : List (Item p.n × Nat)) : AttsSeen (Family.recordOwn L o ds) :=
  attsSeen_inv.recordOwn h trivial

section Run

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **At every cut every pooled attestation is well formed and signed in a part of a seen signed
object.** -/
theorem attsSeen_atCut (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    AttsSeen (Reads.atCut r y k) :=
  RunInv.stateBefore (rho := r.2) (v := y) (I := AttsSeen)
    { attsSeen_inv with
      digests := fun _ _ _ => trivial
      inbox := fun _ _ _ _ _ => trivial
      drain := fun h => h
      receive_start := fun _ h => h
      clock := fun _ _ h => h
      deliver := fun _ h => h
      restart := fun _ h => h } (List.forall_mem_nil _) k

end Run

end Consensus.EpbsGoldilocks.Family

end
