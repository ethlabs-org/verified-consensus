module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

public section

/-! # What the family steps keep within a tick

The tick flag and the delivery queue change only at the clock, a delivery (`process` of the
protocol), the `.receive` duty (which empties the queue) and a restart; the output queue holds
only AC messages (`OutAc`). Every other family step keeps all three (`Keeps`). -/

namespace Consensus.EpbsGoldilocks.FGProjection.Calls

open Wire Consensus.EpbsGoldilocks.Family

variable {ep : EpbsParams} {p : Model.Public}

/-- The output queue holds only AC messages. -/
def OutAc (L : Local ep p) : Prop := ∀ c ∈ L.outbox, ∃ m, c.1 = .data (.ac m)

theorem outAc_iff {L : Local ep p} : OutAc L ↔ ∀ c ∈ L.outbox, ∃ m, c.1 = .data (.ac m) :=
  Iff.rfl

/-- `L'` has `L`'s tick flag and delivery queue, and keeps `OutAc`. -/
def Keeps (L L' : Local ep p) : Prop :=
  L'.atTick = L.atTick ∧ L'.inbox = L.inbox ∧ (OutAc L → OutAc L')

theorem keeps_iff {L L' : Local ep p} :
    Keeps L L' ↔ L'.atTick = L.atTick ∧ L'.inbox = L.inbox ∧ (OutAc L → OutAc L') := Iff.rfl

theorem Keeps.refl (L : Local ep p) : Keeps L L := ⟨rfl, rfl, id⟩

theorem Keeps.trans {L L' L'' : Local ep p} (h : Keeps L L') (h' : Keeps L' L'') :
    Keeps L L'' := ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun hL => h'.2.2 (h.2.2 hL)⟩

theorem Keeps.of_outbox {L L' : Local ep p} (ha : L'.atTick = L.atTick) (hi : L'.inbox = L.inbox)
    (ho : ∀ c ∈ L'.outbox, c ∈ L.outbox ∨ ∃ m, c.1 = .data (.ac m)) : Keeps L L' :=
  ⟨ha, hi, fun hL c hc => (ho c hc).elim (hL c) id⟩

theorem keeps_publish (L : Local ep p) (origin : Option (Object p.n))
    (r : Goldilocks.NodeState (epbsAC (params L)) × List (Goldilocks.Cut (epbsAC (params L)))) :
    Keeps L (publish L origin r) := by
  refine Keeps.of_outbox rfl rfl fun c hc => ?_
  rcases List.mem_append.mp hc with hc | hc
  · exact Or.inl hc
  · obtain ⟨cut, -, hc⟩ := List.mem_flatMap.mp hc
    cases cut with
    | fg _ => cases hc
    | ac l =>
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hc
      exact Or.inr ⟨_, rfl⟩

/-- Every step of the node keeps the tick flag, the delivery queue and `OutAc`. -/
private theorem keeps_inv (L : Local ep p) : DutyInv AnyObj (Keeps L) :=
  .of_queues (fun _ _ _ _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ h => h) (fun origin r _ h => h.trans (keeps_publish _ origin r))
    (fun _ h => h.trans <| .of_outbox rfl rfl <| List.forall_mem_append.mpr
      ⟨fun _ => Or.inl, List.forall_mem_singleton.mpr (Or.inr ⟨_, rfl⟩)⟩)
    fun _ _ _ => trivial

/-- Every step of the node keeps `OutAc`. -/
private theorem outAc_inv : DutyInv (ep := ep) (p := p) AnyObj OutAc where
  pending _ _ _ := trivial
  step s h := ((keeps_inv _).step s (Keeps.refl _)).2.2 h
  own s h := ((keeps_inv _).own s (Keeps.refl _)).2.2 h

theorem keeps_ingest (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    Keeps L (ingest L o ds) := (keeps_inv L).ingest (Keeps.refl L) trivial

theorem keeps_recordOwn (L : Local ep p) (o : Object p.n) (ds : List (Item p.n × Nat)) :
    Keeps L (recordOwn L o ds) := (keeps_inv L).recordAny (Keeps.refl L)

/-- Every duty but `.receive` keeps the tick flag, the delivery queue and `OutAc`; `.receive`
keeps the tick flag and `OutAc` and empties the queue. Every duty outputs, besides the flushed
output queue, only the candidates of its own kind. -/
theorem keeps_act (L : Local ep p) {d : Duty} (hd : ∀ t, d ≠ .receive t) :
    Keeps L (act L d).1 :=
  (keeps_inv L).act_state (fun _ h => ⟨h.1, h.2.1, fun _ => List.forall_mem_nil _⟩) (Keeps.refl L) d
    fun t ht => (hd t ht).elim

theorem act_receive (L : Local ep p) (t : Time) :
    (act L (.receive t)).1.atTick = L.atTick ∧ (act L (.receive t)).1.inbox = [] ∧
      OutAc (act L (.receive t)).1 := by
  have h := (keeps_inv {L with time := t, inbox := []}).receive (inbox := L.inbox) (Keeps.refl _)
    fun _ _ _ _ => trivial
  exact ⟨h.1, h.2.1, List.forall_mem_nil _⟩

/-- A queued forwarding candidate is neither an FG attestation nor an item. -/
theorem forwardCandidate_kind {fs : List (Forward p.n)} {c : Candidate p.n}
    (hc : c ∈ fs.map forwardCandidate) : (∀ a, c.1 ≠ .data (.fg a)) ∧ ∀ i, c.1 ≠ .item i := by
  obtain ⟨⟨t, m, cs⟩, -, rfl⟩ := List.mem_map.mp hc
  cases m <;> exact ⟨fun a h => (by cases h), fun i h => (by cases h)⟩

/-- The candidates of a duty other than `.attest`: the flushed output queue and the queued
forwarding wrappers, an item of the slot of `.propose s`, a bid, or nothing. None is an FG
attestation; an item is of the proposed slot. -/
theorem act_candidates (L : Local ep p) (hL : OutAc L) {d : Duty} (hd : d ≠ .attest) :
    ∀ c ∈ (act L d).2, (∀ a, c.1 ≠ .data (.fg a)) ∧
      ∀ i, c.1 = .item i → ∃ s, d = .propose s ∧ i.slot = s := by
  classical
  rcases outAc_inv.act hL d fun _ _ => ⟨hL, fun _ _ _ _ => trivial⟩ with
    ⟨U, hU, he⟩ | ⟨⟨s, rfl⟩ | ⟨s, rfl⟩ | rfl, -⟩
  · rw [he]
    refine List.forall_mem_append.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨m, hm⟩ := hU c hc
      rw [hm]
      exact ⟨nofun, nofun⟩
    · obtain ⟨h₁, h₂⟩ := forwardCandidate_kind hc
      exact ⟨h₁, fun i hi => absurd hi (h₂ i)⟩
  · unfold act; dsimp only
    split
    · exact List.forall_mem_nil _
    · exact List.forall_mem_singleton.mpr ⟨nofun, fun i hi => by cases hi; exact ⟨s, rfl, rfl⟩⟩
  · unfold act; dsimp only
    split
    · exact List.forall_mem_singleton.mpr ⟨nofun, nofun⟩
    · exact List.forall_mem_nil _
  · exact absurd rfl hd

/-- Only `.propose s` outputs an item, of slot `s`. -/
theorem act_items (L : Local ep p) (hL : OutAc L) (d : Duty) :
    ∀ c ∈ (act L d).2, ∀ i, c.1 = .item i → ∃ s, d = .propose s ∧ i.slot = s := by
  classical
  by_cases hd : d = .attest
  · subst hd
    unfold act; dsimp only
    split
    · intro c hc; cases hc
    split
    · intro c hc; cases hc
    split
    · intro c hc; cases hc
    · intro c hc i hi
      obtain rfl := List.mem_singleton.mp hc
      cases hi
  · exact fun c hc => (act_candidates L hL hd c hc).2

/-- The output of `.propose s` is an item of slot `s`. -/
theorem act_propose_mem (L : Local ep p) (s : Nat) :
    ∀ c ∈ (act L (.propose s)).2, ∃ i, c.1 = .item i ∧ i.slot = s := by
  unfold act; dsimp only
  split
  · intro c hc; cases hc
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨_, rfl, rfl⟩

/-- The item of `.propose s` carries attestations of the node's store. -/
theorem act_propose_atts (L : Local ep p) (s : Nat) :
    ∀ c ∈ (act L (.propose s)).2, ∀ i, c.1 = .item i → ∀ a ∈ i.atts, a ∈ L.node.fg.atts := by
  unfold act; dsimp only
  split
  · intro c hc; cases hc
  · intro c hc i hi a ha
    obtain rfl := List.mem_singleton.mp hc
    cases hi
    exact (List.mem_filter.mp ha).1

/-- The output of `.propose s` is at most one candidate. -/
theorem act_propose_length (L : Local ep p) (s : Nat) : (act L (.propose s)).2.length ≤ 1 := by
  unfold act; dsimp only
  split <;> simp

end Consensus.EpbsGoldilocks.FGProjection.Calls

end
