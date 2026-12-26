module
public import ConsensusLeanTest.Layers.Check.NodesShown
public import ConsensusLeanTest.Layers.Optimistic.NodesRecovery

public section

/-! # Only votes that reach somebody matter

Not part of the design and not measured.

The claims ask that the others are few in every slot. In a run that ends, today's conditions say
nothing of slots after its end. But no vote of such a slot reaches anybody. So here the others are
cut down to those whose vote reaches a node by the count (`trim`). All else stays as it is, also
every state. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic.Link

open Chain Finality Framed Node TodayCalls

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {x : Text V B}

/-- The others of slot `s` whose vote reaches somebody by the count. -/
@[expose] def reached (r : TodayCalls.Run (nodes k c committee x)) (s : Nat) : Set V := {u | u ∈ r.others s ∧ ∃ v t X, 4 * s < t ∧ t ≤ 4 * s + 6 ∧ .vote s u X ∈ r.calls v t}

/-- The run with only these others. -/
@[expose] def trim (r : TodayCalls.Run (nodes k c committee x)) : TodayCalls.Run (nodes k c committee x) := { r with others := reached r }

variable {r : TodayCalls.Run (nodes k c committee x)}

theorem trim_state : (trim r).state = r.state := by
  classical
  funext v t
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : ∀ r' : TodayCalls.Run (nodes k c committee x), r'.state v (t + 1) = if r'.up v (t + 1) then ((r'.step v t).foldl (State.take (t + 1)) (r'.state v t)).act (t + 1) else (r'.step v t).foldl (State.take (t + 1)) (r'.state v t) := fun r' => by
      change (if _ then _ else _) = _
      congr
    rw [e, e, ih]; rfl
theorem trim_within : (trim r).within = r.within := by funext v t i; unfold Run.within; rw [trim_state]; rfl
theorem trim_voting : (trim r).voting = r.voting := by funext v s; unfold Run.voting; rw [trim_within, trim_state]
theorem trim_early : (trim r).early = r.early := by funext s; cases s <;> [rfl; (unfold TodayCalls.Run.early; rw [trim_within])]
theorem trim_at : (trim r).at = r.at := by funext v t; unfold Run.at; rw [trim_voting, trim_state]
theorem trim_paper : (trim r).paper = { r.paper with others := reached r } := by
  unfold TodayCalls.Run.paper; rw [trim_at, trim_early, trim_state, trim_voting]; rfl
theorem trim_knows : (trim r).knows = r.knows := by unfold Run.knows; rw [trim_at]
theorem trim_confirmed : confirmed (trim r) = confirmed r := by funext v t i; unfold confirmed; rw [trim_within]; rfl
theorem trim_writes : writes (trim r) = writes r := by
  funext v s d; unfold writes untilVote; rw [trim_confirmed, trim_within]; rfl
theorem trim_recordIn : recordIn (trim r) = recordIn r := by
  funext v t E i
  induction i with
  | zero => rfl
  | succ i ih => unfold recordIn; rw [ih, trim_confirmed, trim_within]
theorem trim_record : record (trim r) = record r := by
  funext v t
  induction t with
  | zero => rfl
  | succ t ih => unfold record; rw [ih, trim_recordIn, trim_state]; rfl
theorem trim_kept : kept (trim r) = kept r := by funext v t i; unfold kept memo; rw [trim_within, trim_recordIn, trim_record]

theorem trim_reader {v t i j} (h : Reader r v t i j) : Reader (trim r) v t i j := ⟨h.slot, h.up, h.last, h.calm⟩
theorem trim_leads {v t i j H} (h : Leads r v t i j H) : Leads (trim r) v t i j H := by
  have hb : ∀ {C}, Backs (trim r) v t i j C → Backs r v t i j C := by unfold Backs; rw [trim_within, trim_state]; exact id
  refine ⟨by rw [trim_within]; exact h.root, fun C h1 h2 h3 => ?_⟩
  obtain ⟨a, b, c⟩ := h2
  rw [trim_within] at h1 a b c h3
  exact h.passes C h1 ⟨a, b, c⟩ (h3.imp hb id)

theorem trim_follows (h : r.Follows) : (trim r).Follows where
  start := h.start
  votes := by rw [trim_paper, trim_voting]; exact h.votes
  proposes := by rw [trim_state]; exact h.proposes
  signed := by rw [trim_within]; exact h.signed
  sleeps := h.sleeps
  genuine v t s u X h1 h2 h3 := let ⟨h4, h5⟩ := h.genuine v t s u X h1 h2 h3
    ⟨h4.imp id fun h4 => ⟨h4, v, t, X, h1, h2, h3⟩, h5⟩
  unforged := h.unforged

theorem trim_assumed {finals : V → Nat → Set (Nat × B)} (h : Assumed r committee finals) : Assumed (trim r) committee finals where
  members s := (Set.union_subset_union_right _ fun _ h => h.1).trans (h.members s)
  many := h.many
  direct := h.direct
  order := by unfold untilVote; rw [trim_within]; exact h.order
  justified := by rw [trim_within]; exact h.justified
  unforged := h.unforged
  genesis := h.genesis

theorem trim_onTime {s : Nat} (h : (outcome r).onTime s) : (outcome (trim r)).onTime s := by
  obtain ⟨h1, h2, h3⟩ := h
  change (trim r).paper.OnTime (trim r).counting s
  have e : (trim r).counting.size = r.counting.size ∧ (trim r).counting.root = r.counting.root := ⟨rfl, by change (fun v t => ((trim r).at v t).known.root) = _; rw [trim_at]; rfl⟩
  rw [trim_paper]
  refine ⟨h1, by rw [e.2]; exact h2, ?_⟩
  rw [e.1]
  exact lt_of_le_of_lt (Set.ncard_le_ncard (fun _ h => h.1) (Set.toFinite _)) h3
/-- A good slot stays good. -/
theorem trim_good {s : Nat} (h : (outcome r).good s) : (outcome (trim r)).good s := by
  obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, h7⟩ := h
  change (trim r).paper.Good (trim r).counting s ∧ (writes (trim r)).Arrive (trim r).paper s
  have e : (trim r).counting.size = r.counting.size ∧ (trim r).counting.root = r.counting.root := ⟨rfl, by change (fun v t => ((trim r).at v t).known.root) = _; rw [trim_at]; rfl⟩
  rw [trim_paper, trim_writes]
  refine ⟨⟨⟨h1, by rw [e.2]; exact h2, ?_⟩, by rw [e.2]; exact h4, by rw [e.2]; exact h5, by rw [e.2]; exact h6⟩, h7⟩
  rw [e.1]
  exact lt_of_le_of_lt (Set.ncard_le_ncard (fun _ h => h.1) (Set.toFinite _)) h3

theorem trim_renewed {g H a : Nat} (h : NodesRenewed r g H a) (gd : ∀ s, ∀ v ∈ r.upTo s 4, ∀ i, g ≤ i → i < s → (outcome r).good i) : NodesRenewed (trim r) g H a where
  good := fun i a b => trim_good (h.good i a b)
  stayed s _ v hv i a b := by rw [trim_early]; exact h.stayed s (gd s v hv) v hv i a b
  old := by rw [trim_state]; exact h.old
  raised := by rw [trim_within]; exact h.raised

/-- **What is claimed of the trimmed run holds of the run**: the slots that are good there are good here. -/
theorem trim_recovered {a : Nat} (h : NodesRecovered (trim r) a) : NodesRecovered r a := by
  have e : outcome (trim r) = { outcome r with good := (outcome (trim r)).good, onTime := (outcome (trim r)).onTime } := by
    have key : ∀ o o' : Outcome V B, o.awake = o'.awake → o.voters = o'.voters → o.vote = o'.vote → o.confirms = o'.confirms → o.onlyLeader = o'.onlyLeader → o.hasHead = o'.hasHead → o = { o' with good := o.good, onTime := o.onTime } := by
      rintro ⟨⟩ ⟨⟩ h1 h2 h3 h4 h5 h6
      dsimp only at *
      subst h1 h2 h3 h4 h5 h6; rfl
    refine key _ _ rfl rfl rfl ?_ ?_ ?_
    · change (fun v s C => v ∈ (trim r).upTo s 6 ∧ ((trim r).state v (4 * s + 6)).Confirms s C) = _
      rw [trim_state]; rfl
    · change (trim r).paper.OnlyLeader = _
      rw [trim_paper]; rfl
    · change (fun v s => v ∈ (trim r).paper.up s 5 → ∃ H, ((trim r).voting v s).IsVoteHead s H) = _
      rw [trim_paper, trim_voting]; rfl
  have gd : ∀ {i}, (outcome r).good i → (outcome (trim r)).good i := trim_good
  have tm : ∀ {i}, (outcome r).onTime i → (outcome (trim r)).onTime i := trim_onTime
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [trim_writes] at h3 h4
  rw [trim_state] at h5
  generalize hG : (outcome (trim r)).good = G at *
  generalize hT : (outcome (trim r)).onTime = T at *
  rw [e] at h1 h2 h3 h4 h5
  have st : ∀ {a s}, (outcome r).Settled 1 a s → ({ outcome r with good := G, onTime := T } : Outcome V B).Settled 1 a s := fun h => ⟨fun i a b => gd (h.1 i a b), h.2⟩
  refine ⟨fun s v C hs hC => ?_, fun s p Q hs hl hp s' h6 h7 => h2 s p Q (st hs) hl hp s' h6 fun i a b => gd (h7 i a b), fun s v C hs hC => ?_, ?_, fun v s C hs hC n hn => h5 v s C (st hs) hC n fun i a b => gd (hn i a b)⟩
  · obtain ⟨a1, a2, a3⟩ := h1 s v C (st hs) hC
    exact ⟨fun s' h hs' => a1 s' h (st hs'), fun s' h hs' => a2 s' h (st hs'), fun s' v' C' hs' => a3 s' v' C' (st hs')⟩
  · obtain ⟨a1, a2, a3⟩ := h3 s v C (st hs) hC
    exact ⟨fun s' h hs' => a1 s' h (st hs'), fun s' h hs' => a2 s' h (st hs'), fun s' v' C' hs' => a3 s' v' C' (st hs')⟩
  · exact fun s p Q hs hon => h4 s p Q (st hs) (tm hon)

end Consensus.Layers.Optimistic.Link
end
