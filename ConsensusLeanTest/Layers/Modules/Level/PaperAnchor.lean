module
public import ConsensusLeanTest.Layers.Modules.Level.Paper
public import ConsensusLeanTest.Refinement.Paper

public section

/-! # The claims of the paper level give those of `Refinement/Paper`

Every run there is a run here, with the same votes, results, locks and proposals. -/

namespace Consensus.Layers.Modules.Paper

open Goldilocks.Test (Paper.Run)
open Goldilocks.Test.Paper.Run (Locked)

variable {V B : Type} [PartialOrder B] [OrderBot B] (r : Paper.Run V B) (k : Nat)

/-- The same proposal. -/
def proposal (P : Goldilocks.Test.Paper.Proposal V B) : Proposal V B := ⟨P.block, P.parent, P.votes⟩

open Classical in
/-- The same run. The head is not a field there: it is the one that the rule for votes speaks of. -/
noncomputable def chain : Run V B where
  voters := r.voters
  others := r.others
  awake := r.awake
  vote := r.vote
  seen := r.seen
  listed s v := {x | ∃ P, r.received s v = some P ∧ x ∈ P.votes}
  head s v := if h : ∃ H, r.Head k v s (r.view v (s - 1)) H ∧
      ((∃ P, r.received s v = some P ∧ P.parent = H ∧ r.vote s v = P.block) ∨
        (∀ P, r.received s v = some P → P.parent ≠ H) ∧ r.vote s v = H) then h.choose else ⊥
  result := r.result
  locks v j := {L | (k ≤ j + 1 ∧ ∀ i, j < i + k → i ≤ j → ∃ R, r.result v i = some R ∧
    L.block ≤ R) ∧ L.last = j + k}

theorem locked {v : V} {s : Nat} {X : B} : (chain r k).Locked v s X ↔ r.Locked k v s X :=
  ⟨fun ⟨j, h1, _, ⟨h2, h3⟩, h4, h5⟩ => ⟨j, h1, h3 ▸ h5, h2.1, h4 ▸ h2.2⟩,
    fun ⟨j, h1, h2, h3, h4⟩ => ⟨j, h1, ⟨X, j + k⟩, ⟨⟨h3, h4⟩, rfl⟩, rfl, h2⟩⟩

theorem head_iff {v : V} {s : Nat} {votes : Votes V B} {H : B} :
    (chain r k).Head (design k) v s votes H ↔ r.Head k v (s + 1) votes H :=
  ⟨fun h => ⟨fun X hX => h.1 X ((locked r k).2 hX), fun C hC hX => h.2 C hC fun X h =>
      hX X ((locked r k).1 h), h.3.imp_right fun h => h.imp_left (locked r k).1⟩,
    fun h => ⟨fun X hX => h.1 X ((locked r k).1 hX), fun C hC hX => h.2 C hC fun X h =>
      hX X ((locked r k).2 h), h.3.imp_right fun h => h.imp_left (locked r k).2⟩⟩

theorem confirms {v : V} {s : Nat} {C : B} : (chain r k).Confirms v s C ↔ r.Confirms k v s C :=
  and_congr_right fun _ => forall_congr' fun _ => imp_congr_left (locked r k)

variable {r k}

theorem head_spec (h : r.Follows k) {s : Nat} {v : V} (hv : v ∈ r.voters (s + 1)) :
    r.Head k v (s + 1) (r.view v s) ((chain r k).head (s + 1) v) ∧
      ((∃ P, r.received (s + 1) v = some P ∧ P.parent = (chain r k).head (s + 1) v ∧
        r.vote (s + 1) v = P.block) ∨
      (∀ P, r.received (s + 1) v = some P → P.parent ≠ (chain r k).head (s + 1) v) ∧
        r.vote (s + 1) v = (chain r k).head (s + 1) v) := by
  have e := h.votes s v hv
  have : (chain r k).head (s + 1) v = e.choose := dite_eq_left e
  rw [this]
  exact e.choose_spec

/-- The run, with its proposals and rules. -/
noncomputable def run (h : r.Follows k) : Led (design k : Design V B) where
  chain := chain r k
  proposals := ⟨fun s v => (r.received s v).map proposal, fun s => (r.leader s).map fun x =>
    (x.1, proposal x.2)⟩
  follows :=
    { tree := h.tree, start := h.start, genuine := h.genuine, keeps := h.keeps, joined := h.joined
      results := h.results, asleep := h.asleep, writes := fun _ _ => rfl
      heads := fun s v hv => (head_iff r k).2 (head_spec h hv).1
      votes := fun s v hv => by
        rcases (head_spec h hv).2 with ⟨P, hP, h1, h2⟩ | ⟨-, h2⟩
        · exact h1 ▸ (h.onParent _ _ P hP).le.trans h2.ge
        · exact h2.ge }
  proposed :=
    { onParent := by
        intro s v P hP
        obtain ⟨P, h1, rfl⟩ := Option.map_eq_some_iff.1 hP
        exact h.onParent s v P h1
      lists := fun s v => by
        ext x
        change (∃ P, _) ↔ ∃ P, _
        simp [proposal]
      votes := fun s v hv => by
        rcases (head_spec h hv).2 with ⟨P, hP, h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨proposal P, by simp [hP], h1, h2⟩
        · refine Or.inr ⟨fun P hP => ?_, h2⟩
          obtain ⟨P, h3, rfl⟩ := Option.map_eq_some_iff.1 hP
          exact h1 P h3
      proposes := fun s p P hP => by
        obtain ⟨⟨p, P⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hP
        cases h2
        obtain ⟨h3, h4, h5⟩ := h.proposes s p P h1
        exact ⟨h3, h4, (head_iff r k).2 h5⟩ }

theorem good {s : Nat} (h : r.Good s) : (chain r k).Good (design k) s :=
  ⟨h.arrive, h.relay, h.majority⟩

theorem outage {m e : Nat} (h : r.Outage k m e) : (chain r k).Outage (design k) k k m e :=
  ⟨fun i hi => good (h.before i hi), fun i hi => good (h.after i hi), h.short, h.stayed⟩

theorem calm_of (hk : 2 ≤ k) {g s : Nat} (h : r.Settled k g s) : calm k (chain r k) g s := by
  obtain ⟨h1, h2, rfl | h3⟩ := h
  · exact Or.inl ⟨rfl, fun i => good (h1 i (Nat.zero_le i))⟩
  · exact Or.inr ⟨fun i hi => good (h1 i hi), by omega⟩

/-- **The original claims**, for every run of the original. -/
theorem original (c : Claims) [Finite V] (hk : 2 ≤ k) (h : r.Follows k) :
    r.Safe k ∧ r.Live k ∧ r.Survives k := by
  obtain ⟨c, votes⟩ := c V B k hk
  have out : (chainSystem (Led.chain (D := design (V := V) (B := B) k))).out .available =
    some fun r => r.chain.Confirms := rfl
  refine ⟨fun g s v C hs hC => ⟨?_, fun s' hs' w hw => ?_, fun s' v' C' hs' hC' => ?_⟩,
    fun g s p P hs hl v hv => ?_, fun m e v s C O hm hC => ⟨?_, fun s' hs' w hw => ?_,
      fun w hw s' h1 h2 C' hC' => ?_⟩⟩
  · exact votes (run h) v s C ((confirms r k).2 hC) (Or.inl ⟨g, calm_of hk hs⟩)
  · exact (confirms r k).1 (c.keep _ _ out (run h) v s w s' C
      (Or.inl (Or.inl ⟨hs', hw, g, calm_of hk hs⟩)) ((confirms r k).2 hC))
  · exact c.agree _ _ out (run h) v s v' s' C C'
      (Or.inl (Or.inl ⟨g, calm_of hk hs, calm_of hk hs'⟩)) ((confirms r k).2 hC)
      ((confirms r k).2 hC')
  · obtain ⟨X, hX, hle⟩ := c.live _ _ out (run h) P.block v (s + 1) (Or.inl (Or.inr ⟨g, s, p,
      proposal P, rfl, calm_of hk hs, by simp [run, hl], fun w hw => by
        simp [run, (hs.1 s hs.2.1).proposal p P hl w hw], hv, rfl⟩))
    obtain ⟨⟨R, h1, h2⟩, h3⟩ := (confirms r k).1 hX
    exact ⟨⟨R, h1, le_trans hle h2⟩, fun Y hY => (h3 Y hY).elim (fun h4 => Or.inl (hle.trans h4))
      fun h4 => h.tree _ _ _ hle h4⟩
  · exact votes (run h) v s C ((confirms r k).2 hC) (Or.inr ⟨m, e, outage O, hm⟩)
  · exact (confirms r k).1 (c.survive _ rfl (run h) v s w s' C
      (Or.inr ⟨m, e, outage O, hm, hs', hw⟩) ((confirms r k).2 hC))
  · exact c.agree _ _ out (run h) v s w s' C C' (Or.inr ⟨m, e, outage O, hm, h1, h2, hw⟩)
      ((confirms r k).2 hC) ((confirms r k).2 hC')

end Consensus.Layers.Modules.Paper
end
