module
public import ConsensusLeanTest.Layers.Modules.Generic.Claims

@[expose] public section

/-! # Claims carry over from a simpler level to a more detailed one

A detailed level refines a simple one if each of its runs is, seen from further away, a run of the
simple level, with the same outputs. Then every claim about the simple level holds for it too. So a
proof about the simple level is done once, and the detailed level proves only that it refines. -/

namespace Consensus.Layers.Modules

variable {V T T' P P' X X' : Type} [Preorder P] [LE P']

/-- The detailed system `C` refines the simple system `S`, under their terms. -/
structure Refines (C : System V T P X) (A : Terms C) (S : System V T' P' X') (A' : Terms S) where
  /-- The run seen from further away. -/
  run : C.Run → S.Run
  /-- The time at the simple level. It can depend on the run: the execution model counts events. -/
  time : C.Run → V → T → T'
  /-- What a position of the simple level stands for. It can depend on the run, as hashes do. -/
  content : C.Run → P' → P
  mono : ∀ r x y, x ≤ y → content r x ≤ content r y
  /-- Every service has the same output at both levels. -/
  outputs : ∀ c o, C.out c = some o → ∃ o', S.out c = some o' ∧
    ∀ r v t x, o r v t x ↔ ∃ y, o' (run r) v (time r v t) y ∧ x ≤ content r y
  missing : ∀ c, C.out c = none → S.out c = none
  /-- What the detailed level covers, the simple one covers. -/
  honest : ∀ r v t, A.honest r v t → A'.honest (run r) v (time r v t)
  agree : ∀ c r v t w u, A.agree c r v t w u → A'.agree c (run r) v (time r v t) w (time r w u)
  keep : ∀ c r v t w u, A.keep c r v t w u → A'.keep c (run r) v (time r v t) w (time r w u)
  survive : ∀ r v t w u, A.survive r v t w u → A'.survive (run r) v (time r v t) w (time r w u)
  /-- An item that is due comes with one that is due at the simple level and contains it. -/
  due : ∀ c r i v t, A.due c r i v t → ∃ i', A'.due c (run r) i' v (time r v t) ∧
    ∀ y, S.has y i' → C.has (content r y) i

/-- **The claims carry over.** `tree`: two positions below one position are on one chain. -/
theorem Refines.meets {C : System V T P X} {A : Terms C} {S : System V T' P' X'} {A' : Terms S}
    (h : Refines C A S A') (tree : C.Run → ∀ a b c : P, a ≤ c → b ≤ c → OneChain a b)
    (m : Meets S A') :
    Meets C A where
  nested c c' o o' hc ho ho' r v t x hr hx := by
    obtain ⟨p, hp, e⟩ := h.outputs c o ho
    obtain ⟨p', hp', e'⟩ := h.outputs c' o' ho'
    obtain ⟨y, hy, hxy⟩ := (e r v t x).1 hx
    exact (e' r v t x).2 ⟨y, m.nested c c' p p' hc hp hp' _ _ _ _ (h.honest r v t hr) hy, hxy⟩
  agree c o ho r v t w u x y hr hx hy := by
    obtain ⟨p, hp, e⟩ := h.outputs c o ho
    obtain ⟨x', hx', h1⟩ := (e r v t x).1 hx
    obtain ⟨y', hy', h2⟩ := (e r w u y).1 hy
    rcases m.agree c p hp _ _ _ _ _ _ _ (h.agree c r v t w u hr) hx' hy' with h3 | h3
    · exact tree r _ _ _ (le_trans h1 (h.mono _ _ _ h3)) h2
    · exact tree r _ _ _ h1 (le_trans h2 (h.mono _ _ _ h3))
  keep c o ho r v t w u x hr hx := by
    obtain ⟨p, hp, e⟩ := h.outputs c o ho
    obtain ⟨y, hy, hxy⟩ := (e r v t x).1 hx
    exact (e r w u x).2 ⟨y, m.keep c p hp _ _ _ _ _ _ (h.keep c r v t w u hr) hy, hxy⟩
  survive o ho r v t w u x hr hx := by
    obtain ⟨p, hp, e⟩ := h.outputs _ o ho
    obtain ⟨y, hy, hxy⟩ := (e r v t x).1 hx
    have key := m.survive p hp _ _ _ _ _ _ (h.survive r v t w u hr) hy
    cases ha : C.out .available with
    | none =>
      rw [h.missing _ ha] at key
      exact (e r w u x).2 ⟨y, key, hxy⟩
    | some a =>
      obtain ⟨q, hq, e'⟩ := h.outputs _ a ha
      rw [hq] at key
      exact (e' r w u x).2 ⟨y, key, hxy⟩
  live c o ho r i v t hi := by
    obtain ⟨p, hp, e⟩ := h.outputs c o ho
    obtain ⟨i', hi', hhas⟩ := h.due c r i v t hi
    obtain ⟨y, hy, hyi⟩ := m.live c p hp _ _ _ _ hi'
    exact ⟨h.content r y, (e r v t _).2 ⟨y, hy, le_rfl⟩, hhas y hyi⟩

end Consensus.Layers.Modules
end
