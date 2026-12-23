module
public import ConsensusLean.Milestones.CorrectProtocol
public import ConsensusLean.Lemmas.Problem.DerivedFacts
public import ConsensusLean.Spec.Problem.Network
public import Mathlib.Data.PNat.Notation
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # The network: delivery lemmas (L0 facts)

Lemmas about the network conditions of `ConsensusLean/Spec/Problem/Network.lean`: holding,
reindexing deadlines, eager logs, and transfer of delivery to a prefix. -/

namespace Consensus

namespace CommLog

variable {V M : Type} {p : EnvPoint V} {L : CommLog V M}

/-- A receipt at the deadline itself is holding. -/
theorem held_of_recv {w : V} {m : M} {d : Time} (h : L.recv w m d) : L.Held p w m d :=
  ⟨d, le_rfl, Or.inr h, fun _ h₁ h₂ => absurd (lt_of_lt_of_le h₁ h₂) (lt_irrefl _)⟩

/-- Awake throughout an interval is awake throughout every subinterval. -/
theorem _root_.Consensus.EnvPoint.AwakeOnClosed.mono {w : V} {a b a' b' : Time}
    (h : p.AwakeOnClosed w a b) (ha : a ≤ a') (hb : b' ≤ b) : p.AwakeOnClosed w a' b' :=
  fun u h₁ h₂ => h u (le_trans ha h₁) (le_trans h₂ hb)

/-- Reindexing: arrival by `dl` gives arrival by every deadline function that is `dl` at a later
start (`dl' a = dl (f a)`, `a ≤ f a`), with a smaller cut. -/
theorem Arrives.reindex {C : M → Prop} {dl dl' f : Time → Time} {cut cut' : Time}
    (h : L.Arrives p C dl cut) (hf : ∀ a, a ≤ f a) (hd : ∀ a, dl' a = dl (f a))
    (hc : cut' ≤ cut) : L.Arrives p C dl' cut' := by
  intro v m t hs hv hr w a hta hdc hdh hw haw
  rw [hd] at hdc hdh hw haw ⊢
  exact h v m t hs hv hr w (f a) (le_trans hta (hf a)) (le_trans hdc hc) hdh hw
    (haw.mono (hf a) le_rfl)

/-- `Arrives.reindex` for messages and transactions. -/
theorem Delivers.reindex {dl dl' f : Time → Time} {cut cut' : Time}
    (h : L.Delivers p dl cut) (hf : ∀ a, a ≤ f a) (hd : ∀ a, dl' a = dl (f a))
    (hc : cut' ≤ cut) : L.Delivers p dl' cut' := by
  refine ⟨h.msgs.reindex hf hd hc, ?_⟩
  intro u x τ hτ hu hua hx w a hτa hdc hdh hw haw
  rw [hd] at hdc hdh hw haw ⊢
  exact h.txs u x τ hτ hu hua hx w (f a) (le_trans hτa (hf a)) (le_trans hdc hc) hdh hw
    (haw.mono (hf a) le_rfl)

/-- With no honest send before `0`, `PSync 0` is synchrony up to the horizon
(and so up to every cut). Without `SendsFromZero` this fails: a send at
`t < 0` has `PSync 0` deadline `Δ`, later than `t + Δ`. -/
theorem PSync.syncUntil_zero (hns : L.SendsFromZero p) (h : L.PSync p 0) (b : Time) :
    L.SyncUntil p b := by
  constructor
  · intro v m t hs hv hr w a hta _ hdh hw haw
    have ht0 := sendsFromZero_iff.mp hns v m t hs hv
    have := h.msgs v m t hs hv hr w a hta
    simp only [max_eq_left (le_trans ht0 hta)] at this
    exact this hdh hdh hw haw
  · intro u x τ hτ hu hua hx w a hτa _ hdh hw haw
    have := h.txs u x τ hτ hu hua hx w a hτa
    simp only [max_eq_left (le_trans hτ hτa)] at this
    exact this hdh hdh hw haw

/-- In an eager log every message arrives by a deadline function strictly above `max a g`, at
every cut. -/
theorem EagerFrom.arrives {g : Time} (h : L.EagerFrom p g) (C : M → Prop) {dl : Time → Time}
    (hdl : ∀ a, max a g < dl a) (cut : Time) : L.Arrives p C dl cut := by
  intro v m t hs hv _ w a hta _ hdh hw haw
  have hle : max t g < dl a := lt_of_le_of_lt (max_le_max hta le_rfl) (hdl a)
  exact held_of_recv (h.recv v m t hs hv w (dl a) hle hdh hw
    (haw (dl a) (le_trans (le_max_left a g) (hdl a).le) le_rfl))

/-- An eager log meets every deadline function strictly above `max a g`, at every cut. -/
theorem EagerFrom.delivers {g : Time} (h : L.EagerFrom p g) {dl : Time → Time}
    (hdl : ∀ a, max a g < dl a) (cut : Time) : L.Delivers p dl cut := by
  refine ⟨h.arrives _ hdl cut, ?_⟩
  intro u x τ hτ hu hua hx w a hτa _ _ hw haw
  have hle : τ ≤ dl a := le_trans hτa (le_trans (le_max_left a g) (hdl a).le)
  exact ⟨dl a, le_trans hτ hle, le_rfl, h.txs u x τ hτ hu hua hx w (dl a) hle hw
    (haw (dl a) (le_trans (le_max_left a g) (hdl a).le) le_rfl)⟩

private theorem max_lt_deadline {g g' d : Time} (hg : g ≤ g') (hd : 1 < d) (a : Time) :
    max a g < max a g' + d - 1 :=
  max_lt (lt_of_le_of_lt (le_max_left a g') (by linarith))
    (lt_of_le_of_lt hg (lt_of_le_of_lt (le_max_right a g') (by linarith)))

/-- An eager log from `g` is partially synchronous with every GST `g' ≥ g`, at a delay `Δ > 1`:
`PSync` holds strictly before `max a g' + Δ`, that is by `max a g' + Δ − 1`, and the eager log
serves strictly after `max a g` (at `Δ = 1` it would need same-time service). -/
theorem EagerFrom.psync {g g' : Time} (h : L.EagerFrom p g) (hg : g ≤ g')
    (hΔ : 1 < p.env.ΔAC) : L.PSync p g' :=
  h.delivers (max_lt_deadline hg hΔ) _

/-- In an eager log from `g`, slow messages arrive within `n·Δ` of every GST `g' ≥ g`, at a delay
`Δ > 1` and for every positive `n`. -/
theorem EagerFrom.slowWithin {g g' Δ : Time} {n : ℕ+} (h : L.EagerFrom p g) (hg : g ≤ g')
    (hΔ : 1 < Δ) : L.SlowWithin p ((n : Time) * Δ) g' :=
  h.arrives _ (max_lt_deadline hg (hΔ.trans_le
    (le_mul_of_one_le_left (zero_lt_one.trans hΔ).le (by exact_mod_cast n.pos)))) _

/-- An eager log from `g ≤ 0` with no honest send before `0` is synchronous up
to every cut. -/
theorem EagerFrom.syncUntil {g : Time} (hns : L.SendsFromZero p) (h : L.EagerFrom p g)
    (hg : g ≤ 0) (hΔ : 1 < p.env.ΔAC) (b : Time) : L.SyncUntil p b :=
  (h.psync hg hΔ).syncUntil_zero hns b

/-- Arrival transfers to a log `L'` that agrees with `L` up to `b`, on the point with horizon
`b ≤ horizon`, for deadlines at or after the start (`a ≤ dl a`): everything the clause reads lies at
times `≤ b`. -/
theorem Arrives.prefix {L' : CommLog V M} {C : M → Prop} {dl : Time → Time} {cut b : Time}
    (h : L.Arrives p C dl cut) (hag : L'.AgreesUpTo L b) (hb : b ≤ p.horizon)
    (hdl : ∀ a, a ≤ dl a) : L'.Arrives { p with horizon := b } C dl cut := by
  intro v m t hs hv hr w a hta hdc hdh hw haw
  have ht : t ≤ b := le_trans (le_trans hta (hdl a)) hdh
  obtain ⟨t', ht', hsr, hn⟩ := h v m t (((hag.1 v m t ht).1).mp hs) hv hr w a hta hdc
    (le_trans hdh hb) hw haw
  have hb' : t' ≤ b := le_trans ht' hdh
  exact ⟨t', ht', hsr.imp ((hag.1 w m t' hb').1).mpr ((hag.1 w m t' hb').2).mpr, hn⟩

/-- `Arrives.prefix` for messages and transactions: the two logs have the same slow messages. -/
theorem Delivers.prefix {L' : CommLog V M} {dl : Time → Time} {cut b : Time}
    (h : L.Delivers p dl cut) (hag : L'.AgreesUpTo L b) (hb : b ≤ p.horizon)
    (hdl : ∀ a, a ≤ dl a) : L'.Delivers { p with horizon := b } dl cut := by
  refine ⟨?_, ?_⟩
  · rw [hag.2.2]; exact h.msgs.prefix hag hb hdl
  · intro u x τ hτ hu hua hx w a hτa hdc hdh hw haw
    obtain ⟨τ', h0, hτ', hin⟩ := h.txs u x τ hτ hu hua hx w a hτa hdc (le_trans hdh hb) hw haw
    exact ⟨τ', h0, hτ', by rw [hag.2.1 w τ' (le_trans hτ' hdh)]; exact hin⟩

end CommLog

end Consensus

end
