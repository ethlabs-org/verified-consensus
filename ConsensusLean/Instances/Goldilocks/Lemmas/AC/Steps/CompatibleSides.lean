module
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Agree.Pool
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Origin
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks AC: when a held vote was admitted

A vote of slot `s` in an honest node's pool was admitted from `t_s` on, and before `T` if its stamp
is. Confirmations of slot `s` count votes stamped before `T = t_s + 2Δ`. -/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → ACState sp.n}

theorem ts_add (s : Nat) (a : Time) :
    sp.ts (s + 1 : Nat) + a = sp.ts s + 4 * sp.Δ + a := by
  simp only [ACParams.ts]; push_cast; ring

/-- The slot of a time in `[t_s, t_s + 4Δ)` is `s`. -/
theorem CompatibleSides.slot_of_lt {s : Nat} {t : Time}
    (h₁ : sp.ts s ≤ t) (h₂ : t < sp.ts s + 4 * sp.Δ) :
    sp.slot t = s :=
  slot_of_mem sp s h₁ (by rw [← add_zero (sp.ts (s + 1 : Nat)), ts_add]; linarith)

/-- A vote that an honest node holds before cut `c`, of slot `s`, with an admission
stamp before `T`, was admitted by the node at a time in `[t_s, T)` (a restart empties the pools).
From starts up to the vote permission. -/
theorem admitted_of_held
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    (hini : ∀ y, VoteStart sp.genesisRoot (ini y)) {X : Fin sp.n}
    (hX : X ∈ H) {c s : Nat} {v : Vote sp.n} (hvs : v.slot = s) (hv : v ∈ (tr.state X c).pool s)
    {T : Time} (hlt : ∀ k < c, (tr.state X c).voteStamp v = ETime.of (tr.time k) → tr.time k < T) :
    ∃ k, tr.SendOrAdmit X k v ∧ sp.ts s ≤ tr.time k ∧ tr.time k < T := by
  subst hvs
  obtain ⟨k, hk, hsend, hst, hsl⟩ := pool_origin_sent hr hini hX c v hv
  exact ⟨k, hsend, ((ts_le_iff_le_slot sp (hr.time_nonneg k)) _).2 (by exact_mod_cast hsl),
    hlt k hk hst⟩

end Consensus.Goldilocks.AC

end
