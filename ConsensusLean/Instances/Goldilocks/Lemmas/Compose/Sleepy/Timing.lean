module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Deadline
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Groups
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Invariant
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ETimeOrder
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Node.Handlers
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks Compose: delivery timing helpers

Deadlines after restarts (`ac_deadline_le_of_restarts`) and block stamps after an acceptance
(`blockStamp_ge_of_accept`) and between restarts (`blockStamp_finite`), shared by the transport,
service and delivery arguments. -/

namespace Consensus.Goldilocks.Compose

open AC (ACParams)

/-! ### Deadlines -/

section Deadline

variable {P : Params} {FGP : Type} {A : ACInterface P FGP} {T : ACTrace A}

/-- **The deadline after restarts**: with every restart up to cut `c` at or before `a`, the
deadline of `τ` is at most `max(τ, a) + Δ`. -/
theorem ac_deadline_le_of_restarts {y : Fin P.n} {c : Nat} {a : Time}
    (h : ∀ k ≤ c, T.RestartAt y k → T.time k ≤ a) (τ : Time) :
    T.deadline y c τ ≤ max τ a + P.Δ := by
  unfold ACTrace.deadline
  rcases hw : T.lastWake y c with _ | w
  · change τ + P.Δ ≤ max τ a + P.Δ
    linarith [le_max_left τ a]
  · obtain ⟨k, hk, hrk, rfl⟩ := ACTrace.lastWake_eq_coe hw
    change max τ (T.time k) + P.Δ ≤ max τ a + P.Δ
    linarith [max_le_max (le_refl τ) (h k hk hrk)]

end Deadline

section Node

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (AC.Blk sp.n FGP)} {T : AC.GTrace sp FGP}

/-- After a cut, a block stamp of an honest node is the one before it or the time of the cut,
except that a restart may reset it, to `+∞` unless `q` is genesis; the receipt of `B` stamps `B`. -/
private theorem blockStamp_succ {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    {y : Fin sp.n} (hy : y ∈ H) (c q : Nat) :
    ((T.state y (c + 1)).blockStamp q = (T.state y c).blockStamp q ∧
        ∀ B, T.AcceptAt y c B → B.root ≠ q) ∨
      (T.state y (c + 1)).blockStamp q = AC.ETime.of (T.time c) ∨
      T.RestartAt y c ∧ (q ≠ sp.genesisRoot → (T.state y (c + 1)).blockStamp q = ⊤) := by
  by_cases hn : ∃ ℓ, T.CallAt y c ℓ
  swap
  · exact Or.inl ⟨by rw [Trace.state_succ_of_not T fun ℓ h => hn ⟨ℓ, h⟩],
      fun B ⟨ℓ, h, _⟩ => absurd ⟨ℓ, h⟩ hn⟩
  obtain ⟨ℓ, hc⟩ := hn
  have hΦ := (AC.frameIn_of_callAt hr hy hc).1
  have he := hr.exec c ℓ hc.2 (hc.1 ▸ hy)
  rw [hc.1] at he
  have hB : ∀ B, T.AcceptAt y c B → ℓ.call = .block B := fun B ⟨ℓ', h, hb⟩ =>
    Option.some_injective _ (hc.2.symm.trans h.2) ▸ hb
  rw [Trace.state_succ_of_call T hc,
    ← show _ = T.post c from congrArg Prod.fst he]
  obtain ⟨hblk, -, hoth⟩ := AC.step_blockStamp_eq y (T.state y c) hΦ (hr.time_nonneg c) ℓ.call
  by_cases hb : ∃ B, ℓ.call = .block B
  · obtain ⟨B, hb⟩ := hb
    rw [hblk B hb, Function.update_apply]
    split_ifs with h
    · exact Or.inr (Or.inl rfl)
    · refine Or.inl ⟨rfl, fun B' hB' => ?_⟩
      cases hb.symm.trans (hB B' hB')
      exact Ne.symm h
  by_cases hrs : ℓ.call = .restart
  · rw [hrs]
    rcases (AC.restart_state sp FGP y (T.state y c) ℓ.frame (T.time c) hΦ
      (hr.time_nonneg c)).2.2.2.2.2.2.2.2.2 q with h | ⟨h, -⟩
    exacts [Or.inr (Or.inr ⟨⟨ℓ, hc, hrs⟩, fun hq => h.trans (by simp [AC.ACState.initial, hq])⟩),
      Or.inr (Or.inl h)]
  · exact Or.inl ⟨by rw [hoth (fun B h => hb ⟨B, h⟩) hrs], fun B h => absurd ⟨B, hB B h⟩ hb⟩

/-- **A stamp is not earlier than the acceptance**: after an honest node accepts a block other
than genesis at cut `k`, its stamp is at least the time of `k` (a later receipt or a restart
writes a later time, or a restart resets it to `+∞`). -/
theorem blockStamp_ge_of_accept {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    {y : Fin sp.n} (hy : y ∈ H) {k : Nat} {B : AC.Blk sp.n FGP} (hk : T.AcceptAt y k B)
    (hB : B.root ≠ sp.genesisRoot) :
    ∀ c, k + 1 ≤ c → AC.ETime.of (T.time k) ≤ (T.state y c).blockStamp B.root := by
  intro c hc
  have step : ∀ c, k ≤ c → (T.AcceptAt y c B ∨
      AC.ETime.of (T.time k) ≤ (T.state y c).blockStamp B.root) →
      AC.ETime.of (T.time k) ≤ (T.state y (c + 1)).blockStamp B.root := by
    intro c hkc hpre
    rcases blockStamp_succ hr hy c B.root with ⟨h, hn⟩ | h | ⟨-, h⟩
    · rw [h]; exact hpre.resolve_left fun h => hn B h rfl
    · rw [h]; exact AC.etime_of_le_of.2 (hr.time_mono hkc)
    · rw [h hB]; exact le_top
  induction c, hc using Nat.le_induction with
  | base => exact step k le_rfl (Or.inl hk)
  | succ c hkc ih => exact step c (by omega) (Or.inr ih)

/-- **Between restarts, a finite block stamp stays finite** (a receipt writes a finite time). -/
theorem blockStamp_finite {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    {y : Fin sp.n}
    (hy : y ∈ H) {a b : Nat} (hab : a ≤ b) (hnr : ∀ k, a ≤ k → k < b → ¬ T.RestartAt y k)
    {q : Nat} (h : (T.state y a).blockStamp q < ⊤) : (T.state y b).blockStamp q < ⊤ := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ b hab ih =>
    rcases blockStamp_succ hr hy b q with ⟨h, -⟩ | h | ⟨hrs, -⟩
    · exact h ▸ ih fun k h₁ h₂ => hnr k h₁ (h₂.trans (Nat.lt_succ_self b))
    · exact h ▸ WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _)
    · exact absurd hrs (hnr b hab (Nat.lt_succ_self b))

end Node

end Consensus.Goldilocks.Compose

end
