module
public import ConsensusLeanTest.Goldilocks.FG.ConflictChains
public import ConsensusLean.Spec.Problem.Network
@[expose] public section

/-! # Rejection: forwarding a block without its ancestors

The Goldilocks node forwards an accepted block together with its accepted ancestors, parent first
(`AsChainShape.queueAccepted`). This test drops the ancestors. Node `0` accepts blocks `1`, `2`,
`3` of one chain (`ConflictRun.blk true`) at times `8`, `16`, `24` and forwards each alone; before
the GST `18` the network delivers block `2` to node `1` before block `1`.

Scope: the L0 network model (`CommLog.PSync`) and the FG store (`Store.onBlock`), joined by folding
node `1`'s receipts in order. It is not a run of the engine or of the full node.

(r) `bare_forwarding_stuck`: the log satisfies `PSync 18` up to every horizon, yet node `1` ends
without blocks `2` and `3` and refuses every child of block `2`. (control)
`ancestor_forwarding_accepts`: the same three deliveries, each with the block's ancestors, give the
store that holds all three blocks and has finalized block `1`. -/

namespace Consensus.Goldilocks.BareForwarding

open ConflictRun

/-- Two honest nodes, always awake, `ΔAC = 2`. -/
def point (H : Time) : EnvPoint (Fin 2) where
  env := ⟨2, by decide, 2, by decide, fun _ _ => true⟩
  faultyAt _ := ∅
  faultyAt_mono _ _ _ := le_rfl
  horizon := H
  submit _ _ := []

/-- Node `1`'s receipts in order: the time and the block. -/
def receipts : List (Time × Nat) := [(16, 2), (17, 1), (25, 3)]

/-- Every acceptance forwards the bare block: node `0` at `8`, `16`, `24`, node `1` block `1`. -/
def log : CommLog (Fin 2) Nat where
  sent v m t := (v = 0 ∧ (t, m) ∈ [((8 : Time), 1), (16, 2), (24, 3)]) ∨ (v = 1 ∧ m = 1 ∧ t = 17)
  recv v m t := v = 1 ∧ (t, m) ∈ receipts
  inbox _ _ := []
  fgAtt _ := False

/-- Processing one received block: a refused block changes nothing. -/
noncomputable def receive (st : Store P6 (AC.Payload 6)) (m : Nat) : Store P6 (AC.Payload 6) :=
  (st.onBlock (blk true m)).getD st

/-- The network is partially synchronous with GST `18`. -/
theorem log_psync (H : Time) : log.PSync (point H) 18 := by
  refine ⟨?_, fun v m t _ _ h => h.elim, fun u x τ _ _ _ h => by cases h⟩
  intro v m t hs _ _ w a hta _ _ _ _
  have nw : ∀ u, ¬ Wakes (point H).env w u := fun u h => by cases h.2
  have hw : w = 0 ∨ w = 1 := by omega
  have h18 : (18 : Int) ≤ max a 18 := le_max_right _ _
  have ha : (a : Int) ≤ max a 18 := le_max_left _ _
  have hd : ∀ s : Int, s ≤ 19 ∨ s ≤ a + 1 → s ≤ max a 18 + 2 - 1 := by intro s h; omega
  change ∃ t', t' ≤ max a 18 + 2 - 1 ∧ _
  simp only [log, receipts, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs ⊢
  have : (t = 8 ∧ m = 1) ∨ (t = 16 ∧ m = 2) ∨ (t = 24 ∧ m = 3) ∨ (t = 17 ∧ m = 1) := by tauto
  rcases hw with rfl | rfl <;> rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨8, hd _ (.inl (by decide)), by simp, fun u _ _ => nw u⟩
  · exact ⟨16, hd _ (.inl (by decide)), by simp, fun u _ _ => nw u⟩
  · exact ⟨24, hd _ (.inr (by change (24 : Int) ≤ a at hta; omega)), by simp, fun u _ _ => nw u⟩
  · exact ⟨8, hd _ (.inl (by decide)), by simp, fun u _ _ => nw u⟩
  · exact ⟨17, hd _ (.inl (by decide)), by simp, fun u _ _ => nw u⟩
  · exact ⟨16, hd _ (.inl (by decide)), by simp, fun u _ _ => nw u⟩
  · exact ⟨25, hd _ (.inr (by change (24 : Int) ≤ a at hta; omega)), by simp, fun u _ _ => nw u⟩
  · exact ⟨17, hd _ (.inl (by decide)), by simp, fun u _ _ => nw u⟩

/-- A block whose parent is not held is refused. -/
theorem onBlock_missing {st : Store P6 (AC.Payload 6)} {B : NodeBlock P6 (AC.Payload 6)} {r : Nat}
    (hp : B.parent = some r) (h : st.blocks r = none) : st.onBlock B = none := by
  unfold Store.onBlock
  rw [hp]
  exact ite_eq_left (Or.inr (Or.inl (by rw [h]; rfl)))

/-- A held block is refused. -/
theorem onBlock_held {st : Store P6 (AC.Payload 6)} {B : NodeBlock P6 (AC.Payload 6)}
    (h : (st.blocks B.root).isSome) : st.onBlock B = none := by
  unfold Store.onBlock
  cases B.parent with
  | none => rfl
  | some r => exact ite_eq_left (Or.inl h)

/-- (r) **Bare forwarding is rejected**: the log satisfies partial synchrony up to every horizon,
but node `1`, processing its receipts in order, never holds blocks `2` and `3`, finalizes only
genesis, and refuses every child of block `2`. -/
theorem bare_forwarding_stuck :
    (∀ H, log.PSync (point H) 18) ∧
    let st := receipts.foldl (fun st r => receive st r.2) s₀
    st.blocks (rt true 1) = some (blk true 1) ∧ st.blocks (rt true 2) = none ∧
      st.blocks (rt true 3) = none ∧ st.F = G ∧
      ∀ B : NodeBlock P6 (AC.Payload 6), B.parent = some (rt true 2) → st.onBlock B = none := by
  have h2 : (s₁ true).blocks (rt true 2) = none := by rw [s₁_blocks]; rfl
  have e : receipts.foldl (fun st r => receive st r.2) s₀ = s₁ true := by
    change receive (receive (receive s₀ 2) 1) 3 = _
    have a : receive s₀ 2 = s₀ := by
      unfold receive; rw [onBlock_missing (r := rt true 1) rfl rfl]; rfl
    have b : receive s₀ 1 = s₁ true := by unfold receive; rw [onBlock₁]; rfl
    rw [a, b]; unfold receive; rw [onBlock_missing (r := rt true 2) rfl h2]; rfl
  refine ⟨log_psync, ?_⟩
  rw [e]
  exact ⟨by rw [s₁_blocks]; rfl, h2, by rw [s₁_blocks]; rfl, s₁_F true,
    fun B hB => onBlock_missing hB h2⟩

/-- (control) With each block's ancestors, parent first, in the same order of deliveries, node `1`
holds all three blocks and has finalized block `1`. -/
theorem ancestor_forwarding_accepts :
    let st := receipts.foldl (fun st r => (List.range' 1 r.2).foldl receive st) s₀
    st.blocks (rt true 2) = some (blk true 2) ∧ st.blocks (rt true 3) = some (blk true 3) ∧
      st.F = blk true 1 := by
  have a : receive s₀ 1 = s₁ true := by unfold receive; rw [onBlock₁]; rfl
  have b : receive (s₁ true) 2 = s₂ true := by unfold receive; rw [onBlock₂]; rfl
  have c : receive (s₂ true) 1 = s₂ true := by
    unfold receive; rw [onBlock_held (by rw [s₂_blocks, s₁_blocks]; rfl)]; rfl
  have d : receive (s₂ true) 2 = s₂ true := by
    unfold receive; rw [onBlock_held (by rw [s₂_blocks]; rfl)]; rfl
  have f : receive (s₂ true) 3 = s₃ true := by unfold receive; rw [onBlock₃]; rfl
  have e : receipts.foldl (fun st r => (List.range' 1 r.2).foldl receive st) s₀ = s₃ true := by
    change receive (receive (receive (receive (receive (receive s₀ 1) 2) 1) 1) 2) 3 = _
    rw [a, b, c, c, d, f]
  rw [e]
  exact ⟨by rw [s₃_blocks, s₂_blocks]; rfl, by rw [s₃_blocks]; rfl, F_s₃ true⟩

end Consensus.Goldilocks.BareForwarding

end
