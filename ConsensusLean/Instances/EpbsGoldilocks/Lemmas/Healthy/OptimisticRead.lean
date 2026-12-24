module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LockLine
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockChain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields

/-! # The optimistic beacon read: a HEAD vote stays in the reader's support

G4(b) conjunct 2 reads the candidate at the latest arrival of the honest votes of its batch. A
vote in a reader's slot-`s` support at cut `i` is still there at a later cut `k` of the same reader
with no restart in between, while the block its (PENDING or EMPTY) target names stays above the
finalized tip: the pool keeps the vote (`heads_persist`), the AC block entries keep the target's
stamp finite (`blocks_persist`), and the store keeps the block (`store_tree_mono_le`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- Support of the full slot view: a held vote of the slot whose stamp is finite. -/
theorem mem_headView_top_support {n : Nat} {A : State n} {Φ : Frame n} {s : Nat}
    {a : HeadVote n} : a ∈ (A.headView Φ s ⊤).support ↔
      (∃ u, (a, u) ∈ A.heads ∧ a.slot = s) ∧ A.headStamp Φ a < ⊤ :=
  AC.mem_read_support.trans (and_congr_left fun _ => AC.mem_read_held.trans
    (exists_congr fun u => and_congr_right fun _ =>
      and_iff_left (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top u))))

/-- **A vote of any target status stays in the reader's support** (`headSupport_persist` with a
FULL target too): a FULL target's stamp also reads a binding envelope over a stored block, and
envelopes persist (`envelope_mono`). -/
theorem headSupport_persist_full (hv : (epbsSystem ep V).Valid r) (y : V) {i k : Nat}
    (hik : i ≤ k) (hk : k ≤ r.2.events.length)
    (hno : ∀ j, i ≤ j → j < k → ∀ w, r.2.events[j]? ≠ some (.restart y w)) {s : Nat}
    {a : HeadVote (Fintype.card V)}
    (ha : a ∈ ((Reads.atCut r y i).node.ac.headView
      (Goldilocks.Node.frame (Reads.atCut r y i).node) s ⊤).support)
    (hFB : ∀ B ∈ (Reads.atCut r y k).node.fg.tree, B.root = a.target.root →
      (Reads.atCut r y k).node.fg.Anc (Reads.atCut r y k).node.fg.F B) :
    a ∈ ((Reads.atCut r y k).node.ac.headView
      (Goldilocks.Node.frame (Reads.atCut r y k).node) s ⊤).support := by
  obtain ⟨⟨u, hu, hs⟩, hst⟩ := mem_headView_top_support.mp ha
  obtain ⟨⟨B, hB, hBr, hBs⟩, ⟨C, w, hC, hCr, hw⟩, hE⟩ := AC.headStamp_lt_iff.mp hst
  have hBk := store_tree_mono_le hik hk hB.1
  refine mem_headView_top_support.mpr ⟨⟨u, Family.heads_persist hv y hik hno _ hu, hs⟩,
    AC.headStamp_lt_iff.mpr ⟨⟨B, ⟨hBk, hFB B hBk hBr⟩, hBr, hBs⟩,
      ⟨C, w, Family.blocks_persist hv y hik hC, hCr, hw⟩, fun hf => ?_⟩⟩
  obtain ⟨E, v, hE, hv', D, z, hD, hDr⟩ := hE hf
  exact ⟨E, v, envelope_mono r.2 hv y hik hk hE, hv', D, z, Family.blocks_persist hv y hik hD, hDr⟩

namespace AC

open Goldilocks.AC (ACParams)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- A fast lock of slot `σ`, unexpired at `σ`, at or above `x`. -/
def LockAbove (Φ : Frame sp.n) (x : Node) (σ : Nat) (A : State sp.n) : Prop :=
  ∃ l ∈ A.locks, l.fast = true ∧ l.slot = σ ∧ σ ≤ l.expiry ∧ Extends Φ x l.target

theorem lockAbove_iff {x : Node} {σ : Nat} : LockAbove Φ x σ A ↔
    ∃ l ∈ A.locks, l.fast = true ∧ l.slot = σ ∧ σ ≤ l.expiry ∧ Extends Φ x l.target := Iff.rfl

/-- An AC state grows another's envelopes and observations. -/
def GrowsPayload (A A' : State sp.n) : Prop :=
  (∀ e ∈ A.envelopes, e ∈ A'.envelopes) ∧ ∀ o ∈ A.observations, o ∈ A'.observations

theorem growsPayload_iff {A A' : State sp.n} : GrowsPayload A A' ↔
    (∀ e ∈ A.envelopes, e ∈ A'.envelopes) ∧ ∀ o ∈ A.observations, o ∈ A'.observations := Iff.rfl

theorem GrowsPayload.refl (A : State sp.n) : GrowsPayload A A := ⟨fun _ h => h, fun _ h => h⟩

theorem GrowsPayload.trans {A B C : State sp.n} (h₁ : GrowsPayload A B) (h₂ : GrowsPayload B C) :
    GrowsPayload A C := ⟨fun e h => h₂.1 e (h₁.1 e h), fun o h => h₂.2 o (h₁.2 o h)⟩

theorem receive_growsPayload (m : Message sp.n) : GrowsPayload A (receive sp A t m) := by
  classical
  cases m <;> simp only [receive] <;> (try split_ifs) <;>
    exact ⟨fun e he => by simp [he], fun o ho => by simp [ho]⟩

private theorem receive_heads_sub (m : Message sp.n) :
    ∀ e ∈ A.heads, e ∈ (receive sp A t m).heads := by
  have pool {α : Type} (pool : Pool sp.n α) ok v : ∀ e ∈ pool, e ∈ pool.receive sp t ok v := by
    intro e he
    unfold Pool.receive
    dsimp only
    split
    · exact List.mem_cons_of_mem _ he
    · exact he
  intro e he
  cases m <;> dsimp only [receive] <;> (try split_ifs) <;> first | exact he | exact pool _ _ _ e he

theorem optimistic_growsPayload : GrowsPayload A (optimistic sp A Φ t) := by
  classical
  unfold optimistic record
  dsimp only
  split <;> split_ifs <;> exact ⟨fun e he => he, fun o ho => ho⟩

/-! ### The steps of a call before the regular confirmation

Before the regular confirmation time of its slot, a call unlocks, or it receives and then takes an
optimistic step (`step_ind`). -/

/-- `B` has the inputs of an optimistic step at `A`, and its confirmation. -/
structure SameInputs (A B : State sp.n) : Prop where
  heads : B.heads = A.heads
  blocks : B.blocks = A.blocks
  envelopes : B.envelopes = A.envelopes
  observations : B.observations = A.observations
  restartTime : B.restartTime = A.restartTime
  latest : B.latestConfirmed = A.latestConfirmed

/-- `B` is `A` after a receipt: more ballots, blocks and payloads. -/
structure Received (A B : State sp.n) : Prop where
  heads : ∀ e ∈ A.heads, e ∈ B.heads
  payload : GrowsPayload A B
  restartTime : B.restartTime = A.restartTime
  locks : B.locks = A.locks

private theorem received (m : Message sp.n) : Received A (receive sp A t m) :=
  ⟨receive_heads_sub m, receive_growsPayload m, receive_restartTime .., (receive_locks m).1⟩

/-- `B` has the locks of `A`, or those of `A` after an unlock of the preceding slot. -/
abbrev Unlocked (Φ : Frame sp.n) (t : Time) (A B : State sp.n) : Prop :=
  B.locks = A.locks ∨ ∃ V, B.locks = (unlock sp A Φ t V (sp.slot t - 1)).locks

/-- A HEAD attempt unlocks, and it may then receive its own ballot and take an optimistic step. -/
private theorem tryHead_steps {P₀ P : State sp.n → Prop} (weaken : ∀ B, P B → P₀ B)
    (keep : ∀ B B', SameInputs B B' → Unlocked Φ t B B' → P B → P B') (self : Fin sp.n)
    (vote : ∀ B C, Received B C → (∀ e ∈ C.heads, e ∈ (tryHead sp A Φ t self).1.heads) →
      P₀ B → P (optimistic sp C Φ t)) (h : P A) : P (tryHead sp A Φ t self).1 := by
  revert vote
  unfold tryHead
  dsimp only
  split
  · exact fun _ => h
  have hw := walk_locks (sp := sp) (A := A) (Φ := Φ) (t := t) false false
  have hs : SameInputs A (walk sp A Φ t false).1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  generalize walk sp A Φ t false = w at hw hs
  obtain ⟨U, H, d⟩ := w
  simp only [Bool.false_eq_true, ↓reduceIte] at hw
  have hU (tal) (v : Int) : P {U with tallies := tal, voted := v} :=
    keep A _ ⟨hs.1, hs.2, hs.3, hs.4, hs.5, hs.6⟩ (.inr ⟨_, hw⟩) h
  dsimp only
  split
  · exact fun _ => h
  split
  · exact fun _ => hU _ _
  · exact fun vote => vote _ _ (received _)
      (fun e he => by rw [optimistic_heads]; exact he) (weaken _ (hU _ _))

/-- A HEAD attempt only adds to the pool. -/
theorem tryHead_heads_sub (self : Fin sp.n) :
    ∀ e ∈ A.heads, e ∈ (tryHead sp A Φ t self).1.heads :=
  tryHead_steps (P₀ := fun B => ∀ e ∈ A.heads, e ∈ B.heads) (fun _ h => h)
    (fun _ _ hs _ h e he => hs.heads ▸ h e he) self
    (fun _ _ hr _ h e he => by rw [optimistic_heads]; exact hr.heads e (h e he)) fun _ he => he

/-- **Induction over one AC call** before the regular confirmation time. `P` holds after the call
when it survives an unlock and holds after each optimistic step that follows a receipt. Before a
block call, whose frame is new, only the weaker `P₀` need hold: the call takes such a step. -/
theorem step_ind {Ψ : Frame sp.n} {P₀ P : State sp.n → Prop} (weaken : ∀ B, P B → P₀ B)
    (keep : ∀ B B', SameInputs B B' → Unlocked (eraseFrame Ψ) t B B' → P B → P B') (self : Fin sp.n)
    (ht : t ≠ sp.ts (sp.slot t) + 2 * sp.Δ) (c : (epbsAC sp).Call) (hc : c ≠ .restart)
    (vote : ∀ B C, Received B C → (∀ e ∈ C.heads, e ∈ ((epbsAC sp).step self A Ψ t c).1.heads) →
      P₀ B → P (optimistic sp C (eraseFrame Ψ) t))
    (h₀ : P₀ (eraseState A)) (h : (∀ B, c ≠ .block B) → P (eraseState A)) :
    P ((epbsAC sp).step self A Ψ t c).1 := by
  classical
  have receive_ind {C : State sp.n} (hr : Received (eraseState A) C)
      (vote : ∀ B C', Received B C' → (∀ e ∈ C'.heads,
          e ∈ (tryHead sp (optimistic sp C (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1.heads) →
        P₀ B → P (optimistic sp C' (eraseFrame Ψ) t)) :
      P (tryHead sp (optimistic sp C (eraseFrame Ψ) t) (eraseFrame Ψ) t self).1 :=
    tryHead_steps weaken keep self vote (vote _ _ hr
      (fun e he => tryHead_heads_sub self e (by rw [optimistic_heads]; exact he)) h₀)
  cases c with
  | tick =>
    revert vote
    change (∀ B C : State sp.n, Received B C →
      (∀ e ∈ C.heads, e ∈ (tick sp (eraseState A) (eraseFrame Ψ) t self).1.heads) → P₀ B →
        P (optimistic sp C (eraseFrame Ψ) t)) → P (tick sp (eraseState A) (eraseFrame Ψ) t self).1
    unfold tick
    dsimp only
    simp only [ht, ↓reduceIte]
    split_ifs
    all_goals first
      | exact fun _ => h nofun
      | exact fun vote => tryHead_steps weaken keep self vote (h nofun)
  | proposal =>
    change P (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1
    unfold AC.proposal
    dsimp only
    split
    · exact h nofun
    · exact keep (eraseState A) _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (.inl rfl) (h nofun)
  | toFG => exact h nofun
  | message m => exact receive_ind (received m) vote
  | block B =>
    refine receive_ind ?_ vote
    split
    · exact ⟨fun _ h => h, .refl _, rfl, rfl⟩
    · exact ⟨fun _ h => h, ⟨fun _ h => h, fun _ h => h⟩, rfl, rfl⟩
  | restart => exact absurd rfl hc

/-- An unlock of the preceding slot keeps a fast lock of the slot at or above `x`, when `x` is
rooted and in the domain. -/
theorem unlocked_lockAbove (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {x : Node}
    (hx : ∃ B ∈ Φ.tree, B.root = x.root) (hDom : domain sp A Φ Φ.tree x)
    (h : LockAbove Φ x (sp.slot t) A) {B : State sp.n} (hB : Unlocked Φ t A B) :
    LockAbove Φ x (sp.slot t) B := by
  classical
  obtain ⟨l₀, h₀, hf, hs, he, hxl⟩ := h
  rcases hB with hB | ⟨V, hB⟩
  · exact ⟨l₀, hB ▸ h₀, hf, hs, he, hxl⟩
  obtain ⟨l, hl, hls, hlf, hle, hxl'⟩ :=
    exists_live (t := t) hTree hRoot h₀ he (root_of_extends hx hxl) hDom hxl
  refine ⟨l, ?_, hlf ▸ hf, hls.trans hs, hle ▸ he, hxl'⟩
  rw [hB]
  unfold unlock
  refine List.mem_map.mpr ⟨l, hl, ?_⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

open Classical in
/-- **An optimistic step on a full batch confirms and fast-locks at or above `x`.** With more
than three quarters of the seats honest, every honest seat holding a resolved vote at or above
`x` in the slot's view, `x` a candidate of the slot not vetoed, the confirmation and a fresh fast
lock of the slot are at or above `x`. -/
theorem optimistic_establish (hTree : Φ.tree.Finite)
    (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree) {x : Node}
    (hgate : joined sp A t ∧ 0 < sp.slot t ∧ t < sp.ts (sp.slot t) + 2 * sp.Δ)
    (hx : Confirmation.Candidate Φ (sp.slot t) x) (hveto : ¬ veto sp A Φ t x)
    (seats Hn : Finset (Fin sp.n)) (hHs : Hn ⊆ seats) (hseats : seats.card = sp.committeeSize)
    (hFault : 4 * (seats \ Hn).card < seats.card)
    (hAssigned : ∀ a ∈ (A.headView Φ (sp.slot t) ⊤).support, a.signer ∈ seats)
    (hHonest : ∀ a ∈ (A.headView Φ (sp.slot t) ⊤).support, a.signer ∈ Hn → Extends Φ x a.target)
    (hCast : ∀ k ∈ Hn, ∃ a ∈ (A.headView Φ (sp.slot t) ⊤).support, a.signer = k ∧
      ∃ B ∈ Φ.tree, B.root = a.target.root) :
    Extends Φ x (optimistic sp A Φ t).latestConfirmed ∧
      LockAbove Φ x (sp.slot t) (optimistic sp A Φ t) := by
  obtain ⟨y, hy, hxy⟩ := optimisticSelect_extends hTree hRoot hgate hx hveto seats Hn hHs hseats
    hFault hAssigned hHonest hCast
  obtain ⟨hlat, hlock⟩ := optimistic_confirms hgate hy
  exact ⟨hxy.trans hlat, _, hlock, rfl, rfl, slot_le_fastExpiry (by omega), hxy⟩

end AC

end Consensus.EpbsGoldilocks

end
