module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.CallReplay
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep

/-! # What links the entries of a node's call log

Consecutive entries of an event's call log agree on the AC fields in `bare`
(`logChain_atCut`): none of them changes without a logged AC call. A client reads the fields it
needs through `LogChain.read`. -/

public section

namespace Consensus.EpbsGoldilocks

open Family CallLog

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run}

/-- The AC fields that the log's clients read. The block declarations are not among them: a block's
reception installs its declaration unlogged. -/
abbrev bare {n : Nat} (a : State n) := (a.heads, a.ptc, a.offers, a.restartTime, a.locks, a.tallies,
  a.blocks, a.envelopes, a.observations, a.voted)

/-- The entries `es` link `a` to `b`, as far as `f` reads the AC state: each entry starts where the
last one ended, and an FG entry changes nothing. -/
inductive LogChain {α : Type} (sp : Goldilocks.AC.ACParams) (f : State sp.n → α) :
    α → List (LogEntry sp) → α → Prop
  | nil (ls) : LogChain sp f ls [] ls
  | cons {a e es ls} : a = f e.acPre → (∀ g, e.cut = .fg g → f e.acPost = f e.acPre) →
      LogChain sp f (f e.acPost) es ls → LogChain sp f a (e :: es) ls

/-- Reading fewer fields. -/
theorem LogChain.read {α β : Type} {sp : Goldilocks.AC.ACParams} {f : State sp.n → α}
    {g : State sp.n → β} (hg : ∀ A B, f A = f B → g A = g B) {A B es}
    (h : LogChain sp f (f A) es (f B)) : LogChain sp g (g A) es (g B) := by
  generalize ha : f A = a at h
  generalize hb : f B = b at h
  induction h generalizing A with
  | nil => rw [hg A B (ha.trans hb.symm)]; exact .nil _
  | cons h hf _ ih => exact .cons (hg _ _ (ha.trans h)) (fun x hx => hg _ _ (hf x hx)) (ih rfl hb)

theorem LogChain.append {α : Type} {sp : Goldilocks.AC.ACParams} {f : State sp.n → α}
    {a b c} {es fs : List (LogEntry sp)}
    (left : LogChain sp f a es b) (right : LogChain sp f b fs c) :
    LogChain sp f a (es ++ fs) c := by
  induction left with
  | nil => exact right
  | cons he hfg _ ih => exact .cons he hfg (ih right)

variable {pub : Model.Public}

private theorem logChain_inv (L₀ : Local ep pub) (D : Duty → Prop) : LogDutyInv L₀ D AnyObj
    fun L ℓ => LogChain (params L₀) bare (bare L₀.node.ac) ℓ (bare L.node.ac) where
  pending _ _ _ := trivial
  inbox _ _ _ _ _ := trivial
  drain h := h
  start _ _ h := h
  step {L _ _ _} s h := by
    refine h.append ?_
    cases s with
    | message => exact .cons rfl (fun _ h => nomatch h) (.nil _)
    | attestation => exact .cons rfl (fun _ _ => rfl) (.nil _)
    | block o ds B d _ _ _ _ hs =>
      rcases onBlock_cases (S := declared L d) hs with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h]
      · exact .cons rfl (fun _ _ => rfl) (.nil _)
      · exact .cons rfl (fun _ _ => rfl) (.cons rfl (fun _ h => nomatch h) (.nil _))
    | _ => exact .nil _
  own s _ h := by
    refine h.append ?_
    cases s with
    | offer => exact .nil _
    | record => exact .cons rfl (fun _ _ => rfl) (.nil _)
    | _ => exact .cons rfl (fun _ h => nomatch h) (.nil _)

set_option linter.unusedSectionVars false in
/-- The calls of a list of duties link the AC states before and after them. -/
theorem LogChain.duties (y : V) (nd : EngineNode ep r.1) (ds : List Duty) :
    LogChain (params nd.st) bare (bare nd.st.node.ac) (runDutiesLog r.2 y nd ds).2
      (bare (runDutiesLog r.2 y nd ds).1.1.st.node.ac) :=
  ((logChain_inv nd.st fun _ => True).eventInd ((digestsOk_iff _ _).mpr fun _ _ _ => trivial)
    (y := y)).duties ds (fun _ _ => trivial) ((nd, []), []) (.nil _)

/-- **An event's call log links the AC state at its cut to the one at the next.** -/
theorem logChain_atCut (y : V) (j : Nat) :
    LogChain (params (Reads.atCut r y j)) bare (bare (Reads.atCut r y j).node.ac)
      (eventLog r y j) (bare (Reads.atCut r y (j + 1)).node.ac) :=
  (logChain_inv (Reads.atCut r y j) _).next_cut ((digestsOk_iff _ _).mpr fun _ _ _ => trivial)
    (.nil _) (fun _ => .nil _) (fun _ => .nil _) (.cons rfl (fun _ h => nomatch h) (.nil _))

/-- An FG entry changes nothing. -/
theorem LogChain.fg_eq {α : Type} {sp : Goldilocks.AC.ACParams} {f : State sp.n → α}
    {a b} {es : List (LogEntry sp)} (h : LogChain sp f a es b)
    {e : LogEntry sp} (he : e ∈ es) {g} (hg : e.cut = .fg g) : f e.acPost = f e.acPre := by
  induction h with
  | nil => cases he
  | cons _ hfg _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact hfg _ hg
    · exact ih he

/-- Fold an indexed invariant of the fields forward along the entries, from index `q`. -/
theorem LogChain.forward {α : Type} {sp : Goldilocks.AC.ACParams} {f : State sp.n → α}
    {P : Nat → α → Prop} {a b} {es : List (LogEntry sp)} (h : LogChain sp f a es b)
    (q : Nat) (h0 : P q a)
    (step : ∀ p e, es[p]? = some e → P (q + p) (f e.acPre) → P (q + p + 1) (f e.acPost)) :
    P (q + es.length) b ∧ ∀ p e, es[p]? = some e → P (q + p) (f e.acPre) := by
  induction h generalizing q with
  | nil => exact ⟨h0, fun _ _ he => nomatch he⟩
  | @cons a e es ls hae _ _ ih =>
    have hpre : P q (f e.acPre) := by subst hae; exact h0
    have hq : ∀ p, q + 1 + p = q + (p + 1) := fun p => by omega
    obtain ⟨hend, hall⟩ := ih (q + 1) (step 0 e rfl hpre) fun p e' he' hp => by
      rw [hq p] at hp ⊢
      exact step (p + 1) e' he' hp
    refine ⟨by rw [List.length_cons, ← hq]; exact hend, fun p e' he' => ?_⟩
    cases p with
    | zero => cases he'; exact hpre
    | succ p => rw [← hq]; exact hall p e' he'

end Consensus.EpbsGoldilocks
