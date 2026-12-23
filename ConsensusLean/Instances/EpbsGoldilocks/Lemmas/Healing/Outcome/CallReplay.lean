module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Agree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.OwnHeadProvenance
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep

/-! # Exact replay of logged AC calls -/

public section

namespace Consensus.EpbsGoldilocks

open Family CallLog Model

/-- A logged AC entry is the step of its own call, on the state and frame it records. -/
private def Replays {sp : Goldilocks.AC.ACParams} (t : Time) (e : LogEntry sp) : Prop :=
  ∀ ℓ, e.cut = .ac ℓ → ∃ self,
    ((epbsAC sp).step self e.acPre ℓ.frame t ℓ.call) = (e.acPost, ℓ.emits)

private theorem replays_acEntry {sp : Goldilocks.AC.ACParams} (g : Origin sp.n) (k : Fin sp.n) (st)
    (t : Time) (c : (epbsAC sp).Call) : Replays t (acEntry g k st t c) := by
  intro ℓ hℓ
  injection hℓ with hℓ
  subst ℓ
  exact ⟨k, rfl⟩

section Engine

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] (r : (epbsSystem ep V).Run)

/-- Replay the actual AC step of a logged entry at its enclosing event's time. -/
theorem eventLog_ac_step (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {e : LogEntry (params (Reads.atCut r y j))} (he : e ∈ eventLog r y j)
    {ℓ : Goldilocks.ACLabel (epbsAC (params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ) :
    ∃ self, (epbsAC (params (Reads.atCut r y j))).step self e.acPre ℓ.frame (evtTime r j) ℓ.call =
      (e.acPost, ℓ.emits) := by
  suffices h : Replays (evtTime r j) e from h ℓ hℓ
  rcases eventLog_entry hv y j e he with h | ⟨st, rfl⟩
  · cases h with
    | message g k st t m ht => exact ht ▸ replays_acEntry g k st t _
    | block g k st t B ht => exact ht ▸ replays_acEntry g k st t _
    | tick k st t ht => exact ht ▸ replays_acEntry _ k st t _
    | proposal k st t s ht => exact ht ▸ replays_acEntry _ k st t _
    | toFG k st t ht => exact ht ▸ replays_acEntry _ k st t _
    | _ => exact nofun
  · exact replays_acEntry _ _ st _ _

end Engine

/-- Receipt and admission can introduce a current-slot optimistic lock before the
HEAD attempt. Every other lock in that input is inherited, possibly clipped. -/
private theorem optimistic_locks_before_head {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {ls : List Lock} (hls : A.locks = ls) {l : Lock}
    (hl : l ∈ (AC.optimistic sp A Φ t).locks) :
    (∃ k ∈ ls, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
      (l.slot = sp.slot t ∧ Confirmation.optimisticSelect sp Φ t
        (AC.joined sp A t) (AC.veto sp A Φ t) (A.headView Φ (sp.slot t) ⊤) = some l.target) := by
  rcases AC.optimistic_locks hl with h | h | h
  · exact Or.inl ⟨l, hls ▸ h, rfl, .refl⟩
  · obtain ⟨k, hk, _, _, hs, _, _, _, he⟩ := AC.mem_live h
    exact Or.inl ⟨k, hls ▸ hk, hs.symm, he⟩
  · exact Or.inr h

/-- The emitted HEAD itself carries the tally of its actual pre-cast walk. -/
private theorem head_tally_of_tryHead {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {em : AC.Em sp} {v : HeadVote sp.n}
    (hem : em ∈ (AC.tryHead sp A Φ t self).2) (hv : em.msg = .head v) :
    ∃ q, em.readPoint.tallies = q :: A.tallies ∧ q.emittedHead = some v ∧ q.frame = Φ ∧
      q.time = t ∧ WalkInput sp q false A ∧ A.voted ≠ (sp.slot t : Int) := by
  classical
  unfold AC.tryHead at hem
  dsimp only at hem
  split at hem
  · cases hem
  rename_i hguard
  generalize hw : AC.walk sp A Φ t false = w at hem
  obtain ⟨U, H, d⟩ := w
  dsimp only at hem
  split at hem
  · cases hem
  split at hem
  · cases hem
  obtain rfl := List.mem_singleton.mp hem
  cases hv
  have hT := congrArg (fun w : State sp.n × Node × _ => w.1.tallies) hw
  have hshape : ∃ q, U.tallies = q :: A.tallies ∧ q.frame = Φ ∧ q.time = t ∧
      q.emittedHead = none := by
    rw [← hT]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨q, hU, hframe, ht, hno⟩ := hshape
  refine ⟨{q with emittedHead := some _}, ?_, rfl, hframe, ht, ?_, ?_⟩
  · change U.tallies.modifyHead _ = _
    rw [hU]
    rfl
  · have hq : {q with emittedHead := none} = q := by cases q; simp_all
    unfold WalkInput
    dsimp only
    rw [hq, hframe, ht]
    exact hT.trans hU
  · exact fun h => hguard (Or.inr (Or.inl h))

/-- Replay a stepped AC call to locate the exact HEAD input and tally. For receipt
and admission this includes the optimistic update before the walk. -/
theorem head_tally_of_step {sp : Goldilocks.AC.ACParams} {pre : State sp.n}
    {Ψ : Frame sp.n} {t : Time} {self : Fin sp.n} {c : (epbsAC sp).Call}
    {em : AC.Em sp} {v : HeadVote sp.n}
    (hem : em ∈ ((epbsAC sp).step self pre Ψ t c).2) (hv : em.msg = .head v) :
    ∃ A q, (epbsAC sp).step self pre Ψ t c = AC.tryHead sp A (eraseFrame Ψ) t self ∧
      em.readPoint.tallies = q :: A.tallies ∧ q.emittedHead = some v ∧ q.frame = eraseFrame Ψ ∧
      q.time = t ∧ WalkInput sp q false A ∧ A.voted ≠ (sp.slot t : Int) ∧
      (∀ l ∈ A.locks,
        (∃ k ∈ pre.locks, k.slot = l.slot ∧ Extends (eraseFrame Ψ) l.target k.target) ∨
        (∃ S : State sp.n, A = AC.optimistic sp S (eraseFrame Ψ) t ∧
          S.tallies = pre.tallies ∧ l.slot = sp.slot t ∧
          Confirmation.optimisticSelect sp (eraseFrame Ψ) t (AC.joined sp S t)
            (AC.veto sp S (eraseFrame Ψ) t) (S.headView (eraseFrame Ψ) (sp.slot t) ⊤) =
            some l.target)) := by
  let Φ := eraseFrame Ψ
  suffices h : ∃ A, (epbsAC sp).step self pre Ψ t c = AC.tryHead sp A Φ t self ∧
      (∀ l ∈ A.locks, (∃ k ∈ pre.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
        (∃ S : State sp.n, A = AC.optimistic sp S Φ t ∧ S.tallies = pre.tallies ∧
          l.slot = sp.slot t ∧
          Confirmation.optimisticSelect sp Φ t (AC.joined sp S t) (AC.veto sp S Φ t)
            (S.headView Φ (sp.slot t) ⊤) = some l.target)) by
    obtain ⟨A, hA, hl⟩ := h
    rw [hA] at hem
    obtain ⟨q, hq⟩ := head_tally_of_tryHead hem hv
    obtain ⟨hts, he, hf, ht, hw, hguard⟩ := hq
    exact ⟨A, q, hA, hts, he, hf, ht, hw, hguard, hl⟩
  have opt (S : State sp.n) (hS : S.locks = pre.locks) (hT : S.tallies = pre.tallies)
      (hstep : (epbsAC sp).step self pre Ψ t c = AC.tryHead sp (AC.optimistic sp S Φ t) Φ t self) :
      ∃ A, (epbsAC sp).step self pre Ψ t c = AC.tryHead sp A Φ t self ∧
        (∀ l ∈ A.locks, (∃ k ∈ pre.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
          (∃ W : State sp.n, A = AC.optimistic sp W Φ t ∧ W.tallies = pre.tallies ∧
            l.slot = sp.slot t ∧
            Confirmation.optimisticSelect sp Φ t (AC.joined sp W t) (AC.veto sp W Φ t)
              (W.headView Φ (sp.slot t) ⊤) = some l.target)) :=
    ⟨AC.optimistic sp S Φ t, hstep, fun _ hl =>
      (optimistic_locks_before_head hS hl).imp id (fun h => ⟨S, rfl, hT, h⟩)⟩
  cases c with
  | message m =>
    refine opt (AC.receive sp (eraseState pre) t m) (AC.receive_locks m).1 ?_ rfl
    cases m <;> dsimp only [AC.receive] <;> (try split) <;> rfl
  | block B =>
    classical
    let S := eraseState pre
    let B' := eraseBlock B
    let U := if ∃ C u, (C,u) ∈ S.blocks ∧ C.root = B'.root then S else
        {S with blocks := (B',t) :: S.blocks}
    have hU : U.locks = pre.locks := by unfold U; split <;> rfl
    have hT : U.tallies = pre.tallies := by unfold U; split <;> rfl
    exact opt U hU hT rfl
  | proposal | toFG | restart => cases hem
  | tick =>
    classical
    change em ∈ (AC.tick sp (eraseState pre) (eraseFrame Ψ) t self).2 at hem
    change ∃ A, AC.tick sp (eraseState pre) (eraseFrame Ψ) t self = AC.tryHead sp A Φ t self ∧ _
    unfold AC.tick at hem ⊢
    dsimp only at hem ⊢
    by_cases hj : ¬AC.joined sp (eraseState pre) t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hj)] at hem
      cases hem
    by_cases hd : t = sp.ts (sp.slot t) + sp.Δ
    · refine ⟨eraseState pre, ?_, fun l hl => Or.inl ⟨l, hl, rfl, .refl⟩⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hj), ite_eq_left_of_eq_true _ _ (eq_true hd)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hj),
      ite_eq_right_of_eq_false _ _ (eq_false hd)] at hem
    split at hem
    · generalize (if sp.slot t = 0 then eraseState pre else
        AC.regular sp (eraseState pre) (eraseFrame Ψ) t (sp.slot t - 1)) = U at hem
      split at hem
      · obtain rfl := List.mem_singleton.mp hem
        cases hv
      · cases hem
    · cases hem

/-- A logged HEAD supplies the tally and walk input of that exact emission. -/
theorem eventLog_head_tally {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} (hv : (epbsSystem ep V).Valid r)
    {y : V} {j : Nat} {e : LogEntry (Family.params (Reads.atCut r y j))}
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))}
    (he : e ∈ eventLog r y j) (hcut : e.cut = .ac ℓ)
    {em : AC.Em (Family.params (Reads.atCut r y j))} {v : HeadVote (Fintype.card V)}
    (hem : em ∈ ℓ.emits) (hm : em.msg = .head v) :
    let sp := Family.params (Reads.atCut r y j)
    let Φ := eraseFrame ℓ.frame
    let t := evtTime r j
    ∃ self A q, em ∈ (AC.tryHead sp A Φ t self).2 ∧
      e.acPost = (AC.tryHead sp A Φ t self).1 ∧
      em.readPoint.tallies = q :: A.tallies ∧ q.emittedHead = some v ∧ q.frame = Φ ∧
      q.time = t ∧ WalkInput sp q false A ∧ A.voted ≠ (sp.slot t : Int) ∧
      (∀ l ∈ A.locks, (∃ k ∈ e.acPre.locks, k.slot = l.slot ∧ Extends Φ l.target k.target) ∨
        (∃ S : State sp.n, A = AC.optimistic sp S Φ t ∧ S.tallies = e.acPre.tallies ∧
          l.slot = sp.slot t ∧
          Confirmation.optimisticSelect sp Φ t (AC.joined sp S t) (AC.veto sp S Φ t)
            (S.headView Φ (sp.slot t) ⊤) = some l.target)) := by
  obtain ⟨self, hs⟩ := eventLog_ac_step r hv he hcut
  have h : em ∈ ((epbsAC (Family.params (Reads.atCut r y j))).step self e.acPre ℓ.frame
      (evtTime r j) ℓ.call).2 := by rw [hs]; exact hem
  obtain ⟨A, q, hstep, ht⟩ := head_tally_of_step h hm
  rw [hstep] at h hs
  exact ⟨self, A, q, h, (congrArg Prod.fst hs).symm, ht⟩

/-- A successful HEAD attempt keeps its read point's tallies in the post-state.
The post-emission optimistic update can prepend another tally but cannot
replace the pre-cast one. -/
theorem tryHead_tallies_append {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} {self : Fin sp.n} {em : AC.Em sp}
    (hem : em ∈ (AC.tryHead sp A Φ t self).2) :
    ∃ qs, (AC.tryHead sp A Φ t self).1.tallies = qs ++ em.readPoint.tallies := by
  classical
  have opt (S : State sp.n) : ∃ qs, (AC.optimistic sp S Φ t).tallies = qs ++ S.tallies := by
    unfold AC.optimistic AC.record
    dsimp only
    split_ifs <;> split <;> (try split_ifs) <;> first | exact ⟨[], rfl⟩ | exact ⟨[_], rfl⟩
  unfold AC.tryHead at hem ⊢
  dsimp only at hem ⊢
  by_cases hg : ¬AC.joined sp A t ∨ A.voted = (sp.slot t : Int) ∨ sp.ts (sp.slot t) + sp.Δ < t
  · simp only [hg, ↓reduceIte] at hem
    cases hem
  simp only [hg, ↓reduceIte] at hem ⊢
  generalize AC.walk sp A Φ t false = w at hem ⊢
  obtain ⟨U, H, d⟩ := w
  dsimp only at hem ⊢
  split_ifs at hem ⊢ <;> first
    | (obtain rfl := List.mem_singleton.mp hem; exact opt _)
    | exact (List.not_mem_nil hem).elim

end Consensus.EpbsGoldilocks

end
