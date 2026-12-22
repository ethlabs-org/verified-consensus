module
public import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Effective
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Active
import ConsensusLean.Instances.Goldilocks.Lemmas.DynastyRule.Accountable
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Validators that have exited cost nothing

Once every table of what each honest node has finalized applies the exits, no table in use gives
weight to the validators that exited (`applied_after`, `faultsBelow_of_exits`). This holds for
every block that an honest node is the first to accept, however far that node is behind the others:
it accepts only blocks on top of what it has itself finalized. So all of them may turn faulty, even
if they are a third of the validators or more. -/

namespace Consensus.Goldilocks.TableRule
open Model FG

/-- The exit of validator `o`, as a transaction. -/
def exitTx {n : Nat} (o : Fin n) : Tx := Nat.pair (o.val + 1) 0

theorem decode_exitTx {n : Nat} (o : Fin n) :
    Valset.Request.decode n (exitTx o) = some ⟨o, .exit, 0⟩ := by
  have h : 0 < o.val + 1 ∧ o.val + 1 - 1 < n := ⟨by omega, by omega⟩
  simp only [Valset.Request.decode, exitTx, Nat.unpair_pair, Nat.unpair_zero, h, and_self,
    ↓reduceDIte]
  rfl

theorem exitTx_injective {n : Nat} : Function.Injective (exitTx (n := n)) := fun a b h => by
  have := congrArg (fun x => (Nat.unpair x).1) h
  simp only [exitTx, Nat.unpair_pair] at this
  exact Fin.ext (by omega)

/-- **A table of exits** gives weight zero to those who exit in it, and one to everybody else. -/
theorem weightsOf_exits {n : Nat} (H : List Tx) (h : ∀ x ∈ H, ∃ o : Fin n, x = exitTx o)
    (o : Fin n) : Valset.weightsOf n H o = if exitTx o ∈ H then 0 else 1 := by
  let st := fun H : List Tx => H.foldl (fun s x => match Valset.Request.decode n x with
    | some q => Valset.applyRequest s q
    | none => s) (Valset.genesis n, [])
  suffices ∀ o : Fin n, ((st H).1 o = if exitTx o ∈ H then 0 else 1) ∧
      ∀ m, (o, m) ∈ (st H).2 → exitTx o ∈ H from (this o).1
  induction H using List.reverseRecOn with
  | nil => exact fun o => ⟨rfl, fun m hm => by cases hm⟩
  | append_singleton H x ih =>
    have ih := ih fun y hy => h y (List.mem_append_left _ hy)
    obtain ⟨p, rfl⟩ := h x (by simp)
    have e : st (H ++ [exitTx p]) = Valset.applyRequest (st H) ⟨p, .exit, 0⟩ := by
      simp only [st, List.foldl_append, List.foldl_cons, List.foldl_nil, decode_exitTx]
    intro o
    rw [e]
    unfold Valset.applyRequest
    dsimp only
    by_cases hu : (p, 0) ∈ (st H).2
    · have hp := (ih p).2 0 hu
      rw [ite_eq_left hu]
      refine ⟨?_, fun m hm => List.mem_append_left _ ((ih o).2 m hm)⟩
      rw [(ih o).1]
      refine ite_congr (propext ⟨fun h => List.mem_append_left _ h, fun h => ?_⟩) (fun _ => rfl)
        fun _ => rfl
      rcases List.mem_append.1 h with h | h
      · exact h
      · rwa [List.mem_singleton.1 h]
    · rw [ite_eq_right hu]
      by_cases ho : o = p
      · subst ho
        refine ⟨?_, fun _ _ => by simp⟩
        rw [ite_eq_left (by simp)]
        exact Function.update_self ..
      · have hne : exitTx o ≠ exitTx p := fun h => ho (exitTx_injective h)
        refine ⟨?_, fun m hm => ?_⟩
        · refine (Function.update_of_ne ho ..).trans ((ih o).1.trans ?_)
          simp [hne]
        · rcases List.mem_append.1 hm with hm | hm
          · exact List.mem_append_left _ ((ih o).2 m hm)
          · cases List.mem_singleton.1 hm
            exact absurd rfl ho

section Run
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {K : Advert} {M : Mechanism} {N : Host F (pubOf E)} {rho : Run F E}

omit [DecidableEq V] in
/-- A table of a chain holds only requests of the chain. -/
theorem mem_requests_of_table {c : List (FGBlock N.P.n)} {H : List Tx} (hH : H ∈ tablesOf M N c)
    {x : Tx} (hx : x ∈ H) : x ∈ requests c := by
  unfold tablesOf Mechanism.tables at hH
  split at hH
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hH
    exact (List.take_sublist _ _).subset hx
  · cases hH

theorem requests_append {n : Nat} {c d : List (FGBlock n)} {x : Tx} (h : x ∈ requests c) :
    x ∈ requests (c ++ d) := by
  unfold requests txs at h ⊢
  rw [List.flatMap_append, List.filter_append]
  exact List.mem_append_left _ h

/-- **What everybody has finalized with all requests `P` applied stays applied**: if at cut `j₀`
every table of every honest node's finalized chain starts with `P`, then so does every table of a
block that an honest node is the first to accept from then on. The node may be behind all others. -/
theorem applied_after (hv : rho.ExecutionValid) (hM : M.Forward) (R : FinalFacts K M N rho)
    (grows : ∀ v i j, i ≤ j → HonestCut rho v j →
      finalChain (nodeAt N rho v i) <+: finalChain (nodeAt N rho v j)) {P : List Tx} {j₀ : Nat}
    (h₀ : ∀ v, HonestCut rho v j₀ → ∀ H ∈ tablesOf M N (finalChain (nodeAt N rho v j₀)), P <+: H)
    {v : V} {i : Nat} {c : List (FGBlock N.P.n)} {b : FGBlock N.P.n} (hi : j₀ ≤ i)
    (hf : FirstAccepts N rho v i c b) : ∀ H ∈ tablesOf M N c, P <+: H := by
  have mono := ((Model.sysOf_laws O F V).trace ⟨E, rho⟩ hv).cutTime_mono
  change ∀ a b, a ≤ b → b ≤ rho.events.length → rho.cutTime a ≤ rho.cutTime b at mono
  have back : ∀ {k}, k ≤ i + 1 → HonestCut rho v k := fun hk =>
    ⟨hk.trans hf.1.1, fun hx => hf.1.2 (rho.faultyAt_mono (mono _ _ hk hf.1.1) hx)⟩
  intro H hH
  obtain ⟨H₀, h, hp⟩ := tables_after_final hM
    ((grows v j₀ i hi (back (Nat.le_succ i))).trans (R.extends_ v i c b hf))
    (R.accepted v j₀ (back (by omega))) H hH
  exact (h₀ v (back (by omega)) H₀ h).trans hp

omit [DecidableEq V] in
/-- The weight of a set, in a table of exits, is the number of its members that have not exited. -/
theorem weightIn_exits [DecidableEq V] (H : List Tx)
    (h : ∀ x ∈ H, ∃ o : Fin (Fintype.card V), x = exitTx o) (Y : Finset V) :
    weightIn rho H Y = (Y.filter fun v => exitTx (rho.ownKey v) ∉ H).card := by
  unfold weightIn mass
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine (weightsOf_exits H h (rho.ownKey v)).trans ?_
  split_ifs <;> rfl

/-- **A mass exit costs nothing**: if only members of `X` ever exit, only they are ever faulty, and
nobody is before cut `j₀`, at which every honest node has finalized the exits of all of `X` with
all tables applying them, then the faulty stay below any positive fraction of every table in use. -/
theorem faultsBelow_of_exits (hβ : 0 < K.params.β)
    (hv : rho.ExecutionValid) (hM : M.Forward) (R : FinalFacts K M N rho)
    (grows : ∀ v i j, i ≤ j → HonestCut rho v j →
      finalChain (nodeAt N rho v i) <+: finalChain (nodeAt N rho v j)) {X : Finset V}
    (hX : X ≠ Finset.univ) (faulty : ∀ t, rho.faultyAt t ⊆ X) {j₀ : Nat}
    (early : ∀ i < j₀, i < rho.events.length → rho.faultyAt (rho.cutTime (i + 1)) = ∅)
    (only : ∀ v i c, HonestCut rho v i → Accepted (nodeAt N rho v i) c → ∀ x ∈ requests c,
      ∃ u ∈ X, x = exitTx (rho.ownKey u)) {P : List Tx}
    (hP : ∀ u ∈ X, exitTx (rho.ownKey u) ∈ P)
    (h₀ : ∀ v, HonestCut rho v j₀ → ∀ H ∈ tablesOf M N (finalChain (nodeAt N rho v j₀)),
      P <+: H) : FaultsBelow K M N rho := by
  intro v i c b hf H hH
  have hH' : ∀ x ∈ H, ∃ u ∈ X, x = exitTx (rho.ownKey u) := fun x hx =>
    only v (i + 1) _ hf.1 hf.2.1 x (requests_append (mem_requests_of_table hH hx))
  have hw := weightIn_exits (rho := rho) H fun x hx =>
    let ⟨u, _, e⟩ := hH' x hx; ⟨_, e⟩
  obtain ⟨w, hw'⟩ : ∃ w, w ∉ X := by
    by_contra h
    push Not at h
    exact hX (Finset.eq_univ_of_forall h)
  have pos : 0 < weightIn rho H Finset.univ := by
    rw [hw]
    refine Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => ?_⟩⟩
    obtain ⟨u, hu, e⟩ := hH' _ h
    exact hw' (by rwa [rho.key.symm.injective (exitTx_injective e)])
  refine ⟨pos, ?_⟩
  have zero : weightIn rho H (rho.faultyAt (rho.cutTime (i + 1))) = 0 := by
    rw [hw, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu
    rcases lt_or_ge i j₀ with hi | hi
    · rw [early i hi hf.1.1] at hu; cases hu
    · exact not_not.2 ((applied_after hv hM R grows h₀ hi hf H hH).subset (hP u (faulty _ hu)))
  rw [zero, Nat.cast_zero]
  exact mul_pos hβ (by exact_mod_cast pos)

end Run
end Consensus.Goldilocks.TableRule
end
