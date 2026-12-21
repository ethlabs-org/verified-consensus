module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.TimedEngine
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Simulation.Engine
public import ConsensusLean.Instances.Goldilocks.Lemmas.Dynasty.Store.Frame

public section
namespace Consensus.Goldilocks.Dynasty.Simulation

variable {P : Params} {A : NodeAC P} {R : Registry P.n}

/-- Pool writes and durable-record writes cannot move the AC frame. This
requires no stock-store reachability assumption. -/
theorem cutPost_frame_eq (encode : A.Payload → Nat) (self : Fin P.n) (t : Time)
    (st : NodeState A R) (c : Cut A)
    (hc : ∀ b, c ≠ .fg (.block b true)) :
    (Node.cutPost encode self t st c).fg.toStore.toFrame = st.fg.toStore.toFrame := by
  cases c with
  | ac l => rw [Node.cutPost_ac]
  | fg l =>
    rw [Node.cutPost_fg_store]
    cases l with
    | block b accepted =>
      cases accepted with
      | false => rfl
      | true => exact (hc b rfl).elim
    | attestation a =>
      obtain ⟨atts, he⟩ := Goldilocks.Store.onAttestation_eq st.fg.toStore a
      change (st.fg.toStore.onAttestation a).toFrame = st.fg.toStore.toFrame
      rw [he]
      rfl
    | attest b signed => rfl

theorem cutPost_reachable (encode : A.Payload → Nat) (acp₀ : A.Payload)
    (self : Fin P.n) (t : Time) (st : NodeState A R) (c : Cut A)
    (h : Store.Reachable encode acp₀ st.fg) :
    Store.Reachable encode acp₀ (Node.cutPost encode self t st c).fg := by
  cases c with
  | ac l => rwa [Node.cutPost_ac]
  | fg l =>
    rw [Node.cutPost_fg_store]
    cases l with
    | block b accepted =>
      cases accepted with
      | false => exact h
      | true =>
        change Store.Reachable encode acp₀ ((st.fg.onBlock encode b).getD st.fg)
        cases he : st.fg.onBlock encode b with
        | none => exact h
        | some next => exact h.tail (Or.inl ⟨b, he⟩)
    | attestation a => exact h.tail (Or.inr ⟨a, rfl⟩)
    | attest b signed => exact h

theorem foldl_cutPost_reachable (encode : A.Payload → Nat) (acp₀ : A.Payload)
    (self : Fin P.n) (st : NodeState A R) (cs : List (Time × Cut A))
    (h : Store.Reachable encode acp₀ st.fg) :
    Store.Reachable encode acp₀
      (cs.foldl (fun s tc => Node.cutPost encode self tc.1 s tc.2) st).fg := by
  induction cs generalizing st with
  | nil => exact h
  | cons tc cs ih => exact ih _ (cutPost_reachable encode acp₀ self tc.1 st tc.2 h)

variable {V : Type} [Fintype V] [DecidableEq V] {E : Env V}
  (S : Goldilocks.AsChainShape.Setup) (epochOf : Nat → Nat)
  (rho : Model.Run (dynastyFamily S epochOf) E)
  (hn : 1 ≤ Fintype.card V)

theorem timedMicroState_reachable (v : V) (i k : Nat) :
    Store.Reachable AsChainShape.encodeAC
      (goldilocksNode (S.params (Model.pubOf E) hn)).genesisPayload
      (timedMicroState S epochOf rho hn v i k).fg := by
  rw [timedMicroState_eq, timedNativeState_eq]
  exact foldl_cutPost_reachable AsChainShape.encodeAC _ (rho.ownKey v)
    (stateAt S epochOf rho hn v i).node _ (engine_reachable S epochOf rho hn v i)

theorem timedMicroState_frame_ok (v : V) (i k : Nat) :
    FrameOK (timedMicroState S epochOf rho hn v i k).fg.toStore.toFrame :=
  Store.frame_ok (timedMicroState_reachable S epochOf rho hn v i k)

theorem timedMicroState_frame_eq (v : V) (i k : Nat) (t : Time)
    (c : Cut (goldilocksNode (S.params (Model.pubOf E) hn)))
    (hc : (timedCutsAt S epochOf rho hn v i)[k]? = some (t, c))
    (hb : ∀ b, c ≠ .fg (.block b true)) :
    (timedMicroState S epochOf rho hn v i (k + 1)).fg.toStore.toFrame =
      (timedMicroState S epochOf rho hn v i k).fg.toStore.toFrame := by
  rw [timedMicroState_succ S epochOf rho hn v i k hc]
  exact cutPost_frame_eq _ _ _ _ _ hb

/-- A successful native FG acceptance changes the AC frame by the dynasty
store's frame step, independently of any stock execution simulation. -/
theorem timedMicroState_accept_frame_step (v : V) (i k : Nat)
    (t : Time) (b : (goldilocksNode (S.params (Model.pubOf E) hn)).Blk)
    (hc : (timedCutsAt S epochOf rho hn v i)[k]? = some (t, .fg (.block b true))) :
    FrameStep (timedMicroState S epochOf rho hn v i k).fg.toStore.toFrame b
      (timedMicroState S epochOf rho hn v i (k + 1)).fg.toStore.toFrame := by
  obtain ⟨fg, ha, _, _⟩ := timedMicroState_accept_next S epochOf rho hn v i k t b hc
  rw [timedMicroState_succ S epochOf rho hn v i k hc, Node.cutPost_fg_store]
  simp only [ha, Option.getD_some]
  exact Store.accept_frame_step (timedMicroState_reachable S epochOf rho hn v i k) ha

end Consensus.Goldilocks.Dynasty.Simulation
end
