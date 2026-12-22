module
public import ConsensusLean.Lemmas.Model.Canonical.Unforgeable
public import ConsensusLean.Lemmas.Model.View

public section

/-! # Provenance is an authorized signer

On every run, every signed object inside anything a node has seen or releases is signed by a key
selected for its role. Accepted arrivals satisfy this (`Run.credentials`); the engine signs a node's
own candidates only with its own key in a role that selects it, and releases a candidate only if
everything it carries was already seen. So nodes accept whatever honest nodes release, which the
canonical runs use. -/

namespace Consensus.Model

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
    {E : Env V}

namespace Run
variable (rho : Run F E)

omit [DecidableEq V] in
/-- A tick keeps `seen` authorized and releases only authorized objects. -/
private theorem tick_authorized (nd : Node (protoOf F E)) (v : V) (t : Time)
    (hs : ∀ o ∈ nd.seen, rho.Authorized o) :
    (∀ o ∈ (rho.tick nd v t).1.seen, rho.Authorized o) ∧
      (∀ o ∈ (rho.tick nd v t).2, rho.Authorized o) := by
  simp only [authorized_iff] at hs ⊢
  have hr : ∀ o ∈ (rho.tick nd v t).2, ∀ k r, o.auth = .signed k r → k ∈ rho.sel r :=
    fun o ho k r ha => rho.tick_selected nd v t ho ha
  obtain ⟨cs, -, h2, h1⟩ := rho.tick_flat nd v t
  rw [h2] at hr ⊢
  rw [h1]
  exact releaseAll_preserves rho.hash _
    (fun d => ∀ k r, d.auth = .signed k r → k ∈ rho.sel r) _ _ hs hr

omit [DecidableEq V] in
/-- A delivery of an authorized object keeps `seen` authorized and releases
only authorized objects. -/
private theorem deliver_authorized (nd : Node (protoOf F E)) (v : V) (p : (protoOf F E).Object)
    (t : Time) (hs : ∀ o ∈ nd.seen, rho.Authorized o) (hp : rho.Authorized p) :
    (∀ o ∈ (rho.deliver nd v p t).1.seen, rho.Authorized o) ∧
      (∀ o ∈ (rho.deliver nd v p t).2, rho.Authorized o) := by
  simp only [authorized_iff] at hs hp ⊢
  have hr : ∀ o ∈ (rho.deliver nd v p t).2, ∀ k r, o.auth = .signed k r → k ∈ rho.sel r :=
    fun o ho k r ha => rho.deliver_selected nd v p t ho ha
  have hs' : ∀ o ∈ nd.seen ++ [p], ∀ d, Obj.Contains o d → ∀ k r, d.auth = .signed k r →
      k ∈ rho.sel r := by
    intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact hs o ho
    · rw [List.mem_singleton.mp ho]; exact hp
  obtain ⟨cs, -, h2, h1⟩ := rho.deliver_flat nd v p t
  rw [h2] at hr ⊢
  rw [h1]
  exact releaseAll_preserves rho.hash _
    (fun d => ∀ k r, d.auth = .signed k r → k ∈ rho.sel r) _ _ hs' hr

/-- Everything every node has seen at a cut is authorized. -/
private theorem seen_authorized (i : Nat) :
    ∀ v, ∀ o ∈ (rho.stateBefore i v).seen, rho.Authorized o := by
  induction i with
  | zero => intro v o ho; simp [stateBefore, initWorld] at ho
  | succ k old =>
    cases he : rho.events[k]? with
    | none =>
      have hworld : rho.stateBefore (k + 1) = rho.stateBefore k := by
        simp [stateBefore, List.take_add_one, he]
      rw [hworld]
      exact old
    | some e =>
      rw [rho.stateBefore_succ he]
      intro w o ho
      cases e with
      | tick v t =>
        by_cases hw : w = v
        · subst w; exact (rho.tick_authorized _ v t (old v)).1 o (by simpa [step] using ho)
        · exact old w o (by simpa [step, hw] using ho)
      | restart v t =>
        by_cases hw : w = v
        · subst w; exact old v o (by simpa [step] using ho)
        · exact old w o (by simpa [step, hw] using ho)
      | deliver v p t =>
        by_cases hw : w = v
        · subst w
          exact (rho.deliver_authorized _ v p t (old v) (rho.authorized_of_delivered he)).1 o
            (by simpa [step] using ho)
        · exact old w o (by simpa [step, hw] using ho)

/-- Everything a run releases is authorized, so nodes accept it. -/
theorem releasesAt_authorized (i : Nat) :
    ∀ o ∈ rho.releasesAt i, rho.Authorized o := by
  cases he : rho.events[i]? with
  | none => simp [releasesAt, he]
  | some e =>
    cases e with
    | tick v t =>
      simp only [releasesAt, he]
      exact (rho.tick_authorized _ v t (rho.seen_authorized i v)).2
    | deliver v p t =>
      simp only [releasesAt, he]
      exact (rho.deliver_authorized _ v p t (rho.seen_authorized i v)
        (rho.authorized_of_delivered he)).2
    | restart v t => simp [releasesAt, he]

/-- **Every signed object inside anything an honest node observed is signed by a key selected for
its role**, on every run. -/
theorem selected_of_observed {o : (protoOf F E).Object} (ho : o ∈ rho.Observed)
    {o' : (protoOf F E).Object} (hc : Obj.Contains o o') {k : Fin (Fintype.card V)}
    {r : (protoOf F E).Role} (ha : o'.auth = .signed k r) : k ∈ rho.sel r := by
  obtain ⟨v, i, -, -, hov⟩ := ho
  obtain ⟨o₀, h₀, hc₀⟩ := (mem_closure_iff _ _).mp hov
  exact rho.authorized_iff.mp (rho.seen_authorized i v o₀ h₀) o' (hc₀.trans hc) k r ha

omit [DecidableEq V] in
/-- A node has proofs for a role exactly when its own key is selected for it. -/
theorem membership_own_isSome (v : V) (r : (protoOf F E).Role) :
    ((rho.membership v).own r).isSome = decide (rho.ownKey v ∈ rho.sel r) := by
  by_cases h : rho.ownKey v ∈ rho.sel r <;> simp [membership, h]

omit [DecidableEq V] in
/-- A selected node's own proofs are the run's. -/
theorem membership_own_eq {v : V} {r : (protoOf F E).Role} (h : rho.ownKey v ∈ rho.sel r) :
    (rho.membership v).own r = some (rho.proof r (rho.ownKey v)) := by
  simp [membership, h]

omit [DecidableEq V] in
/-- An own proof is the run's, and the node is selected. -/
theorem membership_own_eq_some {v : V} {r : (protoOf F E).Role} {f : (protoOf F E).Body → Nat}
    (h : (rho.membership v).own r = some f) :
    rho.ownKey v ∈ rho.sel r ∧ f = rho.proof r (rho.ownKey v) := by
  by_cases hs : rho.ownKey v ∈ rho.sel r
  · rw [rho.membership_own_eq hs] at h; exact ⟨hs, (Option.some.inj h).symm⟩
  · simp [membership, hs] at h

omit [DecidableEq V] in
/-- A node's check accepts exactly the proof of a selected key. -/
theorem membership_check_iff (v : V) (k : Fin (Fintype.card V)) (r : (protoOf F E).Role)
    (b : (protoOf F E).Body) (z : Nat) :
    (rho.membership v).check k r b z = true ↔ k ∈ rho.sel r ∧ z = rho.proof r k b := by
  simp [membership]

end Run
end Consensus.Model
end
