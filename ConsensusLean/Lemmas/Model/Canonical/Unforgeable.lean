module
public import ConsensusLean.Lemmas.Model.Canonical.Events
public import ConsensusLean.Lemmas.Model.Candidates
public import ConsensusLean.Lemmas.Model.View

public section

/-! A general engine invariant: causal receipt of released roots implies
unforgeability of every nested authentication. The seen filter makes this
independent of all protocol state transitions, including restart and restore. -/

namespace Consensus.Model

/-- The seen filter preserves any predicate on all structural descendants,
provided the roots of the objects actually released satisfy it. -/
theorem releaseAll_preserves {pub : Public} {Out : Type} {P : Protocol pub Out}
    (hash : P.Item → Nat) (k : Key pub) (Q : P.Object → Prop) (nd : Node P) (cs : List P.Object)
    (hs : ∀ o ∈ nd.seen, ∀ d, Obj.Contains o d → Q d)
    (hr : ∀ o ∈ (releaseAll P hash k nd cs).2, Q o) :
    (∀ o ∈ (releaseAll P hash k nd cs).1.seen, ∀ d, Obj.Contains o d → Q d) ∧
    (∀ o ∈ (releaseAll P hash k nd cs).2, ∀ d, Obj.Contains o d → Q d) := by
  induction cs generalizing nd with
  | nil => exact ⟨hs, by simp [releaseAll]⟩
  | cons c cs ih =>
    unfold releaseAll at hr ⊢
    split at hr
    next hf =>
      simp only [hf, ↓reduceIte]
      have hc : ∀ d, Obj.Contains c d → Q d := by
        intro d hd
        rcases hd.cases with rfl | ⟨_, hm, hc⟩
        · exact hr d List.mem_cons_self
        · have hm' := List.all_eq_true.mp
            hf _ hm
          have hmem : _ ∈ closure nd.seen := of_decide_eq_true hm'
          obtain ⟨o, ho, hoc⟩ := (mem_closure_iff _ _).mp hmem
          exact hs o ho d (hoc.trans hc)
      have hs' : ∀ o ∈ (nd.seen ++ [c]), ∀ d, Obj.Contains o d → Q d := by
        intro o ho
        rcases List.mem_append.mp ho with ho | ho
        · exact hs o ho
        · rcases List.mem_singleton.mp ho with rfl
          exact hc
      have hrec := ih ⟨P.recordOwn nd.st c (digests hash c), nd.seen ++ [c]⟩ hs'
        (fun o ho => hr o (List.mem_cons_of_mem c ho))
      refine ⟨hrec.1, ?_⟩
      intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · exact hc
      · exact hrec.2 o ho
    next hf =>
      simp only [hf]
      exact ih nd hs hr

variable {V : Type} [Fintype V] [DecidableEq V] {O : OutputSchema} {F : ProtocolFamily O}
    {E : Env V}
namespace Run
variable (rho : Run F E)

/-- Root receipts are causal. The engine's seen filter strengthens this to
causality for every carried authentication. -/
def Causal : Prop :=
  ∀ i w o t, rho.events[i]? = some (.deliver w o t) →
    ∃ j v t', j < i ∧ rho.SendsAt v j t' ∧ o ∈ rho.releasesAt j

/-- Causality restricts to an event prefix. -/
theorem causal_prefix (xs ys : List (Event V (protoOf F E).Object))
    (hc : (rho.withEvents (xs ++ ys)).Causal) : (rho.withEvents xs).Causal := by
  unfold Causal SendsAt at hc
  rw [withEvents_events_append] at hc
  intro i v o t hi
  have hil : i < (rho.withEvents xs).events.length := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨j, w, s, hj, hs, hr⟩ := hc i v o t
    ((List.getElem?_append_left hil).trans hi)
  refine ⟨j, w, s, hj, ?_, ?_⟩
  · rcases hs with hs | ⟨q, hs⟩
    · exact Or.inl ((List.getElem?_append_left (lt_trans hj hil)).symm.trans hs)
    · exact Or.inr ⟨q, (List.getElem?_append_left (lt_trans hj hil)).symm.trans hs⟩
  · have he := rho.releasesAt_append xs ys (lt_trans hj hil)
    rwa [he] at hr

def SignedBefore (i : Nat) (o : (protoOf F E).Object) : Prop :=
  ∀ u, rho.signerOf o = some u →
    ∃ j t, j < i ∧ rho.SendsAt u j t ∧ o ∈ rho.releasesAt j

def SafeBefore (i : Nat) (o : (protoOf F E).Object) : Prop :=
  ∀ d, Obj.Contains o d → rho.SignedBefore i d

/-- Provenance restricted to a specified set of signers. -/
def SignedBeforeOn (H : V → Prop) (i : Nat) (o : (protoOf F E).Object) : Prop :=
  ∀ u, rho.signerOf o = some u → H u →
    ∃ j t, j < i ∧ rho.SendsAt u j t ∧ o ∈ rho.releasesAt j

def SafeBeforeOn (H : V → Prop) (i : Nat) (o : (protoOf F E).Object) : Prop :=
  ∀ d, Obj.Contains o d → rho.SignedBeforeOn H i d

theorem safeBeforeOn_iff {H : V → Prop} {i : Nat} {o : (protoOf F E).Object} :
    rho.SafeBeforeOn H i o ↔ ∀ d, Obj.Contains o d → ∀ u,
      rho.signerOf d = some u → H u →
        ∃ j t, j < i ∧ rho.SendsAt u j t ∧ d ∈ rho.releasesAt j := Iff.rfl

private theorem signedBeforeOn_mono {H : V → Prop} {i j : Nat} (hij : i ≤ j)
    {o : (protoOf F E).Object} (h : rho.SignedBeforeOn H i o) :
    rho.SignedBeforeOn H j o := by
  intro u hs hu
  obtain ⟨k, t, hk, he, ho⟩ := h u hs hu
  exact ⟨k, t, lt_of_lt_of_le hk hij, he, ho⟩

theorem safeBeforeOn_mono {H : V → Prop} {i j : Nat} (hij : i ≤ j)
    {o : (protoOf F E).Object} (h : rho.SafeBeforeOn H i o) :
    rho.SafeBeforeOn H j o := fun d hd => rho.signedBeforeOn_mono hij (h d hd)

theorem tick_safeOn {H : V → Prop} {i : Nat} {v : V} {t : Time}
    (hi : rho.events[i]? = some (.tick v t))
    (hs : ∀ o ∈ (rho.stateBefore i v).seen, rho.SafeBeforeOn H i o) :
    ∀ o ∈ (rho.tick (rho.stateBefore i v) v t).1.seen,
      rho.SafeBeforeOn H (i + 1) o := by
  have hr : ∀ o ∈ (rho.tick (rho.stateBefore i v) v t).2,
      rho.SignedBeforeOn H (i + 1) o := by
    intro o ho u hsigner _
    rcases rho.tick_signerOf _ v t ho with hn | hv
    · rw [hn] at hsigner; cases hsigner
    · have huv : u = v := Option.some.inj (hsigner.symm.trans hv)
      subst u
      exact ⟨i, t, Nat.lt_succ_self i, Or.inl hi, by simpa only [releasesAt, hi] using ho⟩
  obtain ⟨cs, -, h2, h1⟩ := rho.tick_flat (rho.stateBefore i v) v t
  rw [h2] at hr
  rw [h1]
  exact (releaseAll_preserves rho.hash _ (rho.SignedBeforeOn H (i + 1)) _ _
    (fun o ho d hd => rho.signedBeforeOn_mono (Nat.le_succ i) (hs o ho d hd)) hr).1

theorem deliver_safeOn {H : V → Prop} {i : Nat} {v : V}
    {p : (protoOf F E).Object} {t : Time}
    (hi : rho.events[i]? = some (.deliver v p t))
    (hs : ∀ o ∈ (rho.stateBefore i v).seen, rho.SafeBeforeOn H i o)
    (hp : rho.SafeBeforeOn H i p) :
    ∀ o ∈ (rho.deliver (rho.stateBefore i v) v p t).1.seen,
      rho.SafeBeforeOn H (i + 1) o := by
  have hr : ∀ o ∈ (rho.deliver (rho.stateBefore i v) v p t).2,
      rho.SignedBeforeOn H (i + 1) o := by
    intro o ho u hsigner _
    rcases rho.deliver_signerOf _ v p t ho with hn | hv
    · rw [hn] at hsigner; cases hsigner
    · have huv : u = v := Option.some.inj (hsigner.symm.trans hv)
      subst u
      exact ⟨i, t, Nat.lt_succ_self i, Or.inr ⟨p, hi⟩,
        by simpa only [releasesAt, hi] using ho⟩
  have hs' : ∀ o ∈ (rho.stateBefore i v).seen ++ [p], rho.SafeBeforeOn H i o := by
    intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact hs o ho
    · rw [List.mem_singleton.mp ho]; exact hp
  obtain ⟨cs, -, h2, h1⟩ := rho.deliver_flat (rho.stateBefore i v) v p t
  rw [h2] at hr
  rw [h1]
  exact (releaseAll_preserves rho.hash _ (rho.SignedBeforeOn H (i + 1)) _ _
    (fun o ho d hd => rho.signedBeforeOn_mono (Nat.le_succ i) (hs' o ho d hd)) hr).1

variable {rho} in
theorem causal_iff : rho.Causal ↔ ∀ i w o t, rho.events[i]? = some (.deliver w o t) →
    ∃ j v t', j < i ∧ rho.SendsAt v j t' ∧ o ∈ rho.releasesAt j := Iff.rfl

variable {rho} in
theorem signedBefore_iff {i : Nat} {o : (protoOf F E).Object} : rho.SignedBefore i o ↔
    ∀ u, rho.signerOf o = some u →
      ∃ j t, j < i ∧ rho.SendsAt u j t ∧ o ∈ rho.releasesAt j := Iff.rfl

variable {rho} in
theorem safeBefore_iff {i : Nat} {o : (protoOf F E).Object} :
    rho.SafeBefore i o ↔ ∀ d, Obj.Contains o d → rho.SignedBefore i d := Iff.rfl

private theorem signedBefore_mono {i j : Nat} (hij : i ≤ j) {o : (protoOf F E).Object}
    (h : rho.SignedBefore i o) : rho.SignedBefore j o := by
  intro u hh
  obtain ⟨k, t, hk, he, ho⟩ := h u hh
  exact ⟨k, t, lt_of_lt_of_le hk hij, he, ho⟩

private theorem safeBefore_mono {i j : Nat} (hij : i ≤ j) {o : (protoOf F E).Object}
    (h : rho.SafeBefore i o) : rho.SafeBefore j o :=
  fun d hd => rho.signedBefore_mono hij (h d hd)

private theorem tick_safe {i : Nat} {v : V} {t : Time}
    (hi : rho.events[i]? = some (.tick v t))
    (hs : ∀ o ∈ (rho.stateBefore i v).seen, rho.SafeBefore i o) :
    (∀ o ∈ (rho.tick (rho.stateBefore i v) v t).1.seen, rho.SafeBefore (i + 1) o) ∧
    (∀ o ∈ rho.releasesAt i, rho.SafeBefore (i + 1) o) := by
  have hr : ∀ o ∈ (rho.tick (rho.stateBefore i v) v t).2,
      rho.SignedBefore (i + 1) o := by
    intro o ho u hsigner
    rcases rho.tick_signerOf _ v t ho with hn | hv
    · rw [hn] at hsigner; cases hsigner
    · have huv : u = v := Option.some.inj (hsigner.symm.trans hv)
      subst u
      exact ⟨i, t, Nat.lt_succ_self i, Or.inl hi, by simpa only [releasesAt, hi] using ho⟩
  change _ ∧ ∀ o ∈ rho.releasesAt i, _
  simp only [releasesAt, hi]
  obtain ⟨cs, -, h2, h1⟩ := rho.tick_flat (rho.stateBefore i v) v t
  rw [h2] at hr ⊢
  rw [h1]
  exact releaseAll_preserves rho.hash _ (rho.SignedBefore (i + 1)) _ _
    (fun o ho d hd => rho.signedBefore_mono (Nat.le_succ i) (hs o ho d hd)) hr

/-- A delivery of an object safe before it keeps `seen` safe and releases only
safe objects: the twin of `tick_safe`, from the processed `seen ++ [p]`. -/
private theorem deliver_safe {i : Nat} {v : V} {p : (protoOf F E).Object} {t : Time}
    (hi : rho.events[i]? = some (.deliver v p t))
    (hs : ∀ o ∈ (rho.stateBefore i v).seen, rho.SafeBefore i o) (hp : rho.SafeBefore i p) :
    (∀ o ∈ (rho.deliver (rho.stateBefore i v) v p t).1.seen, rho.SafeBefore (i + 1) o) ∧
    (∀ o ∈ rho.releasesAt i, rho.SafeBefore (i + 1) o) := by
  have hr : ∀ o ∈ (rho.deliver (rho.stateBefore i v) v p t).2,
      rho.SignedBefore (i + 1) o := by
    intro o ho u hsigner
    rcases rho.deliver_signerOf _ v p t ho with hn | hv
    · rw [hn] at hsigner; cases hsigner
    · have huv : u = v := Option.some.inj (hsigner.symm.trans hv)
      subst u
      exact ⟨i, t, Nat.lt_succ_self i, Or.inr ⟨p, hi⟩, by simpa only [releasesAt, hi] using ho⟩
  have hs' : ∀ o ∈ (rho.stateBefore i v).seen ++ [p], rho.SafeBefore i o := by
    intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact hs o ho
    · rw [List.mem_singleton.mp ho]; exact hp
  change _ ∧ ∀ o ∈ rho.releasesAt i, _
  simp only [releasesAt, hi]
  obtain ⟨cs, -, h2, h1⟩ := rho.deliver_flat (rho.stateBefore i v) v p t
  rw [h2] at hr ⊢
  rw [h1]
  exact releaseAll_preserves rho.hash _ (rho.SignedBefore (i + 1)) _ _
    (fun o ho d hd => rho.signedBefore_mono (Nat.le_succ i) (hs' o ho d hd)) hr

/-- Causal delivery preserves genuine provenance for every signer. -/
theorem causal_safe (hc : rho.Causal) :
    ∀ i, (∀ v o, o ∈ (rho.stateBefore i v).seen → rho.SafeBefore i o) ∧
      (∀ o ∈ rho.releasesAt i, rho.SafeBefore (i + 1) o) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have hseen : ∀ v o, o ∈ (rho.stateBefore i v).seen → rho.SafeBefore i o := by
        cases i with
        | zero => simp [stateBefore, initWorld]
        | succ k =>
          have old := (ih k (Nat.lt_succ_self k)).1
          cases he : rho.events[k]? with
          | none =>
            have hworld : rho.stateBefore (k + 1) = rho.stateBefore k := by
              simp [stateBefore, List.take_add_one, he]
            rw [hworld]
            exact fun v o ho => rho.safeBefore_mono (Nat.le_succ k) (old v o ho)
          | some e =>
            rw [rho.stateBefore_succ he]
            cases e with
            | tick v t =>
              have hsafe := (rho.tick_safe he (old v)).1
              intro w o ho
              by_cases hw : w = v
              · subst w; exact hsafe o (by simpa [step] using ho)
              · exact rho.safeBefore_mono (Nat.le_succ k) (old w o (by simpa [step, hw] using ho))
            | restart v t =>
              intro w o ho
              by_cases hw : w = v
              · subst w
                exact rho.safeBefore_mono (Nat.le_succ k) (old v o (by simpa [step] using ho))
              · exact rho.safeBefore_mono (Nat.le_succ k) (old w o (by simpa [step, hw] using ho))
            | deliver v p t =>
              obtain ⟨j, u, t', hj, hjt, hp⟩ := hc k v p t he
              have hsafe := (rho.deliver_safe he (old v)
                (rho.safeBefore_mono (by omega) ((ih j (by omega)).2 p hp))).1
              intro w o ho
              by_cases hw : w = v
              · subst w; exact hsafe o (by simpa [step] using ho)
              · exact rho.safeBefore_mono (Nat.le_succ k) (old w o (by simpa [step, hw] using ho))
      refine ⟨hseen, ?_⟩
      cases he : rho.events[i]? with
      | none => simp [releasesAt, he]
      | some e =>
        cases e with
        | tick v t => exact (rho.tick_safe he (hseen v)).2
        | deliver v p t =>
          obtain ⟨j, u, t', hj, hjt, hp⟩ := hc i v p t he
          exact (rho.deliver_safe he (hseen v)
            (rho.safeBefore_mono (by omega) ((ih j hj).2 p hp))).2
        | restart v t => simp [releasesAt, he]
/-- Causal delivery of roots is enough for full structural unforgeability. -/
theorem unforgeable_of_causal (hc : rho.Causal) : rho.Unforgeable := by
  rw [unforgeable_iff]
  intro i w o t hi d hd u hh _
  obtain ⟨j, v, t', hj, he, ho⟩ := hc i w o t hi
  have hs := (rho.causal_safe hc j).2 o ho d hd u hh
  obtain ⟨k, t'', hk, hkt, hko⟩ := hs
  exact ⟨k, t'', by omega, hkt, hko⟩

/-- A released object comes from the releasing event `i`, from node
`rho.stateBefore i u`. At a tick: a signed duty candidate at a state the tick
reaches from its post-clock state, whose mempool is the node's mempool at the
tick, or gossip at the state after the tick's duties. At a delivery of `p`: a
signed delivery-duty candidate at a state the delivery reaches from the
processed state, or gossip at the state after the delivery duties. -/
theorem releases_provenance {u : V} {o : (protoOf F E).Object} {τ : Time}
    (h : rho.releases u o τ) :
    (∃ i, rho.events[i]? = some (.tick u τ) ∧
      (rho.DutyCandidate
          ((protoOf F E).clock (rho.stateBefore i u).st τ (mempool rho.inbox u τ)) u τ o ∨
        o ∈ gossipCandidates (protoOf F E)
          (rho.runDuties u
            ⟨(protoOf F E).clock (rho.stateBefore i u).st τ (mempool rho.inbox u τ),
              (rho.stateBefore i u).seen⟩ ((protoOf F E).duties τ)).1.st τ)) ∨
    ∃ i p, rho.events[i]? = some (.deliver u p τ) ∧
      (rho.DeliverCandidate
          ((protoOf F E).process (rho.stateBefore i u).st p (digests rho.hash p)) u τ o ∨
        o ∈ gossipCandidates (protoOf F E)
          (rho.runDuties u
            ⟨(protoOf F E).process (rho.stateBefore i u).st p (digests rho.hash p),
              (rho.stateBefore i u).seen ++ [p]⟩ ((protoOf F E).deliverDuties τ)).1.st τ) := by
  obtain ⟨i, hi | ⟨p, hi⟩, ho⟩ := h
  · simp only [releasesAt, hi] at ho
    obtain ⟨cs, hcs, h2, -⟩ := rho.tick_flat (rho.stateBefore i u) u τ
    rw [h2] at ho
    exact Or.inl ⟨i, hi, hcs o (releaseAll_subset _ _ _ _ o ho)⟩
  · simp only [releasesAt, hi] at ho
    obtain ⟨cs, hcs, h2, -⟩ := rho.deliver_flat (rho.stateBefore i u) u p τ
    rw [h2] at ho
    exact Or.inr ⟨i, p, hi, hcs o (releaseAll_subset _ _ _ _ o ho)⟩

end Run
end Consensus.Model
end
