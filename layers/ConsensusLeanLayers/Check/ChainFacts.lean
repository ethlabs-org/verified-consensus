module
public import ConsensusLeanLayers.Check.Chain

public section

/-! # The claims of a chain from facts about votes and results

Not part of the design and not measured. The proofs in `Check/Chain` speak of majorities by one
size. Here a slot may be good for any reason, and nothing is said of how nodes count. What is left
are facts that name votes, results, roots and locks only. They are enough for safety, progress and
outages. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Chain
open Run

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-- **What the claims need to know**, if the slots that are `good` are good, and `leads s p Q` says that all voters of slot `s + 1` go along with
the sole proposer `p`. Of the nodes that are awake, `awake` are those that count the slot. -/
structure Facts (r : Run V B) (P : Parts V B) (good : Nat → Prop) (leads : Nat → V → Proposal V B → Prop) (awake : Nat → Set V) : Prop where
  awake_up : ∀ s, awake s ⊆ r.awake s
  onTime : ∀ s, good s → r.OnTime P.toCount s
  /-- What voters voted for so far, a voter had in time. -/
  there : ∀ s, good s → ∀ i ≤ s, ∀ x ∈ r.voters i, ∀ v ∈ r.up s 5, P.root v (4 * s + 5) ≤ r.vote i x → ∃ W ∈ r.has v (4 * s + 3), r.vote i x ≤ W
  someone : ∀ s, r.OnTime P.toCount s → (r.voters s).Nonempty
  /-- One of the voters is behind each result. -/
  voter : ∀ s C, r.OnTime P.toCount s → r.Found s C → ∃ x ∈ r.voters s, C ≤ r.vote s x
  met : ∀ s C D, good s → r.Found s C → r.Found s D → OneChain C D
  fromLock : ∀ v s, P.root v (4 * s + 2) = ⊥ ∨ ∃ u, ∃ t < s, ∃ X ∈ P.holds r u t, P.root v (4 * s + 2) ≤ X
  outputs : ∀ s, ∀ v ∈ awake s, ∃ R, r.Outputs P v s R
  output : ∀ v s R, r.Outputs P v s R → P.root v (4 * s + 6) ≤ R ∧ ∀ C ≤ R, r.Found s C ∨ C ≤ P.root v (4 * s + 6)
  /-- What all voted for is part of each result, or of the root. -/
  result : ∀ s C, r.OnTime P.toCount s → (r.outcome P).AllVoteFor s C → r.Uncontested P (s + 1) C → ∀ v ∈ awake s,
    (∃ R, r.result v s = some R ∧ C ≤ R) ∨ C ≤ P.root v (4 * s + 6)
  /-- What somebody found, or all voted for, is part of each vote of the next slot. -/
  next : ∀ s C, (good s ∧ r.Found s C) ∨ (r.OnTime P.toCount s ∧ (r.outcome P).AllVoteFor s C) → r.Uncontested P (s + 1) C → ∀ v ∈ r.voters (s + 1), r.Ready P v s → C ≤ r.vote (s + 1) v
  bound : ∀ s, ∀ v ∈ r.voters (s + 1), P.root v (4 * s + 5) ≤ r.vote (s + 1) v ∧ ∀ X ∈ r.locks P v (s + 1), X ≤ r.vote (s + 1) v
  exact : ∀ s p Q, good s → r.LocksFollowed P s → leads s p Q → ∀ w ∈ r.voters (s + 1), r.vote (s + 1) w = Q.block

/-- As `Run.Covered`, for nodes that are awake at the vote only. -/
@[expose] def _root_.Consensus.Layers.Chain.Run.CoveredAwake (r : Run V B) (P : Parts V B) (k l : Nat) : Prop := ∀ v m C, Past.Rests (j := m) (fun i _ => r.notes v i) k C →
  ∀ s, m < s → s < m + l → v ∈ r.up s 5 → (∀ i, m < i → i ≤ s → (r.outcome P).AllVoteFor i C) →
    r.Uncontested P (s + 1) C → (∃ X ∈ r.locks P v (s + 1), C ≤ X) ∧ ∃ X ∈ P.vetoes r v s, C ≤ X

namespace Facts
variable {r : Run V B} {P : Parts V B} {good : Nat → Prop} {leads : Nat → V → Proposal V B → Prop} {awake : Nat → Set V} {k life : Nat}

theorem all_one (h : r.Follows P) (F : Facts r P good leads awake) {s} (hs : r.OnTime P.toCount s) {C D} (hC : r.Found s C ∨ (r.outcome P).AllVoteFor s C) (hD : (r.outcome P).AllVoteFor s D) : OneChain C D := by
  rcases hC with hC | hC
  · obtain ⟨x, hx, h1⟩ := F.voter s C hs hC
    exact h.tree _ _ _ h1 (hD x hx)
  · obtain ⟨x, hx⟩ := F.someone s hs
    exact h.tree _ _ _ (hC x hx) (hD x hx)

/-- If the locks lie below votes, every voter is ready. -/
theorem ready (F : Facts r P good leads awake) {t v} (ht : good t) (hv : v ∈ r.up t 5) (hL : ∀ u, ∀ t' ≤ t, ∀ X ∈ P.holds r u t', r.Voted t X) : r.Ready P v t := by
  intro u t' ht' X hX hR
  obtain ⟨i, hi, x, hx, hXx⟩ : ∃ i ≤ t, ∃ x ∈ r.voters i, X ≤ r.vote i x := by
    rcases hL u t' ht' X hX with rfl | h
    · obtain ⟨x, hx⟩ := F.someone t (F.onTime t ht)
      exact ⟨t, le_rfl, x, hx, bot_le⟩
    · exact h
  obtain ⟨W, hW, h1⟩ := F.there t ht i hi x hx v hv (hR.trans hXx)
  exact ⟨W, hW, hXx.trans h1⟩

/-- After a slot on time in which all votes follow the locks, every voter is ready: it has a voted
block, and that is above every lock. -/
theorem ready_on (h : r.Follows P) (F : Facts r P good leads awake) {t v} (ht : r.OnTime P.toCount t) (hv : v ∈ r.up t 5) (hL : r.LocksFollowed P t) : r.Ready P v t := by
  intro u t' ht' X hX hR
  obtain ⟨x, hx⟩ := F.someone t ht
  have h1 := hL u t' ht' X hX x hx
  exact ⟨_, h.stores v _ _ (by omega) (ht.blocks x hx v (h.before t 2 5 (by omega) hv) ((h.climbs v _ _ (by omega)).trans (hR.trans h1))), h1⟩

/-- One slot on, if the locks held so far are followed. -/
theorem step (h : r.Follows P) (F : Facts r P good leads awake) {s X} (hs : good s) (hL : r.LocksFollowed P s) (hX : r.Found s X ∨ (r.outcome P).AllVoteFor s X) : (r.outcome P).AllVoteFor (s + 1) X :=
  fun v hv => F.next s X (hX.imp (⟨hs, ·⟩) (⟨F.onTime s hs, ·⟩)) (fun u t ht M hM => F.all_one h (F.onTime s hs) hX (hL u t (by omega) M hM)) v hv
    (F.ready hs (h.joined s hv) fun u t ht M hM => have ⟨x, hx⟩ := F.someone s (F.onTime s hs); Or.inr ⟨s, le_rfl, x, hx, hL u t ht M hM x hx⟩)

/-- From a good start, whatever is in a result is followed. -/
theorem follow (h : r.Follows P) (F : Facts r P good leads awake) (hl : r.Resting P) :
    ∀ s, (∀ i < s, good i) → ∀ j < s, ∀ {X}, r.Found j X → (r.outcome P).AllVoteFor s X := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro hs j hj X hX
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have IH := ih t (by omega) fun i hi => hs i (by omega)
  refine F.step h (hs t (by omega)) (fun u t' ht' M hM => ?_) ?_
  · rcases hl u t' M (Or.inl hM) with rfl | ⟨i, h1, hM⟩
    · exact fun _ _ => bot_le
    · exact IH i (by omega) hM
  · rcases Nat.lt_or_ge j t with hjt | hjt
    · exact Or.inr (IH j hjt hX)
    · obtain rfl : j = t := by omega
      exact Or.inl hX

theorem bind (h : r.Follows P) (F : Facts r P good leads awake) (hl : r.Resting P) {t : Nat} (hs : ∀ i < t, good i) {v} {t' : Nat} (ht : t' ≤ t) : ∀ X ∈ r.mayBind P v t', (r.outcome P).AllVoteFor t X := by
  intro X hX
  rcases hl v t' X hX with rfl | ⟨i, h1, hM⟩
  · exact fun _ _ => bot_le
  · exact F.follow h hl t hs i (by omega) hM

theorem roots (F : Facts r P good leads awake) {t : Nat} (hL : r.LocksFollowed P t) (v) : (r.outcome P).AllVoteFor t (P.root v (4 * (t + 1) + 2)) := by
  rcases F.fromLock v (t + 1) with h | ⟨u, t', h1, X, hX, h2⟩
  · rw [h]; exact fun _ _ => bot_le
  · exact fun x hx => h2.trans (hL u t' (by omega) X hX x hx)

theorem root_one (h : r.Follows P) (F : Facts r P good leads awake) {s C} (hC : r.Uncontested P s C) (v) : OneChain C (P.root v (4 * s + 2)) := by
  rcases F.fromLock v s with h0 | ⟨u, t, h1, X, hX, h2⟩
  · exact h0 ▸ Or.inr bot_le
  · exact one_down h.tree (hC u t h1 X hX) le_rfl h2

theorem in_output (F : Facts r P good leads awake) {s C v} (hs : r.OnTime P.toCount s) (hC : (r.outcome P).AllVoteFor s C) (hu : r.Uncontested P (s + 1) C) (hv : v ∈ awake s) : ∃ R, r.Outputs P v s R ∧ C ≤ R := by
  rcases F.result s C hs hC hu v hv with ⟨R, hR, h1⟩ | h1
  · exact ⟨R, Or.inl hR, h1⟩
  · obtain ⟨R, hR⟩ := F.outputs s v hv
    exact ⟨R, hR, h1.trans (F.output v s R hR).1⟩

/-- The outcome with these good slots and leaders. -/
abbrev out (r : Run V B) (P : Parts V B) (good : Nat → Prop) (leads : Nat → V → Proposal V B → Prop) (awake : Nat → Set V) : Outcome V B := { r.outcome P with good := good, onlyLeader := leads, awake := awake }

/-- **Safety and progress from a good start.** -/
theorem start (h : r.Follows P) (F : Facts r P good leads awake) (hl : r.Resting P) : (out r P good leads awake).Safe life 0 ∧ (out r P good leads awake).Live life 0 := by
  let Upto := fun s => ∀ i ≤ s, good i
  have up : ∀ {s}, (out r P good leads awake).Settled life 0 s → Upto s := fun hs i hi => hs.1 i (Nat.zero_le i) hi
  have L : ∀ {s}, Upto s → ∀ v, ∀ t ≤ s, ∀ X ∈ r.mayBind P v t, (r.outcome P).AllVoteFor s X := fun hs v t ht => F.bind h hl (fun i hi => hs i hi.le) ht
  have lf : ∀ {s}, Upto s → r.LocksFollowed P s := fun hs u t ht X hX => L hs u t ht X (Or.inl hX)
  have later : ∀ {s X}, Upto s → r.Found s X ∨ (r.outcome P).AllVoteFor s X → ∀ t > s, (∀ i < t, good i) → (r.outcome P).AllVoteFor t X := by
    intro s X hs hX t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => F.step h (hs s le_rfl) (lf hs) hX
    | succ t ht ih => exact fun hg => F.step h (hg t (by omega)) (lf fun i hi => hg i (by omega)) (Or.inr (ih fun i hi => hg i (by omega)))
  have conf : ∀ {t C v}, Upto t → (r.outcome P).AllVoteFor t C → v ∈ awake t → r.Confirms P v t C := fun {t C v} ht hC hv =>
    have hg := F.onTime t (ht t le_rfl)
    ⟨F.in_output hg hC (fun u t' ht' X hX => F.all_one h hg (Or.inr hC) (lf ht u t' (by omega) X hX)) hv,
      fun X hX => F.all_one h hg (Or.inr hC) (L ht v t le_rfl X (Or.inr (Or.inr hX)))⟩
  have on : ∀ {s v C}, Upto s → r.Confirms P v s C → r.Found s C ∨ (r.outcome P).AllVoteFor s C := fun hs ⟨⟨R, hR, hC⟩, _⟩ =>
    ((F.output _ _ R hR).2 _ hC).imp_right fun h1 x hx => (h1.trans (h.climbs _ _ _ (by omega))).trans (F.roots (lf hs) _ x hx)
  have one : ∀ {s C C'}, Upto s → r.Found s C ∨ (r.outcome P).AllVoteFor s C → r.Found s C' ∨ (r.outcome P).AllVoteFor s C' → OneChain C C' := by
    intro s C C' hs hC hC'
    rcases hC' with h2 | h2
    · rcases hC with h1 | h1
      · exact F.met s _ _ (hs s le_rfl) h1 h2
      · exact (F.all_one h (F.onTime s (hs s le_rfl)) (Or.inl h2) h1).symm
    · exact F.all_one h (F.onTime s (hs s le_rfl)) hC h2
  constructor
  · intro s v C hs hC
    refine ⟨fun s' hs' ht => later (up hs) (on (up hs) hC) (s' + 1) (by omega) fun i hi => up ht i (by omega),
      fun s' hs' ht w hw => conf (up ht) (later (up hs) (on (up hs) hC) s' hs' fun i hi => up ht i hi.le) hw, ?_⟩
    have key : ∀ {s s' v v' C C'}, Upto s → Upto s' → s ≤ s' → r.Confirms P v s C → r.Confirms P v' s' C' → OneChain C C' := by
      intro s s' v v' C C' hs hs' hle hC hC'
      refine one hs' ?_ (on hs' hC')
      rcases hle.lt_or_eq with h1 | rfl
      · exact Or.inr (later hs (on hs hC) s' h1 fun i hi => hs' i hi.le)
      · exact on hs hC
    intro s' v' C' hs' hC'
    rcases le_total s s' with hle | hle
    · exact key (up hs) (up hs') hle hC hC'
    · exact (key (up hs') (up hs) hle hC' hC).symm
  · intro s p Q hs ho _ s' hs' hg v hv
    have hs := up hs
    have hall : Upto s' := fun i hi => (Nat.lt_or_ge s i).elim (fun h => hg i h hi) fun h => hs i h
    have h1 : (r.outcome P).AllVoteFor (s + 1) Q.block := fun w hw => (F.exact s p Q (hs s le_rfl) (lf hs) ho w hw).ge
    refine conf hall ?_ hv
    rcases Nat.lt_or_ge (s + 1) s' with h2 | h2
    · exact later (fun i hi => hall i (by omega)) (Or.inr h1) s' h2 fun i hi => hall i hi.le
    · obtain rfl : s' = s + 1 := by omega
      exact h1

/-! ### Outages -/

theorem time (F : Facts r P good leads awake) {m e : Nat} (O : (out r P good leads awake).Outage k life m e) {i : Nat} (h : i ≤ m) : r.OnTime P.toCount i :=
  h.lt_or_eq.elim (fun h => F.onTime i (O.before i h)) fun h => h ▸ O.last

/-- What is confirmed gets all votes from the next slot on, up to an outage. -/
theorem early (h : r.Follows P) (F : Facts r P good leads awake) (hl : r.Resting P) {m s v C} (hg : ∀ i < m, good i) (hC : r.Confirms P v s C) : ∀ i, s < i → i ≤ m → (r.outcome P).AllVoteFor i C := by
  intro i h1 h2
  obtain ⟨⟨R, hR, hCR⟩, -⟩ := hC
  rcases (F.output v s R hR).2 C hCR with h3 | h3
  · exact F.follow h hl i (fun a ha => hg a (by omega)) s h1 h3
  rcases F.fromLock v (s + 1) with h0 | ⟨u, t, ht, X, hX, h4⟩
  · exact fun _ _ => (h3.trans h0.le).trans bot_le
  · exact fun x hx => (h3.trans h4).trans (F.bind h hl (fun a ha => hg a (by omega)) (by omega) X (Or.inl hX) x hx)

/-- Every lock fits what was confirmed before an outage, as long as voters vote for it. -/
theorem fit (h : r.Follows P) (F : Facts r P good leads awake) (hk : life ≤ k) (hS : r.Steady P k) {m e s w : Nat} {C : B} (O : (out r P good leads awake).Outage k life m e) (hsm : s < m)
    (hC : ∀ i, s < i → i ≤ m → (r.outcome P).AllVoteFor i C) (hg : ∀ i, e ≤ i → i < w → good i) (hw : ∀ i, s < i → i < w → (r.outcome P).AllVoteFor i C) :
    ∀ t ≤ w, ∀ x, ∀ X ∈ r.mayBind P x t, OneChain C X := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht x X hX
  have h0 := O.short
  rcases hS x t X hX with rfl | ⟨j, h2, hj, hf⟩
  · exact Or.inr bot_le
  rcases Nat.lt_or_ge s j with hsj | hjs
  · refine hf.one s C (fun i a b => hw i a (by omega)) ?_ fun u t' ht' Y hY => ih t' (by omega) (by omega) u Y (Or.inl hY)
    rcases Nat.lt_or_ge m j with hmj | hjm
    · rcases Nat.lt_or_ge j e with hje | hej
      · exact ⟨m, hsm, hmj.le, by omega, O.last⟩
      · exact ⟨j, hsj, le_rfl, by omega, F.onTime j (hg j hej (by omega))⟩
    · exact ⟨j, hsj, le_rfl, by omega, F.time O hjm⟩
  · exact F.all_one h (F.time O hsm) (Or.inr (hC _ (Nat.lt_succ_self s) hsm)) (F.follow h (Steady.resting hS) (s + 1) (fun i _ => O.before i (by omega)) j (by omega) hj)

/-- Every lock lies below a vote, also through an outage. -/
theorem voted (F : Facts r P good leads awake) (hk : life ≤ k) (hS : r.Steady P k) {m e w : Nat} (O : (out r P good leads awake).Outage k life m e) (hg : ∀ i, e ≤ i → i < w → good i) :
    ∀ t ≤ w, ∀ x, ∀ X ∈ r.mayBind P x t, r.Voted t X := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht x X hX
  have h0 := O.short
  have h9 := O.binds
  rcases hS x t X hX with rfl | ⟨j, h2, _, hf⟩
  · exact Or.inl rfl
  refine voted_mono (hf.voted ?_ fun u t' ht' Y hY => voted_mono (ih t' (by omega) (by omega) u Y (Or.inl hY)) ht') h2.le
  rcases Nat.lt_or_ge m j with hmj | hjm
  · rcases Nat.lt_or_ge j e with hje | hej
    · exact ⟨m, hmj.le, by omega, O.last⟩
    · exact ⟨j, le_rfl, by omega, F.onTime j (hg j hej (by omega))⟩
  · exact ⟨j, le_rfl, by omega, F.time O hjm⟩

theorem core (h : r.Follows P) (F : Facts r P good leads awake) (hk : life ≤ k) (hS : r.Steady P k) (ha : r.CoveredAwake P k life) {m e s : Nat} {C : B} (O : (out r P good leads awake).Outage k life m e)
    (hsm : s + k ≤ m) (before : ∀ i, s < i → i ≤ m → (r.outcome P).AllVoteFor i C) :
    (∀ s' > s, (∀ i, e ≤ i → i < s' → good i) → (r.outcome P).AllVoteFor s' C) ∧ (∀ t, (∀ i, e ≤ i → i < t → good i) → ∀ t' ≤ t, ∀ w, ∀ X ∈ r.mayBind P w t', OneChain C X) ∧
      ∀ w, (∀ i, m < i + k → i ≤ m → w ∈ awake i) → ∀ s, m < s → s < e → w ∈ r.up s 5 → C ≤ P.root w (4 * (s + 1)) ∨ ∃ X ∈ P.vetoes r w s, C ≤ X := by
  have h0 := O.short
  have fit : ∀ t, (∀ i, e ≤ i → i < t → good i) → (∀ i, s < i → i < t → (r.outcome P).AllVoteFor i C) → ∀ t' ≤ t, ∀ x, ∀ X ∈ r.mayBind P x t', OneChain C X :=
    fun t hg hw => F.fit h hk hS O (by omega) before hg hw
  have armed : ∀ w t, (∀ i, m < i + k → i ≤ m → w ∈ awake i) → m < t → t < e → w ∈ r.up t 5 → (∀ i, s < i → i < t + 1 → (r.outcome P).AllVoteFor i C) →
      C ≤ P.root w (4 * (t + 1)) ∨ (∃ X ∈ r.locks P w (t + 1), C ≤ X) ∧ ∃ X ∈ P.vetoes r w t, C ≤ X := by
    intro w t hw h1 h2 hup hall
    have h9 := O.binds
    have res : ∀ i ≤ m, m < i + k → (∃ R, r.result w i = some R ∧ C ≤ R) ∨ C ≤ P.root w (4 * i + 6) := fun i h3 h4 =>
      F.result i C (F.time O h3) (before i (by omega) h3) (fun x t' ht' X hX => fit i (fun i' a b => by omega) (fun i' a b => before i' a (by omega)) t' (by omega) x X (Or.inl hX))
        w (hw i h4 h3)
    by_cases low : C ≤ P.root w (4 * (t + 1))
    · exact Or.inl low
    exact Or.inr (ha w m C ⟨by omega, fun i h3 h4 => (res i h3 h4).resolve_right fun h1 => low (h1.trans (h.climbs w _ _ (by omega)))⟩ t h1 (by omega) hup (fun i a b => hall i (by omega) (by omega))
      fun x t' ht' X hX => fit (t + 1) (fun i a b => by omega) hall t' (by omega) x X (Or.inl hX))
  have all : ∀ s' > s, (∀ i, e ≤ i → i < s' → good i) → (r.outcome P).AllVoteFor s' C := by
    intro s' hs' hg
    induction s' using Nat.strong_induction_on with
    | _ s' ih =>
    rcases Nat.lt_or_ge m s' with hm | hm
    swap; · exact before s' hs' hm
    obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
    have ih' : ∀ i, s < i → i < t + 1 → (r.outcome P).AllVoteFor i C := fun i h1 h2 => ih i h2 h1 fun i' a b => hg i' a (by omega)
    intro w hw
    rcases Nat.lt_or_ge e (t + 1) with he | he
    · have ht := hg t (by omega) (by omega)
      exact F.next t C (Or.inr ⟨F.onTime t ht, ih' t (by omega) (by omega)⟩) (fun x t' ht' X hX => fit (t + 1) hg ih' t' (by omega) x X (Or.inl hX)) w hw
        (F.ready ht (h.joined t hw) fun u t' ht' X hX => voted_mono (F.voted hk hS O (w := t + 1) hg t' (by omega) u X (Or.inl hX)) ht')
    rcases Nat.lt_or_ge m t with hmt | hmt
    swap
    · -- slot `m + 1`: the votes of slot `m` have arrived, and so it needs no lock
      obtain rfl : t = m := by omega
      exact F.next t C (Or.inr ⟨O.last, before t (by omega) le_rfl⟩) (fun x t' ht' X hX => fit (t + 1) hg ih' t' (by omega) x X (Or.inl hX)) w hw
        (F.ready_on h O.last (h.joined t hw) fun u t' ht' X hX => F.bind h (Steady.resting hS) O.before ht' X (Or.inl hX))
    · rcases armed w t (O.stayed (t + 1) (by omega) he w hw) hmt (by omega) (h.joined t hw) ih' with low | ⟨⟨X, hX, hCX⟩, -⟩
      · exact (low.trans (h.climbs w _ _ (by omega))).trans (F.bound t w hw).1
      · exact hCX.trans ((F.bound t w hw).2 X hX)
  exact ⟨all, fun t hg => fit t hg fun i a b => all i a fun i' a' b' => hg i' a' (by omega), fun w hw t h1 h2 hup =>
    (armed w t hw h1 h2 hup fun i a b => all i a fun i' a' b' => by omega).imp_right And.right⟩

/-- **The output survives an outage, and no lock is against it.** -/
theorem outage (h : r.Follows P) (F : Facts r P good leads awake) (hk : life ≤ k) (hS : r.Steady P k) (ha : r.CoveredAwake P k life) : (out r P good leads awake).Survives k life ∧
    ∀ m e v s C, (out r P good leads awake).Outage k life m e → s + k ≤ m → r.Confirms P v s C → ∀ s', (∀ i, e ≤ i → i ≤ s' → good i) → ∀ u, ∀ t ≤ s' + 1, ∀ X ∈ r.mayBind P u t, OneChain C X := by
  refine ⟨fun m e v s C O hsm hC => ?_, fun m e v s C O hsm hC s' hg u t ht =>
    (F.core h hk hS ha O hsm (F.early h (Steady.resting hS) O.before hC)).2.1 (s' + 1) (fun i h1 h2 => hg i h1 (by omega)) t ht u⟩
  obtain ⟨all, fine, armed⟩ := F.core h hk hS ha O hsm (F.early h (Steady.resting hS) O.before hC)
  have h0 := O.short
  refine ⟨fun s' hs' hg => all _ (by omega) fun i h1 h2 => hg i h1 (by omega), fun s' hs' hg w hw => ?_, fun w hw s' h1 h2 D hD => ?_⟩
  · exact ⟨F.in_output (F.onTime s' (hg s' hs' le_rfl)) (all s' (by omega) fun i h1 h2 => hg i h1 h2.le) (fun x t' ht' X hX => fine (s' + 1) (fun i h1 h2 => hg i h1 (by omega)) t' (by omega) x X (Or.inl hX)) hw,
      fun X hX => fine (s' + 1) (fun i h1 h2 => hg i h1 (by omega)) s' (by omega) w X (Or.inr (Or.inr hX))⟩
  obtain ⟨⟨R, hR, hDR⟩, hD⟩ := hD
  have hup : w ∈ r.up s' 5 := h.before s' 5 6 (by omega) (hR.elim (awake_of h) fun h => h.2.1)
  rcases h1.lt_or_eq with h1 | rfl
  swap
  · -- slot `m`: the node counts its votes
    obtain ⟨R', hR', hCR⟩ := F.in_output O.last (F.early h (Steady.resting hS) O.before hC m (by omega) le_rfl) (fun x t' ht' X hX => fine (m + 1) (fun i a b => by omega) t' (by omega) x X (Or.inl hX)) (hw m (by omega) le_rfl)
    obtain rfl : R' = R := by
      rcases hR with hR | ⟨h3, -, hR⟩ <;> rcases hR' with hR' | ⟨h4, -, hR'⟩
      · exact Option.some.inj (hR'.symm.trans hR)
      · exact absurd (hR.symm.trans h4) (by simp)
      · exact absurd (hR'.symm.trans h3) (by simp)
      · exact Option.some.inj (hR'.symm.trans hR)
    exact h.tree _ _ _ hCR hDR
  rcases armed w hw s' h1 h2 hup with low | ⟨X, hX, hCX⟩
  · exact h.tree _ _ R ((low.trans (h.climbs w _ _ (by omega))).trans (F.output w s' R hR).1) hDR
  · exact (hD X hX).elim (fun h1 => h.tree _ _ X hCX h1) fun h1 => Or.inl (hCX.trans h1)

end Facts
end Consensus.Layers.Chain
end
