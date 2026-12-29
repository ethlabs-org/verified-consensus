module
public import ConsensusLeanLayers.Check.TodayRecovery
public import ConsensusLeanLayers.Combined.TodayOutputGlue

public section

/-! # The facts about today's output hold

Not part of the design and not measured. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Chain

variable {V B : Type} [PartialOrder B] [OrderBot B]

/-! ## Locks and records -/

/-- **A new lock is on one chain with all that the node still holds** at the count, also with a lock that binds no later vote. -/
@[expose] def Locks.New (Λ : Locks V B) (b : Ballot V B) (r : Run V B) : Prop := ∀ v j, v ∈ r.awake j → let H := Λ.left v j (r.used b v j) (Λ.held v (r.diary b v) j)
  ∀ L ∈ Λ.writes j (fun i _ => r.notes v i) H, j + 2 ≤ L.last → ∀ M ∈ H, OneChain L.block M.block

section
variable {c : Count V B} {Λ : Locks V B} {b : Ballot V B} {r : Run V B} {k : Nat}

/-- How a node comes to hold a lock: it held one above it before the count, or it wrote it with a result. -/
theorem held_cases (h : r.Follows (c.with Λ b)) (hm : Λ.Lowers) (hS : Λ.writes.Sound k) (hN : Λ.New b r) {v s} {L : Lock B} (hL : L ∈ Λ.held v (r.diary b v) (s + 1)) :
    (∃ M ∈ Λ.held v (r.diary b v) s, L.block ≤ M.block ∧ ∀ R, r.result v s = some R → ∃ X ∈ (c.with Λ b).vetoes r v s, L.block ≤ X ∧ X ≤ M.block) ∨
      ∃ R N, r.result v s = some R ∧ L.block ≤ N ∧ N ≤ R ∧ ∀ X ∈ (c.with Λ b).vetoes r v s, OneChain N X := by
  obtain ⟨hL, hl⟩ := hL
  have aw : ∀ {R}, r.result v s = some R → Λ.trims v s '' Λ.next v (r.diary b v) s (Λ.held v (r.diary b v) s) = Λ.left v s (r.used b v s) (Λ.held v (r.diary b v) s) := fun hR => by
    unfold Locks.next
    rw [ite_eq_left (show (r.diary b v).settles s from h.before s 5 6 (by omega) (awake_of h hR))]
    rfl
  -- one that it wrote
  have new : ∀ N ∈ Λ.writes s (fun i _ => (r.diary b v).notes i) (Λ.trims v s '' Λ.next v (r.diary b v) s (Λ.held v (r.diary b v) s)), s + 2 ≤ N.last → ∀ Y ≤ N.block,
      ∃ R N, r.result v s = some R ∧ Y ≤ N ∧ N ≤ R ∧ ∀ X ∈ (c.with Λ b).vetoes r v s, OneChain N X := by
    intro N hN' h1 Y hY
    obtain ⟨R, hR, hNR⟩ := hS.rests _ _ _ N hN' h1
    rw [aw hR] at hN'
    exact ⟨R, N.block, hR, hY, hNR, by rintro _ ⟨M, hM, rfl⟩; exact hN v s (awake_of h hR) N hN' h1 M hM⟩
  unfold Locks.stored at hL
  split at hL
  · rename_i h0
    rcases hL with hL | hL
    · obtain ⟨M, hM, h1, -⟩ := next_from hm L hL
      exact Or.inl ⟨M, hM, h1, fun R hR => absurd (h0.symm.trans hR) (by simp)⟩
    · exact Or.inr (new L hL hl _ le_rfl)
  · obtain ⟨N, hN', rfl⟩ := hL
    rw [(hm.2 _ _ _).2] at hl
    rcases hN' with hN' | hN'
    · obtain ⟨M, hM, h1, -⟩ := next_from hm N hN'
      exact Or.inl ⟨M, hM, (hm.2 _ _ _).1.trans h1, fun R hR => ⟨_, ⟨_, by rw [← aw hR]; exact ⟨N, hN', rfl⟩, rfl⟩, le_rfl, (hm.2 _ _ _).1.trans h1⟩⟩
    · exact Or.inr (new N hN' hl _ (hm.2 _ _ _).1)

/-- **Every lock is on a block that its node confirmed**, in any run. -/
theorem held_confirmed (h : r.Follows (c.with Λ b)) (hm : Λ.Lowers) (hS : Λ.writes.Sound k) (hN : Λ.New b r) (v) : ∀ s, ∀ L ∈ Λ.held v (r.diary b v) s, ∃ j < s, r.Confirms (c.with Λ b) v j L.block := by
  intro s
  induction s with
  | zero => exact fun L hL => hL.elim
  | succ s ih =>
    intro L hL
    rcases held_cases h hm hS hN hL with ⟨M, hM, h1, -⟩ | ⟨R, N, hR, h1, h2, h3⟩
    · obtain ⟨j, hj, hc⟩ := ih M hM
      exact ⟨j, by omega, Run.closed h _ _ _ _ hc h1⟩
    · exact ⟨s, Nat.lt_succ_self s, Run.closed h _ _ _ _ ⟨⟨R, Or.inl hR, h2⟩, h3⟩ h1⟩

/-- A record is a block that the node has. -/
theorem record_has (h : r.Follows (c.with Λ b)) (hR : r.ResultsHeld (c.with Λ b)) (v) : ∀ s, r.record (c.with Λ b) v s = ⊥ ∨ r.record (c.with Λ b) v s ∈ r.has v (4 * s + 2) := by
  intro s
  induction s with
  | zero => exact Or.inl rfl
  | succ s ih =>
    have old := ih.imp_right (h.stores v _ (4 * (s + 1) + 2) (by omega) ·)
    rw [Run.record]
    split
    · exact old
    · rename_i R hR'
      split
      · exact old
      · exact Or.inr (hR v s R hR').1

/-- **Every lock is part of the record.** -/
theorem held_record (h : r.Follows (c.with Λ b)) (hm : Λ.Lowers) (hS : Λ.writes.Sound k) (hN : Λ.New b r) (hR : r.ResultsHeld (c.with Λ b))
    (hg : ∀ v t, ⊥ ∈ r.has v t) (fit : ∀ v s, ∀ X ∈ (c.with Λ b).vetoes r v s, OneChain X (c.root v (4 * s + 6))) (v) :
    ∀ s, ∀ L ∈ Λ.held v (r.diary b v) s, L.block ≤ r.record (c.with Λ b) v s := by
  intro s
  induction s with
  | zero => exact fun L hL => hL.elim
  | succ s ih =>
    intro L hL
    have hE : r.record (c.with Λ b) v s ∈ r.has v (4 * s + 6) := (record_has h hR v s).elim (fun e => e ▸ hg v _) (h.stores v _ _ (by omega) ·)
    rw [Run.record]
    rcases held_cases h hm hS hN hL with ⟨M, hM, h1, h2⟩ | ⟨R, N, hR', h1, h2, h3⟩
    · have hE' := h1.trans (ih M hM)
      split
      · exact hE'
      · rename_i R hR'
        split
        · exact hE'
        · rename_i hn
          push Not at hn
          obtain ⟨X, hX, h3, h4⟩ := h2 R hR'
          refine h3.trans ((hn.1 X hX).elim (fun hRX => ?_) id)
          -- the record has left the tree, so the lock is part of the root
          have hXE := h4.trans (ih M hM)
          exact ((fit v s X hX).resolve_right fun hr => hn.2 (hRX.trans hXE) ⟨hE, hr.trans hXE⟩).trans (hR v s R hR').2
    · rw [hR']
      dsimp only
      split
      · rename_i hv
        rcases hv with ⟨X, hX, hn⟩ | ⟨hv, -⟩
        · obtain ⟨_, ⟨M, hM, rfl⟩, rfl⟩ := id hX
          obtain ⟨M₀, hM₀, rfl⟩ := hM
          refine h1.trans (((h3 _ hX).resolve_right fun h4 => hn (Or.inr (h4.trans h2))).trans ?_)
          exact ((hm.2 _ _ _).1.trans (hm.1 _ _ _ _).1).trans (ih M₀ hM₀)
        · exact h1.trans (h2.trans hv)
      · exact h1.trans h2

theorem locks_in_record (h : r.Follows (c.with Λ b)) (hm : Λ.Lowers) (hS : Λ.writes.Sound k) (hN : Λ.New b r) (hR : r.ResultsHeld (c.with Λ b))
    (hg : ∀ v t, ⊥ ∈ r.has v t) (fit : ∀ v s, ∀ X ∈ (c.with Λ b).vetoes r v s, OneChain X (c.root v (4 * s + 6))) : r.LocksInRecord (c.with Λ b) := by
  intro v s _ X hX
  have hXE : X ≤ r.record (c.with Λ b) v s := by
    obtain ⟨_, ⟨_, ⟨M, hM, rfl⟩, rfl⟩, rfl⟩ := id hX
    exact ((hm.2 _ _ _).1.trans (hm.1 _ _ _ _).1).trans (held_record h hm hS hN hR hg fit v s M hM)
  rcases orRoot_cases (r.has v (4 * s + 6)) ((c.with Λ b).root v (4 * s + 6)) (r.record (c.with Λ b) v s) with ⟨-, e⟩ | ⟨hn, e⟩ <;> rw [e]
  · exact hXE
  · exact (fit v s X hX).resolve_right fun hr => hn ⟨(record_has h hR v s).elim (fun e => e ▸ hg v _) (h.stores v _ _ (by omega) ·), hr.trans hXE⟩
end

end Consensus.Layers.Chain

namespace Consensus.Layers.Today

open Chain Finality Framed Relation

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} {committee : Nat → Set V} {rank : B → Nat} {Φ : V → Nat → Limits B} {dom : V → Nat → Set B} {r : Run V B}

theorem today_sound : ((locks (B := B) (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).within Φ).writes.Sound k :=
  (locks_laws (V := V) (B := B) chainWorks FastLocks.fastWorks FastLocks.addsUpWithin Paper.slowLocks_ok Paper.slowFair GiveUp.givingUpLowers
    GiveUp.givingUpKeeps (fun (_ : Nat) (A : Set V) => A.ncard) committee k c (Paper.numbersCount V)).1
theorem today_lowers : ((locks (B := B) (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).within Φ).Lowers :=
  ⟨fun _ _ _ _ => ⟨pull_le.1, rfl⟩, fun _ _ _ => ⟨pull_le.1, rfl⟩⟩

/-- Today a node writes no lock against one that it still holds, although that one may bind no later vote. -/
theorem today_new (h : r.Follows (goldilocks k c committee rank Φ dom)) : ((locks (B := B) (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).within Φ).New twoProposals r := by
  intro v j _ _ L hL _ M hM
  rcases hL with ⟨-, hr, -⟩ | ⟨-, -, -, hf⟩
  · obtain ⟨h1, i, hi, H, N, hN, h2, h3⟩ := left_from today_lowers M hM
    obtain ⟨R, hR, hNR⟩ := today_sound.rests _ _ _ N hN (by omega)
    have := today_sound.last _ _ _ N hN
    obtain ⟨R', hR', hL'⟩ := hr.2 i hi.le (by omega)
    obtain rfl := Option.some.inj (hR.symm.trans hR')
    exact h.tree _ _ _ hL' (h2.trans hNR)
  · exact hf.1.2 M hM

theorem vetoes_fit : ∀ v s, ∀ X ∈ (goldilocks k c committee rank Φ dom).vetoes r v s, OneChain X (Φ v (4 * s + 6)).root := by
  rintro v s _ ⟨_, ⟨L, _, rfl⟩, rfl⟩
  exact (pull_fits (l := Φ v (4 * s + 6))).elim (fun h => Or.inr h.1) Or.inl

theorem results_held (h : r.Follows (goldilocks k c committee rank Φ dom)) (hk : Knows r.has) : r.ResultsHeld (goldilocks k c committee rank Φ dom) := by
  intro v s R hR
  obtain ⟨D, h1, h2, h3⟩ := (h.results s v (awake_of h hR) R).2 ⟨R, hR, le_rfl⟩
  obtain ⟨R', hR', h4⟩ := (h.results s v (awake_of h hR) D).1 ⟨D, le_rfl, h2, h3⟩
  obtain rfl := Option.some.inj (hR.symm.trans hR')
  obtain ⟨x, Y, hY, hDY⟩ := voter (Paper.numbersCount V) h3
  exact ⟨h.stores v _ _ (by omega) (hk.below v _ Y hY.2.1 R (h1.trans hDY)), h2.trans h4⟩

theorem locks_recorded (h : r.Follows (goldilocks k c committee rank Φ dom)) (hk : Knows r.has) (hg : ∀ v t, ⊥ ∈ r.has v t) : r.LocksInRecord (goldilocks k c committee rank Φ dom) :=
  locks_in_record h today_lowers today_sound (today_new h) (results_held h hk) hg vetoes_fit

/-! ## Heads -/

theorem slotAt_le {t : Nat} (ht : 2 ≤ t) : 4 * slotAt t + 2 ≤ t ∧ t ≤ 4 * slotAt t + 5 := by unfold slotAt; omega

theorem forHead_univ {v s t} : forHead Φ (fun _ _ => Set.univ) v s t = Φ v t := by
  unfold forHead; split
  · exact inside_univ
  · rfl

omit [Finite V] in
theorem head_above {v t H} (hH : HeadAt rank r (goldilocks k c committee rank Φ dom) Φ v t H) : (Φ v t).root ≤ H := by
  obtain ⟨H₀, ⟨X, hX, hw, -⟩, h⟩ := hH
  refine (?_ : _ ≤ H₀).trans (h.elim (fun e => e ▸ le_rfl) fun h => h.1.le)
  exact forHead_root.symm.le.trans ((hX.2 (Or.inl rfl)).trans (walk_le hw))

/-- **A head extends what all voters voted for**, if finality does not rule it out and no lock of the node is against it. -/
theorem head_has (h : r.Follows (goldilocks k c committee rank Φ dom)) (hk : Knows r.has) (hf : ∀ v t, (Φ v t).cross.Finite) {v t H C} (hs : r.Good (goldilocks k c committee rank Φ dom).toCount (slotAt t)) (hv : v ∈ r.up (slotAt t) (t - 4 * slotAt t))
    (hC : (r.outcome (goldilocks k c committee rank Φ dom)).AllVoteFor (slotAt t) C) (hr : OneChain C (Φ v t).root) (hfit : 2 ≤ t → C ∈ r.has v t → (Φ v t).Fits C)
    (hl : ∀ X, X ∈ r.locks (goldilocks k c committee rank Φ dom) v (slotAt t + 1) ∨ X ∈ (goldilocks k c committee rank Φ dom).holds r v (slotAt t) ∨ X ∈ beforeCount r (goldilocks k c committee rank Φ dom) v (slotAt t) → OneChain C X) (hH : HeadAt rank r (goldilocks k c committee rank Φ dom) Φ v t H) : C ≤ H := by
  have hc := Paper.numbersCount V
  have cn : r.Counted (goldilocks k c committee rank Φ dom) := countingWorks V B (goldilocks k c committee rank Φ dom) r hc h
  have hroot := head_above hH
  obtain ⟨x, hx⟩ := cn.someone _ hs.toOnTime
  by_cases ht : 2 ≤ t
  swap
  · have e : slotAt t = 0 := by unfold slotAt; omega
    rw [e] at hC hx
    exact ((hC x hx).trans (h.start x hx).le).trans bot_le
  by_cases hCr : C ≤ (Φ v t).root
  · exact hCr.trans hroot
  have hRC := hr.resolve_left hCr
  obtain ⟨t1, t2⟩ := slotAt_le ht
  set s := slotAt t
  obtain ⟨H₀, ⟨X, hX, hw, he⟩, h'⟩ := hH
  refine (?_ : C ≤ H₀).trans (h'.elim (fun e => e ▸ le_rfl) fun h => h.1.le)
  have hv2 := h.before s 2 (t - 4 * s) (by omega) hv
  have there : C ∈ r.has v t := hk.below v t _ (h.stores v _ _ t1 (hs.blocks x hx v hv2 (((h.climbs v _ _ t1).trans hRC).trans (hC x hx)))) C (hC x hx)
  have hm : Majority (fun (_ : Nat) (A : Set V) => A.ncard) s (r.look v s (t - 4 * s) t).resolved (r.look v s (t - 4 * s) t).all C :=
    cn.all s C hs.toOnTime hC v hv2 t t1 (fun y hy => hRC.trans (hC y hy)) v (t - 4 * s) _ _ (resolved_mono h hv (by omega) (by omega) le_rfl) (backed_of le_rfl)
  have hRX : (Φ v t).root ≤ X := forHead_root.symm.le.trans (hX.2 (Or.inl rfl))
  have one : OneChain C X := by
    rcases hX.1 with e | ⟨Y, hY, rfl⟩
    · rw [e, forHead_root]; exact hr
    · refine one_down h.tree (hl Y ?_) le_rfl (highestUpTo_le _ _)
      change (if t = 4 * slotAt t + 5 then _ else _) at hY
      split at hY
      · exact Or.inl hY
      · exact Or.inr (hY.imp_right And.right)
  refine one.elim (·.trans (walk_le hw)) fun hle => ?_
  rcases hfit ht there with hin | hin
  · refine walk_le (walkPasses V B (fun (_ : Nat) (A : Set V) => A.ncard) rank _ _ s _ X C H₀ look_sub hc h.tree ((hf v _).subset forHead_sub) hle hm (fun D h1 h2 => ?_) hw he).2
    change D ∈ (forHead Φ (fun _ _ => Set.univ) v s t).cross
    rw [forHead_univ]
    exact cross_between hin (hRX.trans h1.le) h2
  · exact (hin.trans hRX).trans (walk_le hw)

omit [Finite V] in
/-- What was held before the last count is a lock of the slot before. -/
theorem before_cases {v s X} (hX : X ∈ beforeCount r (goldilocks k c committee rank Φ dom) v s) : ∃ m, s = m + 1 ∧ (X ∈ r.locks (goldilocks k c committee rank Φ dom) v s ∨ X ∈ (goldilocks k c committee rank Φ dom).vetoes r v m) := by
  cases s with
  | zero => exact hX.elim
  | succ m =>
    refine ⟨m, rfl, ?_⟩
    change X ∈ (if r.result v m = none then r.locks (goldilocks k c committee rank Φ dom) v (m + 1) else (goldilocks k c committee rank Φ dom).vetoes r v m) at hX
    split at hX
    · exact Or.inl hX
    · exact Or.inr hX
end

/-- **Recovery of the output.** -/
theorem outputRecovers {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : OutputRecovers V B k c := by
  intro committee rank r f justified K honest head g H a Φ P d hr hh hmem few hren
  obtain ⟨⟨safe, live, -⟩, ha, after⟩ := recovers_after committee rank r f justified K _ g H a hr.toBacked hmem (hr.finality.binds few) hren
  have h : r.Follows P := hr.chain
  have hk := hr.tied.knows
  have hf : ∀ v t, (Φ v t).cross.Finite := fun v t => (hk.finite v t).subset fun _ ⟨_, _, hW, hC⟩ => hk.below v t _ (hr.tied.same v t ▸ hW.1) _ hC
  have R : d.Rules (r.outcome P) := Run.display_rules (Paper.numbersCount V) h (results_held h hk) (locks_recorded h hk hr.tied.genesis) (fun _ _ _ h => (Option.some.inj h).ge)
    fun v t hv => head_above (hh v t hv)
  have hd : d.Heads (r.outcome P) 1 a := by
    refine ⟨fun v t C hv hs hC => ?_, fun s C hs => (after s hs).confirms C, fun v t hs => ?_⟩
    · have A := after _ hs
      have hg := hs.1 _ hs.2.1 le_rfl
      have hc : r.Counted P := countingWorks V B P r (Paper.numbersCount V) h
      have one : ∀ {X}, (r.outcome P).AllVoteFor (slotAt t) X → OneChain C X := fun hX => both h hc hg.toOnTime hC hX
      have hlast := hv.2 (by have := hs.2.1; omega)
      have ht : 2 ≤ t := by have := hs.2.1; unfold slotAt at this; omega
      obtain ⟨t1, t2⟩ := slotAt_le ht
      have aw : ∀ i, g ≤ i → i < slotAt t → v ∈ r.up i 5 ∨ a < i := fun i h1 h2 => by
        rcases Nat.lt_or_ge i (slotAt t - 1) with h3 | h3
        · exact hren.stayed (slotAt t - 1) (fun i' h4 h5 => (Nat.le_total i' a).elim (hren.good i' h4) fun h6 => hs.1 i' h6 (by omega)) v (h.before _ 4 6 (by omega) hlast) i h1 h3
        · obtain rfl : i = slotAt t - 1 := by omega
          exact Or.inl (h.before _ 5 6 (by omega) hlast)
      obtain ⟨l1, l2⟩ := A.locks v aw
      refine head_has h hk hf hg hv.1 hC (one (followed_at h A.roots (by omega))) (fun _ => A.fits v (h.before _ 2 _ (by omega) hv.1) C (fun X => one) t t1 (by omega)) (fun X hX => one ?_) (hh v t hv)
      rcases hX with hX | hX | hX
      · exact l1 X (Or.inr (Or.inl ⟨_, hX⟩))
      · exact l1 X (Or.inl hX)
      · obtain ⟨m, e, hX⟩ := before_cases hX
        obtain rfl : m = slotAt t - 1 := by omega
        exact l2 _ e (h.before _ 5 6 (by omega) hlast) X hX
    · refine followed_at h (after _ hs).roots ?_
      unfold slotAt; omega
  exact ⟨R.hasAll hd safe, R.live hd safe live, fun p X hX => R.safe_fresh hd safe hX⟩

/-- **The facts about the output hold.** -/
theorem outputFacts {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : OutputFacts V B k c := by
  intro committee rank r f justified K honest head Φ P hr hh
  have size := Paper.numbersCount V
  have h : r.Follows P := hr.chain
  have hk := hr.tied.knows
  have hf : ∀ v t, (Φ v t).cross.Finite := fun v t => (hk.finite v t).subset fun _ ⟨_, _, hW, hC⟩ => hk.below v t _ (hr.tied.same v t ▸ hW.1) _ hC
  have hR := results_held h hk
  have law : Lawful Φ P r := fromFinality V B f justified K P r honest hr.finality hr.tied hr.enough h.stores (by rintro v _ ⟨L, hL, -⟩; exact hL.elim)
  have hc : r.Counted P := countingWorks V B P r size h
  have hb := (TwoProposers.twoProposalsOk V B).1
  obtain ⟨q, -⟩ := framedReads V B _ rank Φ r.domain _ twoProposals r size (domains V B P r h hk).1 hk hf h law
  have hold := holdingWorks V B (byWalkIn (fun _ A => A.ncard) rank Φ r.domain) _ twoProposals r k h.tree (today_sound (k := k) (c := c) (committee := committee) (Φ := Φ)) today_lowers
  have rest : r.Resting P := hold.resting
  -- a root is part of a lock, up to the count of the slot
  have root : ∀ v t, Φ v t = Φ v t ∧ ((Φ v t).root = ⊥ ∨ ∃ u, ∃ i < slotAt t + 1, ∃ X ∈ P.holds r u i, (Φ v t).root ≤ X) := fun v t =>
    have hl : (Φ v t).root ≤ (Φ v (4 * (slotAt t + 1) + 2)).root := h.climbs v t _ (by unfold slotAt; omega)
    ⟨rfl, (law.root v (slotAt t + 1)).imp (fun e => le_bot_iff.1 (hl.trans e.le)) fun ⟨u, i, hi, X, hX, h1⟩ => ⟨u, i, hi, X, hX, hl.trans h1⟩⟩
  have fits : ∀ v t C, r.Uncontested P (slotAt t + 1) C → C ∈ r.has v t → (Φ v t).Fits C := fun v t C hu hC => by
    have := law.stays v (slotAt t + 1) t (by unfold slotAt; omega) t le_rfl C (Or.inl hC) hu Set.univ (fun _ _ _ _ => trivial) trivial fun _ _ _ _ _ _ => trivial
    rwa [inside_univ] at this
  refine ⟨hR, locks_recorded h hk hr.tied.genesis, fun v t hv => head_above (hh v t hv), ⟨fun v t C hv hs hC => ?_, fun s C hs hC v hv => ?_, fun v t hs => ?_⟩, fun few => ?_⟩
  · have hg := hs.1 _ hs.2.1 le_rfl
    have gd : ∀ i < slotAt t, r.Good P.toCount i := fun i hi => hs.1 i (by omega) (by omega)
    have lf := lock0 h hc q rest hb gd
    have one : ∀ {X}, (r.outcome P).AllVoteFor (slotAt t) X → OneChain C X := fun hX => both h hc hg.toOnTime hC hX
    refine head_has h hk hf hg hv.1 hC (one (followed_at h (roots_followed q lf) (by unfold slotAt; omega))) (fun _ => fits v t C fun u i hi X hX => one (lf u i (by omega) X hX)) (fun X hX => one ?_) (hh v t hv)
    rcases hX with hX | hX | hX
    · exact bind0 h hc q rest hb gd X (Or.inr (Or.inl ⟨_, hX⟩))
    · exact bind0 h hc q rest hb gd X (Or.inl hX)
    · obtain ⟨m, e, hX⟩ := before_cases hX
      rcases rest v m X (hX.elim (fun h => Or.inr (Or.inl ⟨_, e ▸ h⟩)) fun h => Or.inr (Or.inr h)) with rfl | ⟨j, hj, hF⟩
      · exact fun _ _ => bot_le
      · exact follow0 h hc q rest hb _ gd j (by omega) hF
  · have hg := hs.1 _ hs.2.1 le_rfl
    have gd : ∀ i < s, r.Good P.toCount i := fun i hi => hs.1 i (by omega) (by omega)
    have lf := lock0 h hc q rest hb gd
    have one : ∀ {X}, (r.outcome P).AllVoteFor s X → OneChain C X := fun hX => both h hc hg.toOnTime hC hX
    exact ⟨in_output h hc q hg.toOnTime hC (q.isClear _ _ fun u i hi X hX => one (lf u i (by omega) X hX)) (one (followed_at h (roots_followed q lf) (by omega))) hv,
      fun X hX => one (bind0 h hc q rest hb gd X (Or.inr (Or.inr hX)))⟩
  · exact followed_at h (roots_followed q (lock0 h hc q rest hb fun i hi => hs.1 i (by omega) (by omega))) (by unfold slotAt; omega)
  -- through an outage
  obtain ⟨-, -, l3, l4⟩ := locks_laws (V := V) (B := B) chainWorks FastLocks.fastWorks FastLocks.addsUpWithin Paper.slowLocks_ok Paper.slowFair GiveUp.givingUpLowers
    GiveUp.givingUpKeeps _ committee k c size
  obtain ⟨k1, k2⟩ := l4 P r rfl h few q
  have steady := hold.steady k k1
  have covered := hold.covered k k l3 ((limitsMove V B _ rank _ Φ r.domain twoProposals r size).keeps h hk law k2)
  have through : ∀ {m e u s C}, (r.outcome P).Outage k k m e → s + k + 1 ≤ m → r.Confirms P u s C → ∀ n, (∀ i, e ≤ i → i < n → r.Good P.toCount i) →
      (s < n → (r.outcome P).AllVoteFor n C) ∧ ∀ i ≤ n, ∀ w, ∀ X ∈ r.mayBind P w i, OneChain C X := fun O hsm hC n hg =>
    have T := outage_core h hc q hb le_rfl steady covered O hsm (confirmed_early h hc q rest hb O.before hC)
    ⟨fun hn => T.1 n hn hg, T.2.1 n hg⟩
  have against : ∀ {m e u s C}, (r.outcome P).Outage k k m e → s + k + 1 ≤ m → r.Confirms P u s C → ∀ v t, (∀ i, e ≤ i → i < slotAt t → r.Good P.toCount i) → OneChain C (Φ v t).root := by
    intro m e u s C O hsm hC v t hg
    rcases (root v t).2 with e | ⟨w, i, hi, X, hX, h1⟩
    · exact Or.inr (e.le.trans bot_le)
    · exact one_down h.tree ((through O hsm hC _ hg).2 i (by omega) w X (Or.inl hX)) le_rfl h1
  refine ⟨fun v t => (root v t).2.imp id ?_, fun m e u s C O hsm hC => against O hsm hC, fun m e u s C O hsm hC v t he hg hv => ?_⟩
  · rintro ⟨u, i, hi, _, ⟨L, hL, rfl⟩, h1⟩
    obtain ⟨j, hj, hC⟩ := held_confirmed h today_lowers today_sound (today_new h) u i L hL
    exact ⟨u, j, by omega, Run.closed h _ _ _ _ hC h1⟩
  · have gd : ∀ i, e ≤ i → i < slotAt t → r.Good P.toCount i := fun i h1 h2 => hg i h1 h2.le
    obtain ⟨t1, t2⟩ := through O hsm hC _ gd
    have O1 := O.short
    refine head_has h hk hf (hg _ he.le le_rfl) hv.1 (t1 (by omega)) (against O hsm hC v t gd) (fun _ => fits v t C fun w i hi X hX => t2 i (by omega) w X (Or.inl hX)) (fun X hX => ?_) (hh v t hv)
    rcases hX with hX | hX | hX
    · exact t2 _ le_rfl v X (Or.inr (Or.inl ⟨_, hX⟩))
    · exact t2 _ le_rfl v X (Or.inl hX)
    · obtain ⟨n, e, hX⟩ := before_cases hX
      exact t2 n (by omega) v X (hX.elim (fun h => Or.inr (Or.inl ⟨_, e ▸ h⟩)) fun h => Or.inr (Or.inr h))

/-- **There is a head at every time.** -/
theorem outputThere {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} : OutputThere V B k c := by
  intro committee rank r f justified K honest Φ P hr fin few v t
  have h : r.Follows P := hr.chain
  have hk := hr.tied.knows
  have hf : ∀ v t, (Φ v t).cross.Finite := fun v t => (hk.finite v t).subset fun _ ⟨_, _, hW, hC⟩ => hk.below v t _ (hr.tied.same v t ▸ hW.1) _ hC
  have low : ((locks (B := B) (fun (_ : Nat) (A : Set V) => A.ncard) committee k c).within Φ).Lowers := today_lowers
  have hold := holdingWorks V B (byWalkIn (fun _ A => A.ncard) rank Φ r.domain) _ twoProposals r k h.tree (today_sound (k := k) (c := c) (committee := committee) (Φ := Φ)) low
  -- finitely many locks
  have finite : ∀ s, {X | X ∈ r.mayBind P v s}.Finite := fun s => by
    have h0 : ∀ u j, {X | ∃ R, r.result u j = some R ∧ X ≤ R}.Finite := fun u j => by
      rcases r.result u j with _ | R
      · exact Set.finite_empty.subset fun X ⟨R, hR, _⟩ => Option.some_ne_none R hR.symm
      · exact (fin R).subset fun X ⟨R', hR, hX⟩ => Option.some.inj hR ▸ hX
    refine ((Set.finite_singleton (⊥ : B)).union ((Set.finite_Iio s).biUnion (t := fun j => ⋃ u, {X | ∃ R, r.result u j = some R ∧ X ≤ R}) fun j _ => Set.finite_iUnion fun u => h0 u j)).subset fun X hX => ?_
    rcases hold.resting v s X hX with h | ⟨j, hj, u, hu⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_biUnion hj (Set.mem_iUnion.2 ⟨u, hu⟩))
  have before : ∀ s, {X | X ∈ beforeCount r P v s}.Finite := fun s => by
    cases s with
    | zero => exact Set.finite_empty
    | succ m =>
      refine (finite m).subset fun X hX => ?_
      · obtain ⟨m', e, hX⟩ := before_cases (show X ∈ beforeCount r P v (m + 1) from hX)
        obtain rfl : m' = m := by omega
        exact hX.elim (fun h => Or.inr (Or.inl ⟨_, h⟩)) fun h => Or.inr (Or.inr h)
  -- all on one chain
  have one : ∀ s, ∀ X ∈ P.holds r v s, ∀ Y ∈ P.holds r v s, OneChain X Y := by
    rintro s _ ⟨L, hL, rfl⟩ _ ⟨M, hM, rfl⟩; exact held_chain h.tree low today_sound s L hL M hM
  have under : ∀ {m X}, X ∈ r.locks P v (m + 1) ∨ X ∈ P.vetoes r v m → ∃ Y ∈ P.holds r v m, X ≤ Y := by
    rintro m _ (⟨_, ⟨L, hL, rfl⟩, rfl⟩ | ⟨_, ⟨_, ⟨L, hL, rfl⟩, rfl⟩, rfl⟩)
    · exact ⟨_, ⟨L, hL, rfl⟩, (low.1 _ _ _ _).1⟩
    · exact ⟨_, ⟨L, hL, rfl⟩, (low.2 _ _ _).1.trans (low.1 _ _ _ _).1⟩
  have two : ∀ s, ∀ X ∈ beforeCount r P v s, ∀ Y ∈ beforeCount r P v s, OneChain X Y := fun s X hX Y hY => by
    obtain ⟨m, rfl, hX⟩ := before_cases hX
    obtain ⟨m', e, hY⟩ := before_cases hY
    obtain rfl : m = m' := by omega
    obtain ⟨X', hX', h1⟩ := under hX
    obtain ⟨Y', hY', h2⟩ := under hY
    exact one_down h.tree (one m X' hX' Y' hY') h1 h2
  have mixed : ∀ s, ∀ X ∈ P.holds r v s, ∀ Y ∈ beforeCount r P v s, OneChain X Y := by
    rintro s _ ⟨L, hL, rfl⟩ Y hY
    obtain ⟨m, rfl, hY'⟩ := before_cases hY
    rcases held_cases h low today_sound (today_new h) hL with ⟨M, hM, h1, -⟩ | ⟨R, N, hR, h1, -, h3⟩
    · obtain ⟨Y', hY', h2⟩ := under hY'
      exact one_down h.tree (one m _ ⟨M, hM, rfl⟩ Y' hY') h1 h2
    · change Y ∈ (if r.result v m = none then _ else _) at hY
      rw [ite_eq_right (by rw [hR]; exact Option.some_ne_none R)] at hY
      exact one_down h.tree (h3 Y hY) h1 le_rfl
  obtain ⟨H, hH⟩ := (framedHeads V B (fun _ A => A.ncard) rank (Φ v t) Set.univ (highestUpTo (Φ v t).Fits '' liveAt r P v t) (slotAt t) (r.look v (slotAt t) (t - 4 * slotAt t) t) hr.ranks (hf v t)
    (rootInReach V B f justified K _ r honest hr.finality hr.tied few v t) (fun W hW => hW.2.1) (by
      rintro _ ⟨X, -, rfl⟩
      exact highestUpTo_stays (stays := (Φ v t).Fits) (Or.inr bot_le) X)).1 (by
      refine (((finite (slotAt t)).union (before (slotAt t))).subset fun X hX => ?_).image _
      change (if t = 4 * slotAt t + 5 then _ else _) at hX
      split at hX
      · exact Or.inl (Or.inr (Or.inl ⟨_, hX⟩))
      · exact hX.imp Or.inl And.right) (by
      rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
      refine one_down h.tree ?_ (highestUpTo_le _ _) (highestUpTo_le _ _)
      change (if t = 4 * slotAt t + 5 then _ else _) at hX hY
      split at hX
      · rename_i e
        rw [ite_eq_left e] at hY
        exact hold.together v _ _ X hX Y hY
      · rename_i e
        rw [ite_eq_right e] at hY
        rcases hX with hX | ⟨-, hX⟩ <;> rcases hY with hY | ⟨-, hY⟩
        · exact one _ X hX Y hY
        · exact mixed _ X hX Y hY
        · exact (mixed _ Y hY X hX).symm
        · exact two _ X hX Y hY)
  refine ⟨H, H, ?_, Or.inl rfl⟩
  change (let L := forHead Φ (fun _ _ => Set.univ) v (slotAt t) t; (byScore _ rank L.cross L.stop _ _).IsEnd (insert L.root _) H)
  rw [forHead_univ]
  rw [inside_univ] at hH
  exact hH

end Consensus.Layers.Today
end
