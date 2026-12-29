module
public import ConsensusLeanLayers.Check.QuickFinality
public import ConsensusLeanLayers.Check.ResetStretch
public import ConsensusLeanLayers.Check.ResetToday
import ConsensusLeanLayers.Check.QuickHeld

public section

/-! # What a stretch gives to the reset

Not part of the design and not measured.

`Check/ResetToday.Stretches` asks three facts of a stretch in which the frame stays. This file
proves them for the level with early confirmation and any `Way`, so also for ePBS:

* `leader_top`: the block of a sole leader has the greatest height, or it is right behind it and no
  pair is justified there. Its height comes from the vote of the first voter, which extends a stop.
  If a pair is justified there, the leader goes by it or has a higher root (`lifts`).
* `leaves`: a timeout later the chain is one height up. This is `Today.FrameGround.leaves`. After
  the leader's slot all vote for extensions of its block, and the block is not against any root.
* `raises`: two slots after the leader a node holds a lock on its block or above. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Today

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c g H : Nat} {committee : Nat → Set V} {way : Way V B} {dom : V → Nat → Set B}
  {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} {q : Quick V B} {e : FinalityRun V B} {z : Nat}

namespace Stretch
variable {lo n M : Nat} {top : Option B} (S : Ground k c g H committee way dom r f justified K honest q) [works : way.Works k c committee (lim f K) dom q r] (F : Stretch k g (wider k c committee way (lim f K) dom q) r f justified K q lo n M top)
include S F
variable (W : Votes (wider k c committee way (lim f K) dom q) (lim f K) dom r)
include W

/-- **A sole leader's block has the greatest height if a pair is justified right below it.** So heads may stop at it. -/
theorem leader_top (builds : ∀ s p H X, way.ballot.builds s p H X → H ≤ X) {rank : B → Nat} {s p Q} (h0 : lo < s) (h1 : lo + k ≤ s + 1) (h2 : s < n) (hQ : way.leads r s p Q) (hl : (p, Q) ∈ r.leaders (s + 1))
    (lifts : ∀ h J, (K p (4 * s + 4)).justified = some (h, J) → h < f.height Q.block) (newest : NewestPair justified rank (K p (4 * s + 4)))
    (finalized : ∀ b ∈ r.has p (4 * s + 4), ∀ x, f.final b = some x → ∃ a ≤ b, justified a = some x)
    (agree : ∀ b ∈ r.has p (4 * s + 4), ∀ b' ∈ r.has p (4 * s + 4), ∀ h J J', justified b = some (h, J) → justified b' = some (h, J') → J = J') :
    M ≤ f.height Q.block + 1 ∧ ∀ J, top = some J → f.height Q.block = M := by
  obtain ⟨up, low⟩ := leader_height S F W h0 h1 h2 hQ
  refine ⟨low, fun J hJ => ?_⟩
  have h := S.given.chain
  have tied := S.runs.tied
  obtain ⟨hp, hlt, hD, N, hN, hbd⟩ := h.proposes s p Q hl
  -- the leader knows the pair 3 delays into the slot
  obtain ⟨e, he, hpr⟩ := F.pair p (4 * s + 3) (.inl ⟨s, h0.le, h2.le, hp, rfl⟩) J hJ
  obtain ⟨b, hb, hbJ⟩ := tied.pair p _ _ hpr
  have hb := h.stores p _ (4 * s + 4) (by omega) hb
  have hJe := (tied.justifies b e J hbJ).2.1
  suffices hh : e < f.height Q.block by omega
  have go : (K p (4 * s + 4)).root ≤ J → e < f.height Q.block := fun hr => by
    obtain ⟨x, hx, hlt⟩ := newest b (tied.same p _ ▸ hb) (e, J) hbJ hr
    have := lifts x.1 x.2 hx
    have : e ≤ x.1 := hlt.elim (fun h3 => Nat.le_of_lt h3) fun h3 => h3.1.le
    omega
  rcases tied.root p (4 * s + 4) with h3 | ⟨d, hd, e', hd'⟩
  · exact go (h3 ▸ bot_le)
  have h3 := (S.runs.finality.finalize d e' _ hd').2.1
  rcases Nat.lt_trichotomy e' e with h4 | h4 | h4
  · exact go (S.final_on hd' (hJe ▸ h4)).1
  · obtain ⟨a, ha, h6⟩ := finalized d hd _ hd'
    exact go (agree a (S.given.knows.below p _ d hd a ha) b hb e _ J (h4 ▸ h6) hbJ ▸ le_rfl)
  · -- the root is higher than the pair, and the block extends it
    obtain ⟨qr, -⟩ := works.reads S.given
    have h5 : (K p Q.votes.time).root ≤ Q.block := (((qr.aboveLocks p s _ _ N hN).1 : (K p Q.votes.time).root ≤ N).trans (builds _ _ _ _ hbd)).trans hlt.le
    rw [hD] at h5
    change (K p (4 * s + 4)).root ≤ Q.block at h5
    have := tied.grows _ _ h5
    have := (S.final_on hd' h3).2
    omega

/-- **All later votes of the stretch extend a sole leader's block.** -/
theorem leader_votes {s p Q} (h0 : lo < s) (h1 : lo + k ≤ s + 1) (hQ : way.leads r s p Q) : ∀ i, s + 1 ≤ i → i ≤ n → (r.outcome (wider k c committee way (lim f K) dom q)).AllVoteFor i Q.block := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun h w hw => (works.leader s (common S F W h0 h1 h) p Q hQ w hw).ge
  | succ i hi ih => exact fun h => next S F W (by omega) (by omega) h (Or.inl (ih (by omega)))

/-- What somebody could sign with is carried, a look-back after the start of the stretch. -/
theorem signed_car {s i t w X} (h1 : lo + k ≤ s + 1) (hi : i ≤ n) (ht : 4 * s + 8 ≤ t) (ht' : t < 4 * i + 4) (h : q.signs (level k c committee way (lim f K) dom q) r w t X) : Carried (wider k c committee way (lim f K) dom q) q r i X := by
  have early : ∀ {m Y}, s ≤ m → m ≤ i → lo ≤ m → Quickly q m Y → Carried (wider k c committee way (lim f K) dom q) q r i Y := fun {m Y} _ h2 h3 h4 =>
    h2.eq_or_lt.elim (fun e => Or.inr (e ▸ h4)) fun h5 => Or.inl (fol S F W i hi m h5 h3 Y (Or.inr h4))
  have st := F.start
  rcases h with (⟨-, _, ⟨L, (hL | hL) | hL, rfl⟩, h3⟩ | ⟨-, x, hx, h3⟩) | ⟨-, x, hx, h3⟩
  · obtain ⟨-, j, h4, h5, h6⟩ := stock_firm hL
    exact Or.inl (fol S F W i hi j (by omega) (by omega) X (h6.down h3))
  · obtain ⟨x, hx, h4, -⟩ := (stock_own _).2 L hL
    exact early (by omega) (by omega) (by omega) ⟨w, x, hx, h3.trans h4⟩
  · rw [stock_new] at hL; exact hL.elim
  · exact early (by omega) (by omega) (by omega) ⟨w, x, hx, h3⟩
  · exact early (by omega) (by omega) (by omega) ⟨w, x, hx, h3⟩

variable {L₀ F₀ : B → Set (V × Nat × B)} {honest' : Nat → Set V} {enough tested : B → Set V → Prop}
  (grow : BackedGrowing committee (wayLocks k c committee way dom f K q r) r { f with leaving := L₀, finalizing := F₀ } justified K honest' e enough tested g z) (hz : 4 * n + 6 ≤ z)
include grow hz

/-- **A timeout after a sole leader the chain is one height up**, in the block of the next one. What is known of the chain (`S`) may be said of a record with other votes than those
by which finality grows, as in `Setting.finalizes_of`. -/
theorem leaves (rules : ({ f with leaving := L₀, finalizing := F₀ } : Record V B).Rules enough) (tied : Backed { f with leaving := L₀, finalizing := F₀ } justified K (wayLocks k c committee way dom f K q r).holds r enough)
    (lead : ∀ s p Q, way.leads r s p Q → (p, Q) ∈ r.leaders (s + 1))
    (recent : ∀ t, ∀ u ∈ honest' t, ∀ X, e.source u t = some X → (∃ t', t' ≤ t ∧ t ≤ t' + 2 ∧ (wayLocks k c committee way dom f K q r).holds u t' X) ∨ X ≤ (K u (t + 1)).root)
    (h6 : 6 + e.wait + e.way ≤ 4 * e.timeout) (h8 : 8 + e.wait ≤ 4 * e.timeout) {s i p Q p' Q'} (h0 : lo < s) (h1 : lo + k ≤ s + 1) (hi : s + e.timeout ≤ i) (h2 : i < n)
    (hQ : way.leads r s p Q) (hQ' : way.leads r i p' Q') (hM : M ≤ f.height Q.block + 1) (ht : ∀ J, top = some J → f.height Q.block = M) : f.height Q.block < f.height Q'.block := by
  have hr := S.runs
  have h := S.given.chain
  have st := F.start
  have votes := leader_votes S F W h0 h1 hQ
  have up := (leader_height S F W h0 h1 (by omega) hQ).1
  have hTop : Top f M top Q.block := (Nat.lt_or_ge (f.height Q.block) M).elim (fun h3 => Or.inr ⟨by omega, fun J hJ => absurd (ht J hJ) (by omega)⟩) fun h3 => Or.inl (by omega)
  have slotQ := grow.slots s p Q (lead _ _ _ hQ)
  have slotQ' := grow.slots i p' Q' (lead _ _ _ hQ')
  have hD0 : Q.block ≠ ⊥ := fun h3 => by
    have := (h.proposes s p Q (lead _ _ _ hQ)).2.1
    rw [h3] at this
    exact not_lt_bot this
  -- honest validators act 3 delays into the slot after the last one
  have act : ∀ {j u}, lo ≤ j → j ≤ n → u ∈ honest' (4 * j + 4) → Acts r lo n u (4 * j + 3) := fun h3 h4 hu => .inl ⟨_, h3, h4, grow.signing.awake _ 4 (by omega) (by omega) (by omega) hu, rfl⟩
  have root : ∀ {u t}, u ∈ honest' (4 * i + 4) → t ≤ 4 * i + 3 → (K u t).root ≤ Q.block := fun {u t} hu h3 => (h.climbs u t _ h3).trans (root_top S F (t := 4 * i + 3) (act (by omega) h2.le hu) hTop)
  have T : ∀ j, s ≤ j → j ≤ i → Turn k c committee way (lim f K) dom q r j g := fun j h3 h4 => S.turn (F.good j (by omega) (by omega))
  have G : FrameGround committee (wayLocks k c committee way dom f K q r) r { f with leaving := L₀, finalizing := F₀ } justified K honest' e enough tested (way.led r (q.outcome (level k c committee way (lim f K) dom q) r))
      (Carried (wider k c committee way (lim f K) dom q) q r) g s i z M top :=
    { grow := grow, rules := rules, tied := tied, stores := h.stores, time := by omega, start := by omega
      greatest := fun w hw t _ h4 b hb => F.greatest w _ (act (j := i) (by omega) h2.le hw) b (h.stores w _ _ (by omega) hb)
      just := fun w hw t _ h4 b hb => F.just w _ (act (j := i) (by omega) h2.le hw) b (h.stores w _ _ (by omega) hb)
      all := fun _ _ hD => Or.inl hD
      leads := fun j h3 h4 p₁ Q₁ hQ₁ X hX => by
        obtain ⟨w, hw⟩ := (T s le_rfl (by omega)).counted.someone _ (F.good (j + 1) (by omega) (by omega)).1.toOnTime
        exact (next S F W (by omega) (by omega) (by omega) hX w hw).trans (works.leader j (common S F W (by omega) (by omega) (by omega)) p₁ Q₁ hQ₁ w hw).le
      sourced := fun t h3 h4 u hu X hX => by
        rcases recent t u (grow.less _ _ (by omega) hu) X hX with ⟨t', h5, h6, h7⟩ | h5
        · exact ⟨X, le_rfl, signed_car S F W h1 h2.le (by omega) (by omega) h7⟩
        · exact ⟨Q.block, h5.trans (root hu (by omega)), Or.inl (votes i (by omega) h2.le)⟩
      there := fun j h3 h4 v hv D hD => by
        obtain ⟨w, hw⟩ := (T s le_rfl (by omega)).counted.someone _ (T j h3 h4).good.toOnTime
        obtain ⟨U, -, h5, h6⟩ := Stretch.lead S F W (j := j) (by omega) (by omega) ⟨w, hw, hD w hw⟩
        exact ⟨U, h.stores v _ _ (by omega) (h6 v (grow.signing.awake j 4 (by omega) (by omega) (by omega) hv)), h5⟩
      writes := fun j h3 h4 u hu D hD hD1 hD2 hr' => writes_quick (T j h3 h4.le) (T (j + 1) (by omega) h4) (grow.half j (by omega) (by omega)) grow.moves.finite (grow.signing.awake j 6 (by omega) le_rfl (by omega) hu)
        (vetoes S F W (by omega) (by omega) u) hD hD1 hD2 hr'
      tolerated := fun j h3 h4 u hu D hD => Today.tolerated_of h (grow.members j) (grow.half j (by omega) (by omega)) hD (grow.signing.awake j 5 (by omega) (by omega) (by omega) (grow.less _ _ (by omega) hu))
      early := fun j u l ⟨w, hw, hl⟩ => by
        obtain ⟨d, hd, hw⟩ : ∃ d, (d = 1 ∨ d = 2) ∧ w ∈ q u j d := (List.mem_append.1 hw).elim (fun h => ⟨1, Or.inl rfl, h⟩) fun h => ⟨2, Or.inr rfl, h⟩
        obtain ⟨N, hN, e1, -⟩ := hr.moments u j d hd w hw
        exact ⟨N, hl.trans e1, ⟨hN.blocks.1, hN.blocks.2.trans (h.stores u _ _ (by omega))⟩, hN.below, hN.climbs.2.trans ((h.climbs u (4 * j + d) (4 * j + 2) (by omega))), hN.pair⟩ }
  exact G.leaves hD0 le_rfl (by omega) (by omega) (fun j h3 h4 => votes j h3 (by omega)) hM (fun (h3 : f.height Q.block + 1 = M) J hJ => absurd (ht J hJ) (by omega)) (fun w hw t h3 => root hw (by omega)) (lead _ _ _ hQ') hQ' (by omega) (by omega)

omit S F W grow hz works [Finite V] in
/-- A lock moves back no further than to a block below it that the limits let the node cross. -/
theorem put_above {e : Fresh B} {l : Limits B} {Hs : Set (Lock B)} {L : Lock B} {D : B} (ht : Chain.Tree B) (fin : {a | a ≤ L.block}.Finite) (hL : L ∈ Hs) (hD : D ∈ l.cross) (h : D ≤ L.block) : ∃ M ∈ e.put l Hs, D ≤ M.block ∧ M.last = L.last := by
  unfold Fresh.put
  split
  · exact ⟨_, ⟨L, hL, rfl⟩, Today.le_highestUpTo ht fin h (Or.inl ⟨hD, h⟩), rfl⟩
  · exact ⟨L, hL, h, rfl⟩

/-- **Two slots after a sole leader a node holds a lock on its block**, or above it. -/
theorem raises (hk : 2 ≤ k) (hc : 2 ≤ c) {s p Q} (h0 : lo < s) (h1 : lo + k ≤ s + 1) (h2 : s + 2 ≤ n) (hQ : way.leads r s p Q) (hl : (p, Q) ∈ r.leaders (s + 1)) (hM : M ≤ f.height Q.block + 1) (ht : ∀ J, top = some J → f.height Q.block = M)
    {u} (hu : u ∈ r.up (s + 2) 4) : ∃ Y ∈ (level k c committee way (lim f K) dom q).holds r u (s + 2), Q.block ≤ Y := by
  classical
  have h := S.given.chain
  have hr := S.runs
  have st := F.start
  have votes := leader_votes S F W h0 h1 hQ
  have up := (leader_height S F W h0 h1 (by omega) hQ).1
  have hTop : Top f M top Q.block := (Nat.lt_or_ge (f.height Q.block) M).elim (fun h3 => Or.inr ⟨by omega, fun J hJ => absurd (ht J hJ) (by omega)⟩) fun h3 => Or.inl (by omega)
  have hD0 : Q.block ≠ ⊥ := fun h3 => by
    have := (h.proposes s p Q hl).2.1
    rw [h3] at this
    exact not_lt_bot this
  have T : ∀ j, s ≤ j → j ≤ n → Turn k c committee way (lim f K) dom q r j g := fun j h3 h4 => S.turn (F.good j (by omega) h4)
  have hu6 : u ∈ r.up (s + 1) 6 := F.counted (s + 1) (by omega) (by omega) hu
  have act : Acts r lo n u (4 * (s + 2) + 3) := .inl ⟨s + 2, by omega, h2, hu, rfl⟩
  -- the node counts and writes a lock
  obtain ⟨L, ⟨⟨N, hN, rfl⟩, hne⟩, hQL⟩ := writes_quick (T (s + 1) (by omega) (by omega)) (T (s + 2) (by omega) h2) (grow.half (s + 1) (by omega) (by omega)) grow.moves.finite hu6 (vetoes S F W (by omega) (by omega) u) hD0 (votes (s + 1) le_rfl (by omega)) (votes (s + 2) (by omega) h2)
    ((h.climbs u _ _ (by omega)).trans (root_top S F act hTop))
  -- its limits leave the leader's block where it is
  obtain ⟨w, hw⟩ := (T s le_rfl (by omega)).counted.someone _ (F.good (s + 1) (by omega) (by omega)).1.toOnTime
  obtain ⟨U, hU, h5, h6⟩ := Stretch.lead S F W (j := s + 1) (by omega) (by omega) ⟨w, hw, votes (s + 1) le_rfl (by omega) w hw⟩
  have fit : Q.block ∈ (lim f K u (4 * (s + 1) + 6)).cross := ⟨(h.climbs u _ _ (by omega)).trans (root_top S F act hTop), U,
    stop_before S F act (by omega) hU (h.stores u _ _ (by omega) (h6 u (h.before (s + 1) 4 6 (by omega) hu6))), h5⟩
  obtain ⟨R, hR, -⟩ := hN.2.2.2.1.1.1
  have hR : r.result u (s + 1) = some R := hR
  -- it binds in the next slot too
  have hlast : s + 1 + 2 ≤ N.last := by
    rw [hN.2.2.1]
    refine addsUp_after hk hc (n := s + 1 + 1 + k) fun M hM => ?_
    obtain ⟨M', hM', -, e1⟩ := store_from hM
    obtain ⟨M₀, hM₀, -, e2⟩ := count_older M' hM'
    have := stock_last M₀ (Or.inl (Or.inl hM₀))
    omega
  obtain ⟨M', hM', hle, e1⟩ := put_above (e := Fresh.fast k c way.moved) h.tree (grow.moves.finite _) (l := lim f K u (4 * (s + 1) + 6))
    (Hs := let T := (atCountBy way.ballot way.moved k c committee (lim f K) q r u (s + 1)).stored (lim f K u (4 * (s + 1) + 6))
      {L ∈ Lock.backTo (fun X => ∀ M ∈ T.all, OneChain X M.block) '' (Today.locks count committee k c).writes (s + 1) (fun i _ => r.notes u i) T.older | L.block ≠ ⊥}) ⟨⟨N, Or.inr hN, rfl⟩, hne⟩ fit hQL
  refine ⟨_, ⟨M', Or.inl (Or.inl ⟨?_, e1 ▸ hlast⟩), rfl⟩, hle⟩
  unfold Quick.counted
  dsimp only
  rw [ite_eq_right (show ¬ r.result u (s + 1) = none by rw [hR]; exact nofun)]
  exact Or.inr hM'
end Stretch

/-- **What the count of the reset asks of a stretch** (`Today.Stretches`), for the level with early confirmation and any way. Nothing is asked of a node that is not up. -/
theorem Ground.stretches {rank : B → Nat} {X n : Nat} {o : Outcome V B} (S : Ground k c g H committee way dom r f justified K honest q) [works : way.Works k c committee (lim f K) dom q r]
    (W : Votes (wider k c committee way (lim f K) dom q) (lim f K) dom r) (builds : ∀ s p H X, way.ballot.builds s p H X → H ≤ X) (lead : ∀ s p Q, way.leads r s p Q → (p, Q) ∈ r.leaders (s + 1)) (hk : 2 ≤ k) (hc : 2 ≤ c)
    {L₀ F₀ : B → Set (V × Nat × B)} {honest' : Nat → Set V} {enough tested : B → Set V → Prop}
    (rules : ({ f with leaving := L₀, finalizing := F₀ } : Record V B).Rules enough) (tied : Backed { f with leaving := L₀, finalizing := F₀ } justified K (wayLocks k c committee way dom f K q r).holds r enough)
    (grow : BackedGrowing committee (wayLocks k c committee way dom f K q r) r { f with leaving := L₀, finalizing := F₀ } justified K honest' e enough tested g z)
    (D : Settling rank (wayLocks k c committee way dom f K q r) r f justified K honest' e o g H X n)
    (good : ∀ i, g ≤ i → i ≤ n → (q.outcome (wider k c committee way (lim f K) dom q) r).good i) (hz : 4 * n + 6 ≤ z) (h6 : 6 + e.wait + e.way ≤ 4 * e.timeout) (h8 : 8 + e.wait ≤ 4 * e.timeout) :
    Today.Stretches (way.led r (q.outcome (level k c committee way (lim f K) dom q) r)) r f justified ((level k c committee way (lim f K) dom q).holds r) g H (settleSlots k) e.timeout n := by
  have hr := S.runs
  obtain ⟨v₀⟩ : Nonempty V := (Nat.card_pos_iff.1 (by have := S.few; omega)).1
  have left : ∀ b h J, justified b = some (h, J) → h < f.height b := fun b h J hJ => (justified_left grow tied v₀ _ b le_rfl h J hJ).1
  -- the frame, and the height of a leader's block in it
  have frame : ∀ x s s', g + k + 1 ≤ s → s' ≤ n → Level r f justified x s → ¬ Level r f justified (x + 1) s' → ∀ i, s + k ≤ i → i + 2 ≤ s' →
      ∃ top, Stretch k g (wider k c committee way (lim f K) dom q) r f justified K q (s + 1) s' (x / 2) top ∧ ∀ i, s + k ≤ i → i + 2 ≤ s' → ∀ p Q, way.leads r i p Q →
        x / 2 ≤ f.height Q.block + 1 ∧ (∀ J, top = some J → f.height Q.block = x / 2) ∧ (x % 2 = 1 → f.height Q.block = x / 2) := by
    intro x s s' h1 h2 lo hi i₀ h3 h4
    have good' : ∀ i, g ≤ i → i ≤ s' → (q.outcome (wider k c committee way (lim f K) dom q) r).good i := fun i h5 h6 => good i h5 (by omega)
    obtain ⟨top, F⟩ := S.stretch_of_levels (rank := rank) good' left (by omega) (by omega) (by omega) lo hi (fun i h5 h6 v hv => D.counted i h5 (by omega) v hv)
      (fun v t v' t' h5 h6 => D.agree v t v' t' (by omega) (by omega)) (fun v t h5 => D.finalized v t (by omega)) fun v t => (D.pairs v t).1
    refine ⟨top, F, fun i h3 h4 p Q hQ => ?_⟩
    have hl := lead i p Q hQ
    have hp := (S.given.chain.proposes i p Q hl).1
    obtain ⟨h5, h6⟩ := F.leader_top S W builds (rank := rank) (by omega) (by omega) (by omega) hQ hl (D.lifts i (by omega) (by omega) p Q hl) (D.pairs p _).1
      (D.finalized p _ (by omega)) fun b hb b' hb' => D.agree p _ p _ (by omega) (by omega) b hb b' hb'
    refine ⟨h5, h6, fun hx => ?_⟩
    have act : Acts r (s + 1) s' p (4 * i + 3) := .inl ⟨i, by omega, by omega, hp, rfl⟩
    obtain ⟨l1, l2⟩ := S.acts_level good' left (by omega) lo hi (fun i h5 h6 v hv => D.counted i h5 (by omega) v hv) act
    obtain ⟨b, hb, h, J, h7, hJ⟩ := Lev.paired l1 l2 hx
    exact h6 J (F.just p _ act b hb h J hJ h7)
  refine ⟨fun x s s' h1 h2 lo hi i h3 h4 p Q hQ => ?_, fun x s s' h1 h2 lo hi i h3 p Q hQ i' h4 h5 p' Q' hQ' => ?_, fun x s s' h1 h2 lo hi i h3 h4 p Q hQ hh => ?_⟩
  · obtain ⟨top, -, h⟩ := frame x s s' h1 h2 lo hi i h3 h4
    obtain ⟨h5, -, h6⟩ := h i h3 h4 p Q hQ
    omega
  · have h3 : s + k ≤ i := h3
    obtain ⟨top, F, h⟩ := frame x s s' h1 h2 lo hi i h3 (by omega)
    obtain ⟨h7, h9, -⟩ := h i h3 (by omega) p Q hQ
    exact F.leaves S W grow (by omega) rules tied lead D.recent h6 h8 (by omega) (by omega) h4 (by omega) hQ hQ' h7 h9
  · have h3 : s + k ≤ i := h3
    obtain ⟨top, F, h⟩ := frame x s s' h1 h2 lo hi i h3 h4
    obtain ⟨h7, h9, -⟩ := h i h3 h4 p Q hQ
    -- somebody is up at the end of the stretch
    obtain ⟨u, hu⟩ : ∃ u, u ∈ r.up s' 4 := by
      by_contra hno
      exact hi fun v hv => absurd ⟨v, hv⟩ hno
    have hu : u ∈ r.up (i + 2) 4 := h4.eq_or_lt.elim (fun h => h ▸ hu) fun h => S.given.chain.before _ 4 5 (by omega) (S.given.chain.before _ 5 6 (by omega) (up_later S.given.chain.before (lo := g) (n := s') (fun i h5 h6 v hv => D.counted i h5 (by omega) v hv) (by omega) h le_rfl hu))
    obtain ⟨Y, hY, h10⟩ := F.raises S W grow (by omega) hk hc (by omega) (by omega) h4 hQ (lead i p Q hQ) h7 h9 hu
    exact ⟨u, Y, hY, hh.trans_le (hr.tied.grows _ _ h10)⟩
end

end Consensus.Layers.Optimistic

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Optimistic.Ground.stretches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Optimistic.Ground.stretches
end
