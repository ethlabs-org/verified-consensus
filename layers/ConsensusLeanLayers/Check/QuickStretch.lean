module
public import ConsensusLeanLayers.Check.QuickRecovery

public section

/-! # A slot of a stretch in which the frame stays

Not part of the design and not measured.

After a disturbance nodes may know greater heights than before for a while. Between two such
changes the *frame* stays: whenever a node acts it knows the same greatest height `M`, and goes by
the same pair right below it, if any. Then every vote is for a block that lies below a stop, a stop
is one for all nodes that have it (`Top`), and no root is against it. So nothing that was firm in
the stretch is lost again (`fol`), and after `k` slots nodes follow all that they go by:
`Stretch.common`, for which `Way.Works.leader` asks. Nobody's block need be above the old heights.

One argument serves all locks: a lock is on a firm block, and firm blocks of one slot are on one
chain. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Optimistic

open Chain Finality Framed Relation

/-! ## What a vote says of finality -/

section
variable {B : Type} [PartialOrder B] {L : Limits B} {D locks : Set B} {g : Guide B} {H : B}

theorem step_cross {X Y : B} (h : ReflTransGen g.Step X Y) : Y = X ∨ Y ∈ g.cross := h.cases_tail.imp (fun h => h) fun ⟨_, _, h⟩ => h.1.2.1
/-- The end of a walk fits the limits, if the locks do. -/
theorem end_fits (hc : g.cross = (L.inside D).cross) (fit : ∀ X ∈ locks, L.Fits X) (hH : g.IsEnd (insert L.root locks) H) : L.Fits H := by
  obtain ⟨X, hX, hw, -⟩ := hH
  rcases step_cross hw with rfl | h
  · exact hX.1.elim (fun h => Or.inr h.le) (fit H)
  · exact Or.inl (inside_sub (hc ▸ h))
/-- **A walk that starts below a stop in `D` ends at a stop.** -/
theorem end_stop (hc : g.cross = (L.inside D).cross) (hs : g.stop = (L.inside D).stop) (hf : L.cross.Finite) {X : B} (hw : ReflTransGen g.Step X H) (he : g.children H = ∅) (hX : X ∈ (L.inside D).cross) : H ∈ (L.inside D).stop := by
  have hHc : H ∈ (L.inside D).cross := (step_cross hw).elim (fun h => h ▸ hX) fun h => hc ▸ h
  by_contra hHs
  obtain ⟨h2, U', hU', hHU⟩ := hHc
  obtain ⟨E, hcov, hEU⟩ := cover ((hf.subset inside_sub).subset fun E (h : H < E ∧ E ≤ U') => ⟨h2.trans h.1.le, U', hU', h.2⟩) (hHU.lt_of_ne fun e => hHs (e ▸ hU'))
  exact (he ▸ (⟨hcov, hc ▸ ⟨h2.trans hcov.1.le, U', hU', hEU⟩, fun h => absurd (hs ▸ h) hHs⟩ : E ∈ g.children H) : E ∈ (∅ : Set B)).elim
/-- So a head is at a stop, if each lock lies below a stop in `D`. -/
theorem end_stands (hc : g.cross = (L.inside D).cross) (hs : g.stop = (L.inside D).stop) (hf : L.cross.Finite) (hup : ∀ W ∈ L.stop, L.root ≤ W) (some : ∃ U ∈ L.stop, U ∈ D)
    (low : ∀ X ∈ locks, ∃ U ∈ L.stop, U ∈ D ∧ X ≤ U) (hH : g.IsEnd (insert L.root locks) H) : H ∈ L.stop := by
  obtain ⟨X, hX, hw, he⟩ := hH
  obtain ⟨U, hU, hUD⟩ := some
  obtain ⟨U, hU, hUD, hXU⟩ : ∃ U ∈ L.stop, U ∈ D ∧ X ≤ U := hX.1.elim (fun e => ⟨U, hU, hUD, e ▸ hup U hU⟩) (low X)
  exact (end_stop hc hs hf hw he ⟨hX.2 (Or.inl rfl), U, ⟨hU, fun _ => hUD⟩, hXU⟩).1
/-- **It extends what lies below all stops in `D`**, if there are any and no lock is against it. -/
theorem end_beyond (ht : Chain.Tree B) (hc : g.cross = (L.inside D).cross) (hs : g.stop = (L.inside D).stop) (hf : L.cross.Finite) (hup : ∀ W ∈ L.stop, L.root ≤ W) {R : B}
    (one : ∀ X ∈ locks, OneChain R X) (some : ∃ U ∈ L.stop, U ∈ D) (all : ∀ U ∈ L.stop, U ∈ D → R ≤ U) (hH : g.IsEnd (insert L.root locks) H) : R ≤ H := by
  obtain ⟨X, hX, hw, he⟩ := hH
  obtain ⟨U, hU, hUD⟩ := some
  have hRX := hX.2 (Or.inl rfl)
  have h1 : OneChain R X := hX.1.elim (fun e => ht _ _ U (all U hU hUD) (e ▸ hup U hU)) (one X)
  refine h1.elim (·.trans (walk_le hw)) fun h1 => ?_
  have hXc : X ∈ (L.inside D).cross := ⟨hRX, U, ⟨hU, fun _ => hUD⟩, h1.trans (all U hU hUD)⟩
  have hHs := end_stop hc hs hf hw he hXc
  exact all H hHs.1 (hHs.2 ⟨U, hU, hUD⟩)
end

section
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c g H : Nat} {committee : Nat → Set V} {way : Way V B} {dom : V → Nat → Set B}
  {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Set V} {q : Quick V B}

/-- **What a vote says of finality.** It holds for each way of today, at any time. -/
structure Votes (P : Parts V B) (Φ : V → Nat → Limits B) (dom : V → Nat → Set B) (r : Run V B) : Prop where
  /-- It is for a block that the voter may cross, or for one below its root. -/
  fits : ∀ s, ∀ w ∈ r.voters (s + 1), (Φ w (4 * s + 5)).Fits (r.vote (s + 1) w)
  /-- It extends what lies below all stops that the voter had in time, if there are any and no lock is against it. -/
  beyond : ∀ s, ∀ w ∈ r.voters (s + 1), ∀ R, (∀ X ∈ r.locks P w (s + 1), OneChain R X) → (∃ U ∈ (Φ w (4 * s + 5)).stop, U ∈ dom w s) →
    (∀ U ∈ (Φ w (4 * s + 5)).stop, U ∈ dom w s → R ≤ U) → R ≤ r.vote (s + 1) w
  /-- It extends a stop, if the voter had one in time, and one above each of its locks. -/
  stands : ∀ s, ∀ w ∈ r.voters (s + 1), (∃ U ∈ (Φ w (4 * s + 5)).stop, U ∈ dom w s) → (∀ X ∈ r.locks P w (s + 1), ∃ U ∈ (Φ w (4 * s + 5)).stop, U ∈ dom w s ∧ X ≤ U) →
    ∃ U ∈ (Φ w (4 * s + 5)).stop, U ≤ r.vote (s + 1) w
  /-- What a voter looks among came before the freeze or belongs to a proposal. -/
  among : ∀ v s, ∀ D ∈ dom v s, D ∈ r.has v (4 * s + 3) ∨ ∃ Q ∈ r.received (s + 1) v, D ≤ Q.block ∨ Q.block ≤ D ∨ ∀ u t, Q.parent ∈ r.has u t → D ∈ r.has u t

/-- It holds for the walk of today. -/
theorem Given.walk_votes {rank : B → Nat} {Φ : V → Nat → Limits B} {lo : Nat} (G : Given k c committee rank Φ r.domain q r lo) (hup : ∀ v t, ∀ W ∈ (Φ v t).stop, (Φ v t).root ≤ W) : Votes (wide k c committee rank Φ r.domain q) Φ r.domain r := by
  have ends : ∀ s, ∀ w ∈ r.voters (s + 1), ∃ H, (byScore count rank (forHead Φ r.domain w s (4 * s + 5)).cross (forHead Φ r.domain w s (4 * s + 5)).stop s (r.view twoProposals w s)).IsEnd
      (insert (Φ w (4 * s + 5)).root ((wide k c committee rank Φ r.domain q).binds r w s (r.view twoProposals w s))) H ∧ ((∃ Q ∈ r.open (wide k c committee rank Φ r.domain q) w s, r.vote (s + 1) w = Q.block ∧ H ≤ Q.block) ∨ r.vote (s + 1) w = H) := fun s w hw => by
    obtain ⟨H, hH, hp, -⟩ := G.chain.votes s w hw
    refine ⟨H, ?_, hp.imp (fun ⟨Q, hQ, h1, h2⟩ => ⟨Q, hQ, h2, h1 ▸ (G.chain.onParent _ _ Q hQ.1).1.le⟩) fun h => h.2⟩
    rw [← forHead_root (Φ := Φ) (dom := r.domain) (v := w) (s := s)]
    exact hH
  refine ⟨fun s w hw => ?_, fun s w hw R one h1 h2 => ?_, fun s w hw h1 low => ?_, fun v s D hD => hD.2.imp_right fun ⟨Q, hQ, h⟩ => ⟨Q, hQ, Or.inl h⟩⟩
  · obtain ⟨H, hH, ⟨Q, hQ, h, -⟩ | h⟩ := ends s w hw
    · exact Or.inl (forHead_sub (dom := r.domain) (s := s) (h ▸ hQ.2))
    · rw [h]
      exact end_fits (congrArg Limits.cross forHead_vote) (G.binds_fit w s (r.view twoProposals w s)) hH
  · obtain ⟨H, hH, hv⟩ := ends s w hw
    have h3 : R ≤ H := end_beyond G.chain.tree (congrArg Limits.cross forHead_vote) (congrArg Limits.stop forHead_vote) (G.finite w _) (hup w _) (fun X hX => one X (by rw [Run.locks, used_view (G.chain.joined s hw)]; exact hX)) h1 h2 hH
    exact h3.trans (hv.elim (fun ⟨Q, _, h, h4⟩ => h ▸ h4) fun h => h.ge)
  · obtain ⟨H, hH, hv⟩ := ends s w hw
    exact ⟨H, end_stands (congrArg Limits.cross forHead_vote) (congrArg Limits.stop forHead_vote) (G.finite w _) (hup w _) h1 (fun X hX => low X (by rw [Run.locks, used_view (G.chain.joined s hw)]; exact hX)) hH,
      hv.elim (fun ⟨Q, _, h, h4⟩ => h ▸ h4) fun h => h.ge⟩

/-! ## Locks and a firm block, whatever finality says -/

/-- A voter is behind what is found in a good slot. -/
theorem Turn.solid_behind {Φ : V → Nat → Limits B} [works : way.Works k c committee Φ dom q r] {s lo : Nat} (T : Turn k c committee way Φ dom q r s lo) {X : B} (hX : Carried (wider k c committee way Φ dom q) q r s X ∨ r.Found s X) : ∃ x ∈ r.voters s, X ≤ r.vote s x :=
  hX.elim T.behind fun hX =>
    have ⟨y, _, hR, _⟩ := id hX
    have hy := T.chain.before s 5 6 (by omega) (awake_of T.chain hR)
    have keep := fun d (h : d ≤ 5) => T.chain.keeps s 5 (by omega) y hy d h
    T.wins_behind (S := full (r.seen y s 5) 0) (T.found_wins hX hy ⟨keep 3 (by omega), backed_of le_rfl, fun _ _ h _ _ => keep 3 (by omega) h⟩) le_rfl (backed_of le_rfl) fun x hx => keep 2 (by omega) (T.good.arrive x hx y (T.chain.before s 2 5 (by omega) hy))

namespace Ground
variable (S : Ground k c g H committee way dom r f justified K honest q) [works : way.Works k c committee (lim f K) dom q r]
include S

/-- **No lock is against a firm block** `X` once a node has voted after it, if its root was not against `X` at that vote, and all votes of later slots extend `X`. -/
theorem lock_free {t v j X} (hjt : j ≤ t) (hf : Firm k committee r q j X) (hg : g ≤ j) (hk : ∀ i ≤ j, j < i + k → r.Found i X → g ≤ i)
    (hs : ∀ i, g ≤ i → i ≤ t → (q.outcome (wider k c committee way (lim f K) dom q) r).good i) (root : OneChain X (K v (4 * j + 5)).root)
    (later : ∀ i, j < i → i ≤ t → (r.outcome (wider k c committee way (lim f K) dom q)).AllVoteFor i X) (hv : v ∈ r.up j 5) :
    ∀ L ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v t ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v t)).older, OneChain X L.block := by
  have ht := S.given.chain.tree
  have one : ∀ i, g ≤ i → i ≤ t → Carried (wider k c committee way (lim f K) dom q) q r i X ∨ r.Found i X → ∀ {Y}, Carried (wider k c committee way (lim f K) dom q) q r i Y ∨ r.Found i Y → OneChain X Y := fun i h1 h2 hX _ hY =>
    (S.turn (hs i h1 h2)).solid_one hX hY
  -- if the node gives up locks against `X` at its vote after slot `j`, it has none later
  have go : (∀ M : Lock B, OneChain X ((((Today.locks count committee k c).within (lim f K))).moves v j (r.used way.ballot v j) M).block) → ∀ L ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v t ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v t)).older, OneChain X L.block := by
    intro h0
    suffices key : ∀ m, j ≤ m → m ≤ t → ∀ L ∈ ((Quick.after (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v m ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) v m)).older, OneChain X L.block from key t hjt le_rfl
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _ L hL
      obtain ⟨M, rfl, -⟩ := S.after_voted hv hL
      exact h0 M
    | succ m hm ih =>
      intro hmt L hL
      obtain ⟨M, hM, h1, -⟩ := after_older L hL
      refine one_down ht (?_ : OneChain X M.block) le_rfl h1
      have hX : Carried (wider k c committee way (lim f K) dom q) q r m X ∨ r.Found m X := hm.eq_or_lt.elim (fun h => h ▸ hf.solid) fun h => Or.inl (Or.inl (later m h (by omega)))
      rcases S.succ_from hM with ⟨N, hN, h2⟩ | h2 | h2
      · exact one_down ht (ih (by omega) N hN) le_rfl h2
      · exact one m (by omega) (by omega) hX (Or.inl (Or.inr h2))
      · exact one m (by omega) (by omega) hX (Or.inr h2)
  have T := S.turn (hs j hg hjt)
  rcases hf with ⟨u, R, hR, hXR, hh | hr⟩ | hf
  · exact go fun M => S.moved_one (L := r.used way.ballot v j) root fun h => S.give_half T (awake_of S.given.chain hR) hv h hh M
  · -- it was found in `k` slots, and meets the other lock in one of them or later
    intro L hL
    obtain ⟨M, hM, h1, -⟩ := after_older L hL
    refine one_down ht (?_ : OneChain X M.block) le_rfl h1
    obtain ⟨-, i, h1, h2, h3⟩ := stock_firm hM
    rcases Nat.lt_or_ge j i with h | h
    · exact one i (by omega) (by omega) (Or.inl (Or.inl (later i h (by omega)))) h3.solid
    · have hi := hr i h (by omega)
      exact one i (hk i h (by omega) hi) (by omega) (Or.inr hi) h3.solid
  · have hv3 := S.given.chain.before j 3 5 (by omega) hv
    have e : r.used way.ballot v j = r.view way.ballot v j := used_view (P := (wider k c committee way (lim f K) dom q)) hv
    exact go fun M => S.moved_one (L := r.used way.ballot v j) root fun h => S.give_quick T hf hv3 (d := 5) (e ▸ sees_of S.given.chain Set.subset_union_left Set.subset_union_left (view_le S.given.chain hv) (by omega) h) M
end Ground

/-! ## A stretch -/

/-- A head may stop at a block of this kind, if a node knows it: it has the greatest height `M`, or it is one behind and extends `top`. -/
@[expose] def Top (f : Record V B) (M : Nat) (top : Option B) (C : B) : Prop := f.height C = M ∨ f.height C + 1 = M ∧ ∀ J, top = some J → J ≤ C

/-- Node `v` acts at time `t` in the slots from `lo` to `n`: it freezes what it has of a slot, it votes in the next slot, or it proposes there and somebody votes after that. -/
@[expose] def Acts (r : Run V B) (lo n : Nat) (v : V) (t : Nat) : Prop := (∃ i, lo ≤ i ∧ i ≤ n ∧ v ∈ r.up i 4 ∧ t = 4 * i + 3) ∨ (∃ i, lo ≤ i + 1 ∧ i < n ∧ v ∈ r.up i 5 ∧ t = 4 * i + 5) ∨
  ∃ i, lo ≤ i ∧ i < n ∧ v ∈ r.up i 4 ∧ t = 4 * i + 4 ∧ ∃ w ∈ r.voters (i + 1), w ∉ r.early (i + 1)

/-- Who is up late in a stretch was up for each count before, if who is up in a slot was up for the count of the slot before. -/
theorem up_later (before : ∀ s d d', d ≤ d' → r.up s d' ⊆ r.up s d) {lo n : Nat} (c : ∀ i, lo ≤ i → i < n → r.up (i + 1) 4 ⊆ r.up i 6) {i s : Nat} (h1 : lo ≤ i) (h2 : i < s) (h3 : s ≤ n) : r.up s 4 ⊆ r.up i 6 := by
  induction s, (show i + 1 ≤ s from h2) using Nat.le_induction with
  | base => exact c i h1 h3
  | succ m hm ih => exact fun v hv => ih hm (by omega) (before m 4 6 (by omega) (c m (by omega) (by omega) hv))

/-- **The frame stays** from slot `lo` to slot `n`: nodes know the same greatest height `M` whenever they act, and go by the same block `top` justified right below it, if any. -/
structure Stretch (k g : Nat) (P : Parts V B) (r : Run V B) (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B) (q : Quick V B) (lo n M : Nat) (top : Option B) : Prop where
  start : g + k ≤ lo + 1 ∧ g < lo ∧ lo ≤ n
  good : ∀ i, g ≤ i → i ≤ n → (q.outcome P r).good i
  greatest : ∀ v t, Acts r lo n v t → ∀ b ∈ r.has v t, f.height b ≤ M
  reached : ∀ v t, Acts r lo n v t → ∃ b ∈ r.has v t, f.height b = M
  just : ∀ v t, Acts r lo n v t → ∀ b ∈ r.has v t, ∀ h J, justified b = some (h, J) → h + 1 = M → top = some J
  final : ∀ v t, Acts r lo n v t → ∀ b ∈ r.has v t, ∀ h F, f.final b = some (h, F) → h + 1 = M → top = some F
  pair : ∀ v t, Acts r lo n v t → ∀ J, top = some J → ∃ h, h + 1 = M ∧ (K v t).justified = some (h, J)
  /-- Who is up until the end of a slot was up until the count of the slot before. -/
  counted : ∀ i, lo ≤ i + 1 → i < n → r.up (i + 1) 4 ⊆ r.up i 6
namespace Stretch
variable {lo n M : Nat} {top : Option B} (S : Ground k c g H committee way dom r f justified K honest q) [works : way.Works k c committee (lim f K) dom q r] (F : Stretch k g (wider k c committee way (lim f K) dom q) r f justified K q lo n M top)
include S F

/-- No root of a node that acts is against such a block. -/
theorem root_top {w t C} (hw : Acts r lo n w t) (hC : Top f M top C) : (K w t).root ≤ C := by
  rcases S.runs.tied.root w t with h | ⟨b, hb, h, hF⟩
  · rw [h]; exact bot_le
  have h1 := (S.runs.finality.finalize b h _ hF).2.1
  have h2 := F.greatest w t hw b hb
  rcases hC with hC | ⟨hC, hJ⟩
  · exact (S.final_on hF (by omega)).1
  · rcases Nat.lt_or_ge h (f.height C) with h3 | h3
    · exact (S.final_on hF h3).1
    · exact hJ _ (F.final w t hw b hb h _ hF (by omega))

/-- **A node may stop at the blocks of this kind that it has**, at any time before it acts. -/
theorem stop_before {w t t' C} (hw : Acts r lo n w t') (ht : t ≤ t') (hC : Top f M top C) (hk : C ∈ r.has w t) : C ∈ (lim f K w t).stop := by
  have same := S.runs.tied.same w t
  have st := S.given.chain.stores w t t' ht
  refine ⟨same ▸ hk, (S.given.chain.climbs w t t' ht).trans (root_top S F hw hC), ?_⟩
  rcases hC with hC | ⟨hC, hJ⟩
  · exact Or.inl fun b hb => (F.greatest w t' hw b (st (same ▸ hb))).trans hC.ge
  · refine Or.inr ⟨fun b hb => (F.greatest w t' hw b (st (same ▸ hb))).trans hC.ge, fun J h => ?_⟩
    obtain ⟨b, hb, h1⟩ := S.runs.tied.pair w t _ h
    exact hJ J (F.just w t' hw b (st hb) _ J h1 hC)
/-- **A node that acts may stop at the blocks of this kind that it has**, and nowhere else. -/
theorem stop_of {w t C} (hw : Acts r lo n w t) (hC : Top f M top C) (hk : C ∈ r.has w t) : C ∈ (lim f K w t).stop := stop_before S F hw le_rfl hC hk
theorem top_of {v t C} (hv : Acts r lo n v t) (hC : C ∈ (lim f K v t).stop) : Top f M top C := by
  have same := S.runs.tied.same v t
  obtain ⟨h3, -, h4⟩ := hC
  have h5 := F.greatest v t hv C (same ▸ h3)
  obtain ⟨b, hb, h6⟩ := F.reached v t hv
  rcases h4 with h4 | ⟨h4, h7⟩
  · have := h4 b (same ▸ hb); exact Or.inl (by omega)
  · have := h4 b (same ▸ hb)
    rcases Nat.lt_or_ge (f.height C) M with h8 | h8
    · refine Or.inr ⟨by omega, fun J hJ => ?_⟩
      obtain ⟨h, h9, h10⟩ := F.pair v t hv J hJ
      exact h7 J (by rw [h10]; congr 2; omega)
    · exact Or.inl (by omega)
theorem above {C D} (hC : Top f M top C) (hCD : C ≤ D) (hD : f.height D ≤ M) : Top f M top D := by
  have h := S.runs.tied.grows _ _ hCD
  rcases hC with hC | ⟨hC, hJ⟩
  · exact Or.inl (by omega)
  · rcases Nat.lt_or_ge (f.height D) M with h1 | h1
    · exact Or.inr ⟨by omega, fun J h => (hJ J h).trans hCD⟩
    · exact Or.inl (by omega)

variable (W : Votes (wider k c committee way (lim f K) dom q) (lim f K) dom r)
include W

/-- **Whatever is voted for in a stretch lies below a stop that all have in time.** -/
theorem lead {j X} (hj : lo ≤ j) (hn : j ≤ n) (hX : ∃ x ∈ r.voters j, X ≤ r.vote j x) : ∃ U, Top f M top U ∧ X ≤ U ∧ ∀ v ∈ r.up j 4, U ∈ r.has v (4 * j + 2) := by
  have st := F.start
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨x, hx, hX⟩ := hX
  have hxi := S.given.chain.joined i hx
  have ux : Acts r lo n x (4 * i + 5) := .inr (.inl ⟨i, hj, by omega, hxi, rfl⟩)
  obtain ⟨U, hU, h1⟩ : ∃ U ∈ (lim f K x (4 * i + 5)).stop, r.vote (i + 1) x ≤ U := by
    rcases W.fits i x hx with ⟨-, h⟩ | h
    · exact h
    · obtain ⟨b, hb, h2⟩ := F.reached x _ ux
      exact ⟨b, stop_of S F ux (Or.inl h2) hb, h.trans (root_top S F ux (Or.inl h2))⟩
  have hT := top_of S F ux hU
  refine ⟨U, hT, hX.trans h1, fun v hv => ?_⟩
  have hr := root_top S F (.inl ⟨i + 1, hj, hn, hv, rfl⟩) hT
  exact ((F.good i (by omega) (by omega)).1.relay 5 (by omega) le_rfl x hxi v (F.counted i hj (by omega) hv) (by omega)).2 U (S.runs.tied.same x _ ▸ hU.1) ((S.given.chain.climbs v _ _ (by omega)).trans hr)

theorem solid_lead {j X} (hj : lo ≤ j) (hn : j ≤ n) (hX : Carried (wider k c committee way (lim f K) dom q) q r j X ∨ r.Found j X) : ∃ U, Top f M top U ∧ X ≤ U ∧ ∀ v ∈ r.up j 4, U ∈ r.has v (4 * j + 2) := by
  have st := F.start
  have T := S.turn (F.good j (by omega) hn)
  exact lead S F W hj hn (T.solid_behind hX)

/-- **All votes of the next slot extend what is carried or found**, if no lock from before the slot is against it. -/
theorem vote_on {t X} (hj : lo ≤ t) (hn : t < n) (hC : Carried (wider k c committee way (lim f K) dom q) q r t X ∨ r.Found t X)
    (locks : ∀ w ∈ r.voters (t + 1), ∀ Y ∈ r.locks (wider k c committee way (lim f K) dom q) w (t + 1), OneChain X Y ∨ ∃ E ∈ q w (t + 1) 1, Y ≤ E.block) : (r.outcome (wider k c committee way (lim f K) dom q)).AllVoteFor (t + 1) X := by
  have st := F.start
  have T := S.turn (F.good t (by omega) hn.le)
  obtain ⟨U, hT, hXU, hU⟩ := solid_lead S F W hj hn.le hC
  have act : ∀ {w}, w ∈ r.up t 5 → Acts r lo n w (4 * t + 5) := fun h => .inr (.inl ⟨t, by omega, hn, h, rfl⟩)
  have root : ∀ {w}, w ∈ r.up t 5 → OneChain X (K w (4 * t + 5)).root := fun h => S.given.chain.tree _ _ U hXU (root_top S F (act h) hT)
  refine T.vote hC (fun w hw => root hw) (fun w hw _ => ?_) locks
  have hw := S.given.chain.joined t hw
  have h1 := S.given.chain.stores w (4 * t + 2) (4 * t + 3) (by omega) (hU w (S.given.chain.before t 4 5 (by omega) hw))
  exact (root hw).symm.imp (fun h => ⟨h, U, ⟨stop_of S F (act hw) hT (S.given.chain.stores w _ _ (by omega) h1), fun _ => S.given.domain.frozen w t h1⟩, hXU⟩) id

/-- **All votes in a stretch extend what was firm in one of its slots.** No waiting is needed for this. -/
theorem fol : ∀ s ≤ n, ∀ j < s, lo ≤ j → ∀ X, Firm k committee r q j X → (r.outcome (wider k c committee way (lim f K) dom q)).AllVoteFor s X := by
  have st := F.start
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro hn j hj hlo X hf
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have T := S.turn (F.good t (by omega) (by omega))
  have hC : Carried (wider k c committee way (lim f K) dom q) q r t X ∨ r.Found t X := (Nat.le_of_lt_succ hj).eq_or_lt.elim (fun h => h ▸ hf.solid) fun h => Or.inl (Or.inl (ih t (by omega) (by omega) j h hlo X hf))
  obtain ⟨U, hT, hXU, hU⟩ := solid_lead S F W (by omega) (by omega) hC
  have root : ∀ {w t'}, Acts r lo n w t' → OneChain X (K w t').root := fun h => S.given.chain.tree _ _ U hXU (root_top S F h hT)
  have up : ∀ {w i}, lo ≤ i → i < n → w ∈ r.up i 5 → Acts r lo n w (4 * i + 5) := fun h1 h2 h => .inr (.inl ⟨_, by omega, h2, h, rfl⟩)
  refine vote_on S F W (by omega) (by omega) hC fun w hw Y hY => ?_
  have hwt := S.given.chain.joined t hw
  have hs : ∀ i, g ≤ i → i ≤ t → (q.outcome (wider k c committee way (lim f K) dom q) r).good i := fun i h1 h2 => F.good i h1 (by omega)
  rcases S.voter_locks hwt hY with ⟨L, hL, rfl⟩ | h | h
  · have hwj : w ∈ r.up j 5 := (Nat.le_of_lt_succ hj).lt_or_eq.elim (fun h => S.given.chain.before j 5 6 (by omega) (up_later S.given.chain.before (lo := lo) (n := n) (fun i h1 h2 => F.counted i (by omega) h2) hlo h (by omega) (S.given.chain.before t 4 5 (by omega) hwt))) fun h => h ▸ hwt
    exact Or.inl (S.lock_free (Nat.le_of_lt_succ hj) hf (by omega) (fun i _ _ _ => by omega) hs (root (up hlo (by omega) hwj)) (fun i h1 h2 => ih i (by omega) (by omega) j h1 hlo X hf) hwj L hL)
  · exact Or.inl (T.solid_one hC (Or.inl (Or.inr h)))
  · exact Or.inr h

/-- **After `k` slots of a stretch nodes follow all that they go by.** Slot `lo` is the first of them. -/
theorem common {s} (h0 : lo < s) (h1 : lo + k ≤ s + 1) (h2 : s < n) : Common k c committee way (lim f K) dom q r s g := by
  have st := F.start
  have G := S.given
  have T := S.turn (F.good s (by omega) h2.le)
  -- a lock of slot `s` is from the stretch
  have older : ∀ {w L}, L ∈ ((Quick.stock (Today.locks count committee k c) (lim f K) (Fresh.fast k c way.moved) q way.ballot r) w s).older → Carried (wider k c committee way (lim f K) dom q) q r s L.block := fun hL =>
    let ⟨_, j, h3, h4, h5⟩ := stock_firm hL
    Or.inl (fol S F W s (by omega) j h3 (by omega) _ h5)
  have roots : ∀ {v t}, Acts r lo n v t → Carried (wider k c committee way (lim f K) dom q) q r s (K v t).root := fun {v t} hv => Or.inl fun w hw => by
    obtain ⟨i, rfl⟩ : ∃ i, s = i + 1 := ⟨s - 1, by omega⟩
    have hwi := G.chain.joined i hw
    have uw : Acts r lo n w (4 * i + 5) := .inr (.inl ⟨i, by omega, by omega, hwi, rfl⟩)
    obtain ⟨b, hb, h3⟩ := F.reached w (4 * i + 5) uw
    -- the locks of a voter fit its limits
    refine W.beyond i w hw _ (fun X hX => ?_) ?_ fun U hU _ => root_top S F hv (top_of S F uw hU)
    · rcases G.binds_fit w i _ X hX with ⟨-, U, hU, h⟩ | h
      · exact G.chain.tree _ _ _ (root_top S F hv (top_of S F uw hU)) h
      · exact G.chain.tree _ _ _ (root_top S F hv (Or.inl h3)) (h.trans (root_top S F uw (Or.inl h3)))
    · obtain ⟨U, hU, h4⟩ := F.reached w (4 * i + 3) (.inl ⟨i, by omega, by omega, G.chain.before i 4 5 (by omega) hwi, rfl⟩)
      have hU5 := G.chain.stores w _ (4 * i + 5) (by omega) hU
      exact ⟨U, stop_of S F uw (Or.inl h4) hU5, G.domain.frozen w i hU⟩
  have up : ∀ {p}, p ∈ r.up s 4 → (∃ w ∈ r.voters (s + 1), w ∉ r.early (s + 1)) → Acts r lo n p (4 * s + 4) := fun h h' => .inr (.inr ⟨s, by omega, h2, h, rfl, h'⟩)
  have uw : ∀ {w}, w ∈ r.voters (s + 1) → Acts r lo n w (4 * s + 5) := fun h => .inr (.inl ⟨s, by omega, h2, G.chain.joined s h, rfl⟩)
  refine ⟨T, fun p hp h => roots (up hp h), fun w hw => roots (uw hw), fun w hw X hX => ?_, fun w hw X hX => ?_, fun Z _ hx p hp w hw he => ?_⟩
  · rcases way_binds_from hX with ⟨Y, ⟨L, (hL | hL) | hL, rfl⟩ | ⟨E, hE, rfl⟩ | ⟨hs, -⟩, h⟩ | ⟨h, -⟩
    · exact T.down h (older hL)
    · obtain ⟨x, hx, h3, -⟩ := (stock_own s).2 L hL
      exact Or.inr ⟨w, x, hx, h.trans h3⟩
    · rw [stock_new] at hL; exact hL.elim
    · exact Or.inr ⟨w, E, hE, h⟩
    · exact absurd (S.given.few (s + 1) (T.from'.trans (Nat.le_succ s))) (not_lt.2 hs)
    · change 4 * s + 4 = 4 * s + 5 at h; omega
  · rcases S.voter_locks (G.chain.joined s hw) hX with ⟨L, hL, rfl⟩ | h | h
    · obtain ⟨L', hL', h3, -⟩ := after_older L hL
      exact Or.inl (T.down h3 (older hL'))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · -- where heads may stop
    have same := S.runs.tied.same
    have up := up hp ⟨w, hw, he⟩
    obtain ⟨U, hT, h3, hU⟩ := lead S F W (j := s) (by omega) h2.le hx
    refine ⟨⟨U, stop_of S F up hT (G.chain.stores p _ _ (by omega) (hU p hp)), h3⟩, fun C _ hC hk => stop_of S F (uw hw) (top_of S F up hC) hk, fun C _ hC hk => stop_of S F up (top_of S F (uw hw) hC) hk,
      fun C _ hC D hD hCD => ?_, fun C _ hC D hD hCD => ?_, fun _ => ⟨fun C hC => same p _ ▸ hC.1, T.rule.direct (s + 1) w, W.among w s⟩⟩
    · exact stop_of S F up (above S F (top_of S F up hC) hCD (F.greatest p _ up D hD)) hD
    · exact stop_of S F (uw hw) (above S F (top_of S F (uw hw) hC) hCD (F.greatest w _ (uw hw) D hD)) hD

/-- **What is carried stays so**: all votes of the next slot extend it. -/
theorem next {s X} (h0 : lo < s) (h1 : lo + k ≤ s + 1) (h2 : s < n) (hX : Carried (wider k c committee way (lim f K) dom q) q r s X) : (r.outcome (wider k c committee way (lim f K) dom q)).AllVoteFor (s + 1) X :=
  have T := common S F W h0 h1 h2
  vote_on S F W h0.le h2 (Or.inl hX) fun w hw Y hY => (T.locks w hw Y hY).imp_left (T.carried_one hX)

/-- What a node has locked when it counts the slot is carried, or it has just confirmed it early. -/
theorem vetoes {s} (h1 : lo + k ≤ s + 1) (h2 : s ≤ n) : ∀ w, ∀ X ∈ (wider k c committee way (lim f K) dom q).vetoes r w s, Carried (wider k c committee way (lim f K) dom q) q r s X ∨ ∃ E ∈ q.all w (s + 1), X ≤ E.block := by
  have st := F.start
  have T := S.turn (F.good s (by omega) h2)
  rintro w _ ⟨_, (hL | hL) | hL, rfl⟩ <;> obtain ⟨M, hM, h3, -⟩ := store_from hL
  · obtain ⟨N, hN, h4, -⟩ := count_older M hM
    obtain ⟨-, j, h5, h6, h7⟩ := stock_firm hN
    exact Or.inl (T.down (h3.trans h4) (Or.inl (fol S F W s h2 j h5 (by omega) _ h7)))
  · obtain ⟨N, hN, h4, -⟩ := count_recent M hM
    obtain ⟨x, hx, h5, -⟩ := (stock_own s).2 N hN
    exact Or.inl (Or.inr ⟨w, x, hx, (h3.trans h4).trans h5⟩)
  · obtain ⟨x, hx, h4, -⟩ := count_new M hM
    exact Or.inr ⟨x, hx, h3.trans h4⟩

/-- **The vote of a voter that confirmed nothing early extends a stop**, so the block is at height `M` or one behind. -/
theorem stands {s} (h0 : lo < s) (h1 : lo + k ≤ s + 1) (h2 : s < n) {w} (hw : w ∈ r.voters (s + 1)) (hq : q w (s + 1) 1 = []) : ∃ U, Top f M top U ∧ U ≤ r.vote (s + 1) w := by
  have T := common S F W h0 h1 h2
  have h := S.given.chain
  have hw5 := h.joined s hw
  have act : Acts r lo n w (4 * s + 5) := .inr (.inl ⟨s, by omega, h2, hw5, rfl⟩)
  have low : ∀ X, Carried (wider k c committee way (lim f K) dom q) q r s X → ∃ U ∈ (lim f K w (4 * s + 5)).stop, U ∈ dom w s ∧ X ≤ U := fun X hX => by
    obtain ⟨U, hU, h3, h4⟩ := lead S F W h0.le h2.le (T.behind hX)
    have h5 := h.stores w _ (4 * s + 3) (by omega) (h4 w (h.before s 4 5 (by omega) hw5))
    exact ⟨U, stop_of S F act hU (h.stores w _ _ (by omega) h5), S.given.domain.frozen w s h5, h3⟩
  obtain ⟨U, hU, h3⟩ := W.stands s w hw (let ⟨U, h3, h4, _⟩ := low _ (T.root' w hw); ⟨U, h3, h4⟩) fun X hX =>
    (T.locks w hw X hX).elim (low X) fun ⟨E, hE, _⟩ => by rw [hq] at hE; cases hE
  exact ⟨U, top_of S F act hU, h3⟩

/-- **The block of a sole leader is at the greatest height, or right behind it.** -/
theorem leader_height {s p Q} (h0 : lo < s) (h1 : lo + k ≤ s + 1) (h2 : s < n) (hQ : way.leads r s p Q) : f.height Q.block ≤ M ∧ M ≤ f.height Q.block + 1 := by
  have T := common S F W h0 h1 h2
  have ex := works.leader s T p Q hQ
  have st := F.start
  have T' := S.turn (F.good (s + 1) (by omega) h2)
  obtain ⟨w, hw, hq⟩ := T'.first_voter
  have grows := S.runs.tied.grows
  constructor
  · obtain ⟨U, hU, h3, -⟩ := lead S F W (j := s + 1) (by omega) h2 ⟨w, hw, le_rfl⟩
    have := grows _ _ h3
    rw [ex w hw] at this
    rcases hU with hU | ⟨hU, -⟩ <;> omega
  · obtain ⟨U, hU, h3⟩ := stands S F W h0 h1 h2 hw hq
    have := grows _ _ h3
    rw [ex w hw] at this
    rcases hU with hU | ⟨hU, -⟩ <;> omega
end Stretch
end

end Consensus.Layers.Optimistic
end
