module
public import ConsensusLeanLayers.Check.EpbsRun

public section

/-! # Runs of today's ePBS in which all voters vote alike

Not part of the design and not measured. Nodes 0 and 1 are honest and vote. A `Plan` says for which
place they vote in each slot, where their head is then, and which places and proposals they have. If
the plan is `Fair`, the run follows the rules. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayEpbs.Alike
open Chain Epbs Finality Framed Run Relation TodayEpbs Turns

structure Plan where
  /-- The vote of slot `s`. -/
  pick : Nat → Pl
  /-- The head of a voter in slot `s + 1`. -/
  hd : Nat → Pl
  has : Nat → Set Pl
  received : Nat → Set (Proposal N4 Pl)
  leaders : Nat → Set (N4 × Proposal N4 Pl)
  mail : Mail N4 Nat

namespace Plan
variable (p : Plan)

@[expose] def votes (s : Nat) : Votes N4 Pl := {x | x.1 ∈ half ∧ x.2 = p.pick s}
open Classical in
@[expose] noncomputable def run : Run N4 Pl where
  voters _ := half
  others _ := ∅
  up _ _ := half
  vote s _ := p.pick s
  seen _ s _ := p.votes s
  has _ t := p.has t
  root _ _ := ⊥
  early _ := ∅
  result v s := if v ∈ half then some (p.pick s) else none
  received s _ := p.received s
  leaders := p.leaders
@[expose] def K (_ : N4) (t : Nat) : Known Pl := ⟨p.has t, ⊥, none⟩
noncomputable abbrev G : Parts N4 Pl := lev id id 2 2 com record p.K p.run p.mail

/-- What a plan has to say. -/
structure Fair : Prop where
  keeps : ∀ {v s d d'}, d ≤ d' → p.mail v s d ⊆ p.mail v s d'
  mono : ∀ {t t'}, t ≤ t' → p.has t ⊆ p.has t'
  below : ∀ {t}, ∀ b ∈ p.has t, ∀ a ≤ b, a ∈ p.has t
  sub : ∀ {t}, p.has t ⊆ Has t
  missed : ∀ {t} {b : Nat}, (⟨b, .open⟩ : Pl) ∈ p.has t → (⟨b, .missed⟩ : Pl) ∈ p.has t
  genesis : ∀ t, ⊥ ∈ p.has t
  start : p.pick 0 = ⊥
  has_hd : ∀ {s t}, 4 * s + 1 ≤ t → p.hd s ∈ p.has t
  /-- The head is without a payload. Either the votes say so, or the voters settle this. -/
  side : ∀ s, (p.hd s).payload = .missed
  settled : ∀ s, p.hd s = p.pick s ∨ (p.pick s = top s ∧ p.hd s = ⟨s, .missed⟩ ∧
    ∀ v (S : Look N4 Pl), S.time = 4 * s + 5 ∨ S.time = 4 * s + 4 ∧ (p.leaders (s + 1)).Nonempty → ¬ Settles id id (ready p.run p.mail) v s S s)
  fits : ∀ s, (p.pick s).Fits id s
  next : ∀ s, (∃ Q ∈ p.received (s + 1), Q.parent = p.hd s ∧ p.pick (s + 1) = Q.block) ∨ (∀ Q ∈ p.received (s + 1), Q.parent ≠ p.hd s) ∧ p.pick (s + 1) = p.hd s
  offer : ∀ s, ∀ Q ∈ p.received s, 1 ≤ s ∧ Q.parent < Q.block ∧ Q.block = top s ∧ Q.block ∈ p.has (4 * s + 1) ∧ Q.votes = full (p.votes (s - 1)) (4 * (s - 1) + 4)
  leads : ∀ s, ∀ x ∈ p.leaders s, x.1 = 0 ∧ x.2 ∈ p.received s ∧ x.2.parent = p.hd (s - 1)

variable {p} (F : p.Fair)
include F

/-! ## Blocks and votes -/

theorem pick_hd (s) : p.pick s ≤ p.hd s := (F.settled s).elim (fun h => h.ge) fun h => by rw [h.1, h.2.1]; exact open_le.2 le_rfl
theorem hd_next (s) : p.hd s ≤ p.pick (s + 1) := (F.next s).elim (fun ⟨Q, h1, h2, h3⟩ => by rw [← h2, h3]; exact (F.offer _ Q h1).2.1.le) fun h => h.2.ge
theorem pick_mono {i j : Nat} (h : i ≤ j) : p.pick i ≤ p.pick j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((pick_hd F _).trans (hd_next F _))
theorem finite (t : Nat) : (p.has t).Finite := (has_finite t).subset F.sub
theorem has_pick {s t : Nat} (h : 4 * s + 1 ≤ t) : p.pick s ∈ p.has t := F.below _ (F.has_hd h) _ (pick_hd F s)

omit F in
theorem heard_all (s) : heard (p.votes s) = half := Set.ext fun _ => ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨p.pick s, h, rfl⟩⟩
omit F in
theorem twice_none (s) : votedTwice (p.votes s) = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h1, h2, h3⟩ => h3 (h1.2.trans h2.2.symm)
omit F in
theorem support_eq (s) (C : Pl) : support (p.votes s) (p.votes s) C = {v | v ∈ half ∧ C ≤ p.pick s} :=
  Set.ext fun _ => ⟨fun ⟨⟨_, h1, h2⟩, _⟩ => ⟨h1.1, h2.trans (le_of_eq h1.2)⟩, fun h => ⟨⟨p.pick s, ⟨h.1, rfl⟩, h.2⟩, fun _ _ h1 h2 => h1.2.trans h2.2.symm⟩⟩
omit F in
theorem maj_iff (s) (C : Pl) : Majority (ncards N4) s (p.votes s) (p.votes s) C ↔ C ≤ p.pick s := by
  have := size_pos fair_split.zero
  unfold Majority ncards
  rw [heard_all, support_eq]
  by_cases h : C ≤ p.pick s
  · simp only [h, and_true, Set.ofPred_mem_eq, iff_true]; omega
  · simp [h]
omit F in
/-- Who gets no vote does not count. -/
theorem not_counts {s} {S : Look N4 Pl} (h1 : S.all = p.votes s) (h2 : S.resolved = p.votes s) {cross stop} {D : Pl} (h : ¬ D ≤ p.pick s) : ¬ (plain id cross stop s S).counts D := by
  intro h8
  change (heard S.all).ncard < 2 * (votedTwice S.all ∪ support S.resolved S.all D).ncard at h8
  rw [h1, h2, twice_none, support_eq] at h8
  simp [h] at h8

theorem look_eq (v s d t) (hd : 1 ≤ d) : p.run.look v s d t = full (p.votes s) t :=
  congrArg (fun S => (⟨p.votes s, S, t⟩ : Look N4 Pl)) (Set.ext fun x => ⟨fun h => h.1, fun hx => ⟨hx, by rw [show x.2 = p.pick s from hx.2]; exact has_pick F (by omega), bot_le⟩⟩)
theorem view_eq (v s) : p.run.view (taking p.mail.lone) v s = full (p.votes s) (4 * s + 5) := by
  have sub : Prod.snd '' p.run.taken (taking p.mail.lone) v s ⊆ p.votes s := by
    rintro _ ⟨x, ⟨-, -, h⟩, rfl⟩
    exact h.elim id fun h => absurd h (by rw [show p.run.seen v s 5 = p.votes s from rfl, twice_none]; exact id)
  unfold Run.view
  rw [look_eq F v s _ _ (by omega)]
  exact congrArg₂ (fun S S' => (⟨S, S', 4 * s + 5⟩ : Look N4 Pl)) (Set.union_eq_self_of_subset_right sub)
    (Set.union_eq_self_of_subset_right ((Set.image_mono fun _ h => h.1).trans sub))

/-! ## Limits and locks -/

omit F in
theorem stop_eq (v t) : (lim record p.K v t).stop = p.has t :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, bot_le, Or.inl fun _ _ => le_rfl⟩⟩
omit F in
theorem stops {v s} {X : Pl} {t : Nat} (h : X ∈ p.has t) (hd : X ∈ domain p.run v s) : X ∈ (forHead (lim record p.K) (domain p.run) v s t).stop := by
  unfold forHead
  split
  · exact ⟨stop_eq v t ▸ h, fun _ => hd⟩
  · exact stop_eq v t ▸ h
omit F in
theorem crosses {v s} {X Y : Pl} {t : Nat} (h : X ∈ p.has t) (hd : X ∈ domain p.run v s) (hY : Y ≤ X) : Y ∈ (forHead (lim record p.K) (domain p.run) v s t).cross :=
  ⟨by rw [forHead_root]; exact bot_le, X, stops h hd, hY⟩
theorem cross_in {v t} {X : Pl} (h : X ∈ (lim record p.K v t).cross) : X ∈ p.has t :=
  have ⟨_, Y, hY, hX⟩ := h
  F.below Y hY.1 X hX
theorem hd_domain (v s) : p.hd s ∈ domain p.run v s := Or.inl ⟨F.has_hd (by omega), Or.inl (F.has_hd (by omega))⟩

open Classical in
/-- Locks lie below earlier results. -/
theorem locks_low {v s} {X : Pl} (h : X ∈ p.run.mayBind p.G v s) : X ≤ p.pick s := by
  obtain ⟨-, rest, -⟩ := holds_each p.G.toCount (fun _ => (Today.locks (ncards N4) com 2 2).within (lim record p.K)) p.G.ballot p.run 2 (fun _ _ => True) (fun _ _ _ => trivial)
    ptree (fun _ => (locks_ok (f := record) (K := p.K)).1) fun _ => (locks_ok (f := record) (K := p.K)).2.1
  rcases rest v s X h with rfl | ⟨j, hj, u, Y, hY, hX⟩
  · exact bot_le
  · obtain rfl : p.pick j = Y := by change (if u ∈ half then some (p.pick j) else none) = some Y at hY; split at hY; exacts [Option.some.inj hY, by cases hY]
    exact hX.trans (pick_mono F hj.le)

/-! ## The head -/

theorem head (v s) {t : Nat} (ht : t = 4 * s + 5 ∨ t = 4 * s + 4 ∧ (p.leaders (s + 1)).Nonempty) : p.run.Head p.G v s (full (p.votes s) t) (p.hd s) := by
  set g := Go id id record p.K p.run p.mail v s (full (p.votes s) t) with hg
  have cr : g.cross = (forHead (lim record p.K) (domain p.run) v s t).cross := rfl
  have sD : p.hd s ∈ p.has t := F.has_hd (by omega)
  have ft : ∀ (x : N4) X, (x, X) ∈ p.votes s → X.Fits id s := fun x X hX => by rw [show X = p.pick s from hX.2]; exact F.fits s
  have fin : ∀ D ∈ g.cross, ({Y | Y ≤ D} : Set Pl).Finite := fun D hD => (finite F t).subset fun Y hY => F.below D (cross_in F (forHead_sub (cr ▸ hD))) Y hY
  have low : ∀ X ∈ insert (forHead (lim record p.K) (domain p.run) v s t).root (p.G.binds p.run v s (full (p.votes s) t)), X ≤ p.pick s := by
    rintro X (rfl | hX)
    · rw [forHead_root]; exact bot_le
    · exact locks_low F (Or.inr (Or.inl ⟨_, hX⟩))
  obtain ⟨X, hX⟩ := greatest ((((finite F (4 * s + 1)).subset fun Y (hY : Y ≤ p.pick s) => F.below _ (has_pick F le_rfl) Y hY)).subset low) ⟨_, Or.inl rfl⟩ fun X hX Y hY => ptree X Y _ (low X hX) (low Y hY)
  have fcross : g.cross.Finite := (finite F t).subset fun D hD => cross_in F (forHead_sub (cr ▸ hD))
  obtain ⟨H, h1, h2⟩ := ends (g := g) fcross (tells (fun _ _ h => h) fin) X
  obtain ⟨h3, -⟩ := passes_all (S := full (p.votes s) t) (le_refl _) (tree fun a b _ _ _ => le_total a b) (fun _ _ h => h) ft fin (low X hX.1) ((maj_iff s _).2 le_rfl).wins (fun D _ hD => crosses sD (hd_domain F v s) (hD.trans (pick_hd F s))) h1 h2
  have hp := F.side s
  refine ⟨X, hX, ?_, ?_⟩
  · rcases F.settled s with e | ⟨e1, e, ns⟩
    · rwa [e]
    · rw [e1] at h3
      refine h3.tail ⟨⟨by rw [e]; exact open_cover (by decide), crosses sD (hd_domain F v s) le_rfl, fun _ => (side_counts (by rw [hp]; decide)).2 (by rw [e]; exact Nat.lt_succ_self s)⟩, fun D hD hne => Or.inl ?_⟩
      obtain ⟨h6, h7⟩ := from_open' hD.1 rfl (fin D hD.2.1)
      have hb : (p.hd s).block = s := by rw [e]
      exact other_side (by rw [hp]; decide) h6 (h7.trans hb.symm) hne (by rw [hp, hb]; exact ⟨fun h => (by cases h), fun h => absurd h (ns v (full (p.votes s) t) ht)⟩)
  · refine Set.eq_empty_iff_forall_notMem.2 fun D ⟨h6, h7, h8⟩ => ?_
    have hpD : D.payload = .open := by
      by_contra h; have := (is_open (from_open h6 h)).2; rw [hp] at this; cases this
    exact not_counts rfl rfl (fun h => absurd ((pick_hd F s).trans_lt h6.1) h.not_gt) ((open_counts hpD).1 (h8 (stops sD (hd_domain F v s))))

open Classical in
theorem follows : p.run.Follows p.G where
  tree := ptree
  start _ _ := F.start
  genuine _ _ _ _ _ h := ⟨Or.inl h.1, fun _ => h.2⟩
  before _ _ _ _ := le_rfl
  keeps _ _ _ _ _ _ _ := le_rfl
  stores _ _ _ h := F.mono h
  roots _ _ := rfl
  climbs _ _ _ _ := le_rfl
  joined _ := le_rfl
  results s v hv C := by
    rw [look_eq F v s 2 _ (by omega)]
    change (∃ D, C ≤ D ∧ _ ∧ Majority (ncards N4) s (p.votes s) (p.votes s) D) ↔ ∃ R, (if v ∈ half then some (p.pick s) else none) = some R ∧ C ≤ R
    rw [ite_eq_left (show v ∈ half from hv)]
    simp only [maj_iff]
    exact ⟨fun ⟨D, h1, _, h2⟩ => ⟨_, rfl, h1.trans h2⟩, fun ⟨R, h1, h2⟩ => ⟨p.pick s, (Option.some.inj h1) ▸ h2, bot_le, le_rfl⟩⟩
  asleep _ _ h := ite_eq_right h
  onParent s v Q hQ := have h := F.offer s Q hQ; ⟨h.2.1, h.2.2.2.1⟩
  votes s v _ := by
    refine ⟨p.hd s, ?_, ?_, fun h => h.elim⟩
    · rw [show p.run.view p.G.ballot v s = p.run.view (taking p.mail.lone) v s from rfl, view_eq F]
      exact head F v s (Or.inl rfl)
    · rcases F.next s with ⟨Q, h1, h2, h3⟩ | ⟨h1, h2⟩
      · have h4 : Q.block ∈ p.has (4 * s + 5) := (F.offer _ Q h1).2.2.2.1
        exact Or.inl ⟨Q, ⟨h1, crosses h4 (Or.inl ⟨h4, Or.inr ⟨Q, h1, le_rfl⟩⟩) le_rfl⟩, h2, h3⟩
      · refine Or.inr ⟨fun Q hQ => h1 Q hQ.1, p.hd s, ⟨rfl, fun _ h => h.le⟩, ?_⟩
        change ReflTransGen _ _ (p.pick (s + 1)) ∧ _
        rw [show p.run.vote (s + 1) v = p.hd s from h2, h2]
        refine ⟨.refl, Set.eq_empty_iff_forall_notMem.2 fun D ⟨h6, h7, _⟩ => ?_⟩
        exact absurd (is_open (from_open h6 h7.2)).2 (by rw [F.side s]; decide)
  proposes s q Q h := by
    obtain ⟨h0, h1, h2⟩ := F.leads _ _ h
    obtain rfl : q = 0 := h0
    have h3 := F.offer _ Q h1
    exact ⟨fair_split.zero, h3.2.1, h3.2.2.2.2.trans (look_eq F _ _ _ _ (by omega)).symm, p.hd s, by rw [h3.2.2.2.2]; exact head F _ s (Or.inr ⟨rfl, _, h⟩), h2⟩

theorem good (s) : p.run.Good p.G.toCount s where
  arrive _ hx _ _ := ⟨hx, rfl⟩
  blocks _ _ _ _ _ := has_pick F (by omega)
  majority := by change (∅ : Set N4).ncard < half.ncard; rw [Set.ncard_empty]; exact size_pos fair_split.zero
  relay _ _ _ _ _ _ _ _ := ⟨backed_of le_rfl, fun _ h _ => F.mono (by omega) h⟩
  earlier i _ _ _ _ _ _ := has_pick F (by omega)
  proposal x hx _ _ _ _ := (F.leads _ x hx).2.1

theorem runs : Runs 2 2 com id id p.run p.mail record (fun _ => none) p.K half where
  ranks := fun _ _ h => h
  chain := follows F
  placed := {
    genesis := rfl
    later := fun _ _ h => h
    proposal := fun s v Q hQ => by rw [(F.offer s Q hQ).2.2.1]; exact ⟨rfl, rfl⟩
    start := fun _ _ X hX => (F.sub hX).1
    missed := fun _ _ b hb => F.missed hb
    fits := fun _ s _ _ X hX _ => by rw [show X = p.pick s from hX.2]; exact F.fits s
    listed := fun s _ Q hQ _ X hX _ => by rw [(F.offer _ Q hQ).2.2.2.2] at hX; rw [show X = p.pick s from hX.2]; exact F.fits s
    height := fun _ => rfl
    justified := fun _ _ _ h => by cases h
    leaving := fun _ _ _ _ h => h.elim }
  keeps s d' _ v _ d hd := F.keeps hd
  finality := ⟨ptree, fun _ _ h1 h2 => absurd h2 (by change ¬ _ < 0; omega), fun _ _ _ h => by cases h⟩
  tied := {
    grows := fun _ _ _ => le_rfl
    justifies := fun _ _ _ h => by cases h
    same := fun _ _ => rfl
    knows := ⟨fun _ t => finite F t, fun _ _ => F.below⟩
    genesis := fun _ t => F.genesis t
    root := fun _ _ => Or.inl rfl
    pair := fun _ _ _ h => by cases h
    signed := fun _ _ _ _ _ _ _ _ h => h.elim }
  enough := by rw [show Nat.card N4 = 4 by simp]; exact fair_split.most

theorem confirms (v) (hv : v ∈ half) (s) : p.run.Confirms p.G v s (p.pick s) :=
  ⟨⟨_, Or.inl (ite_eq_left hv), le_rfl⟩, fun _ hX => Or.inr (locks_low F (Or.inr (Or.inr hX)))⟩

/-- **The head of a member.** It passes the place that all vote for, and goes on to `H`. -/
theorem finds {v s} {H : Pl} (more : ∀ X, let g := entering id (s + 1) (settling id id (s + 1) (Weighs id id p.run p.mail v (s + 1) (full (p.votes (s + 1)) (4 * (s + 1) + 2))) (lim record p.K v (4 * (s + 1) + 2)).cross (lim record p.K v (4 * (s + 1) + 2)).stop (s + 1) (full (p.votes (s + 1)) (4 * (s + 1) + 2)))
      ReflTransGen g.Step X (p.pick (s + 1)) → ReflTransGen g.Step X H ∧ g.children H = ∅) :
    Finds id id (lim record p.K) p.run p.mail (memberLocks 2 2 com (lim record p.K) p.G.ballot p.run) v (s + 1) H := by
  classical
  unfold Finds
  rw [look_eq F v (s + 1) 2 _ (by omega)]
  set S := full (p.votes (s + 1)) (4 * (s + 1) + 2)
  have ft : ∀ (x : N4) X, (x, X) ∈ S.all → X.Fits id (s + 1) := fun x X hX => by rw [show X = p.pick (s + 1) from hX.2]; exact F.fits _
  have here : p.pick (s + 1) ∈ (lim record p.K v (4 * (s + 1) + 2)).stop := stop_eq v _ ▸ has_pick F (by omega)
  have crs : ∀ {Y : Pl}, Y ≤ p.pick (s + 1) → Y ∈ (lim record p.K v (4 * (s + 1) + 2)).cross := fun hY => ⟨bot_le, _, here, hY⟩
  have fin : ∀ D ∈ (lim record p.K v (4 * (s + 1) + 2)).cross, ({Y | Y ≤ D} : Set Pl).Finite := fun D hD => (finite F _).subset fun Y hY => F.below D (cross_in F hD) Y hY
  have low : ∀ X ∈ insert (lim record p.K v (4 * (s + 1) + 2)).root (memberLocks 2 2 com (lim record p.K) p.G.ballot p.run v (s + 1) S), X ≤ p.pick (s + 1) := by
    rintro X (rfl | hX)
    · exact bot_le
    · rcases member_from hX with ⟨Y, hY, h1⟩ | ⟨u, Y, hY, h1⟩
      · exact h1.trans ((locks_low F (Or.inl hY)).trans (pick_mono F (Nat.le_succ s)))
      · obtain rfl : p.pick s = Y := by change (if u ∈ half then some (p.pick s) else none) = some Y at hY; split at hY; exacts [Option.some.inj hY, by cases hY]
        exact h1.trans (pick_mono F (Nat.le_succ s))
  obtain ⟨X, hX⟩ := greatest ((((finite F (4 * (s + 1) + 1)).subset fun Y (hY : Y ≤ p.pick (s + 1)) => F.below _ (has_pick F le_rfl) Y hY)).subset low) ⟨_, Or.inl rfl⟩ fun X hX Y hY => ptree X Y _ (low X hX) (low Y hY)
  have lin : Chain.Tree Nat := fun a b _ _ _ => le_total a b
  obtain ⟨H', h1, h2⟩ := ends (g := entering id (s + 1) (settling id id (s + 1) (Weighs id id p.run p.mail v (s + 1) S) (lim record p.K v (4 * (s + 1) + 2)).cross (lim record p.K v (4 * (s + 1) + 2)).stop (s + 1) S))
    ((finite F _).subset fun D hD => cross_in F hD) (tells_more (fun _ _ h => h) fin _) X
  obtain ⟨h3, -⟩ := passes_more (S := S) (le_refl _) (tree lin) (fun _ _ h => h) ft _ (fun _ h => Or.inl h) le_rfl (fun D hp hm => weighs_side (le_refl _) (tree lin) hp hm) fin (low X hX.1) ((maj_iff (s + 1) _).2 le_rfl).wins (fun D _ hD => crs hD) h1 h2
  exact ⟨X, hX, more X h3⟩

end Plan
end Consensus.Layers.TodayEpbs.Alike
end
