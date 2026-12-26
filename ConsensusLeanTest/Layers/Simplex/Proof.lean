module
public import ConsensusLeanTest.Layers.Simplex.Level
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.SuccPred.Nat
import Mathlib.Order.Nat
import Mathlib.Tactic.Ring

public section

/-! # The claim about Simplex holds

The guarantees hold for all finite `V` (`neverBack`, `live`, `lasts`). With fewer than a third
faulty nobody is convicted (`not_convict`), so final ledgers are safe at all times (`safe`). The
situations occur (`occurs`, `occurs_past`, `occurs_outage`) in the runs `oneSilent`, for four or
more validators and any tree of blocks with an infinite chain. -/

namespace Consensus.Layers.Simplex

variable {V B Tx : Type}

/-! ## Quorums -/

section Quorum
variable [Finite V] {S S' : Set (V × Vote B)} {x y : Vote B} {F : Set V}

theorem Quorum.mono (h : S ⊆ S') (hq : Quorum S x) : Quorum S' x :=
  hq.trans (Nat.mul_le_mul_left 3 (Set.ncard_le_ncard (fun _ hv => h hv) (Set.toFinite _)))

theorem Quorum.meet (hx : Quorum S x) (hy : Quorum S y) :
    Nat.card V ≤ 3 * {v | (v, x) ∈ S ∧ (v, y) ∈ S}.ncard := by
  have h1 := Set.ncard_union_add_ncard_inter {v | (v, x) ∈ S} {v | (v, y) ∈ S}
  have h2 := Set.ncard_le_card ({v | (v, x) ∈ S} ∪ {v | (v, y) ∈ S})
  have h3 : {v | (v, x) ∈ S} ∩ {v | (v, y) ∈ S} = {v | (v, x) ∈ S ∧ (v, y) ∈ S} := rfl
  rw [h3] at h1
  unfold Quorum at hx hy
  omega

theorem Quorum.honest (hF : 3 * F.ncard < Nat.card V) (hq : Quorum S x) : ∃ u ∉ F, (u, x) ∈ S := by
  by_contra h
  push Not at h
  have : {v | (v, x) ∈ S}.ncard ≤ F.ncard :=
    Set.ncard_le_ncard (fun v hv => by_contra fun hn => h v hn hv) (Set.toFinite _)
  unfold Quorum at hq
  omega

theorem Quorum.of_honest (hF : 3 * F.ncard < Nat.card V) (h : ∀ u ∉ F, (u, x) ∈ S) :
    Quorum S x := by
  have h1 := Set.ncard_add_ncard_compl F
  have h2 : Fᶜ.ncard ≤ {v | (v, x) ∈ S}.ncard :=
    Set.ncard_le_ncard (fun v hv => h v hv) (Set.toFinite _)
  unfold Quorum
  omega

variable [PartialOrder B] [OrderBot B]

theorem Notarized.mono {c : Chain B Tx} {b : B} {h : Nat} (hs : S ⊆ S') (hb : Notarized c S b h) :
    Notarized c S' b h := by
  induction hb with
  | genesis => exact .genesis
  | block _ h1 h2 hq ih => exact .block ih h1 h2 (hq.mono hs)
  | skip _ hq ih => exact .skip ih (hq.mono hs)

theorem Stands.mono {c : Chain B Tx} {b : B} (h : S ⊆ S') (hb : Stands c S b) : Stands c S' b :=
  let ⟨p, k, h1, h2⟩ := hb
  ⟨p, k, h1.mono h, h2⟩

theorem Finalized.mono {c : Chain B Tx} {b : B} (h : S ⊆ S') (hb : Finalized c S b) :
    Finalized c S' b :=
  hb.imp_right fun ⟨k, h1, h2⟩ => ⟨k, h1.mono h, h2.mono h⟩

omit [Finite V] in
/-- A notarized chain has one of every smaller height in it. -/
theorem Notarized.prefix {c : Chain B Tx} {b : B} {h k : Nat} (hb : Notarized c S b h)
    (hk : k ≤ h) : ∃ a, Notarized c S a k := by
  induction hb with
  | genesis => exact ⟨⊥, Nat.le_zero.1 hk ▸ .genesis⟩
  | block hp h1 h2 hq ih =>
    rcases hk.eq_or_lt with rfl | h
    · exact ⟨_, .block hp h1 h2 hq⟩
    · exact ih (Nat.lt_succ_iff.1 h)
  | skip hp hq ih =>
    rcases hk.eq_or_lt with rfl | h
    · exact ⟨_, .skip hp hq⟩
    · exact ih (Nat.lt_succ_iff.1 h)

omit [Finite V] in
theorem Notarized.height_le {c : Chain B Tx} (h0 : c.height ⊥ = 0) {b : B} {h : Nat}
    (hb : Notarized c S b h) : c.height b ≤ h := by
  induction hb with
  | genesis => exact h0.le
  | block _ _ h2 _ _ => exact h2.le
  | skip _ _ ih => exact ih.trans (Nat.le_succ _)

end Quorum

/-! ## Conflicting final blocks convict a third -/

section Safety
variable [PartialOrder B] [OrderBot B] [Finite V] {c : Chain B Tx} {S : Set (V × Vote B)}

private def Third (c : Chain B Tx) (S : Set (V × Vote B)) : Prop :=
  Nat.card V ≤ 3 * {x | ∃ a b, (x, a) ∈ S ∧ (x, b) ∈ S ∧ Conflict c a b}.ncard

omit [PartialOrder B] [OrderBot B] in
private theorem third_of {x y : Vote B} (hx : Quorum S x) (hy : Quorum S y)
    (h : Conflict c x y) : Third c S :=
  (hx.meet hy).trans (Nat.mul_le_mul_left 3
    (Set.ncard_le_ncard (fun _ hv => ⟨x, y, hv.1, hv.2, h⟩) (Set.toFinite _)))

/-- A notarized chain that is as high as a final one goes through the block at the end of the final
one. -/
private theorem walk {b x : B} {h k : Nat} (hb : Notarized c S b h) (hf : Quorum S (.final h))
    (hx : Notarized c S x k) (hk : h ≤ k) : b ≤ x ∨ Third c S := by
  induction hx with
  | genesis =>
    obtain rfl := Nat.le_zero.1 hk
    cases hb
    exact Or.inl le_rfl
  | @block _ a _ hp h1 h2 hq ih =>
    rcases hk.eq_or_lt with rfl | h
    · cases hb with
      | block _ _ h3 hq' =>
        by_cases e : b = a
        · exact Or.inl e.le
        · exact Or.inr (third_of hq' hq ⟨e, h3.trans h2.symm⟩)
      | skip _ hq' => exact Or.inr (third_of hf hq' rfl)
    · exact (ih (Nat.lt_succ_iff.1 h)).imp_left (·.trans h1.le)
  | skip hp hq ih =>
    rcases hk.eq_or_lt with rfl | h
    · exact Or.inr (third_of hf hq rfl)
    · exact ih (Nat.lt_succ_iff.1 h)

private theorem compare {b b' : B} (hb : Finalized c S b) (hb' : Finalized c S b') :
    b ≤ b' ∨ b' ≤ b ∨ Third c S := by
  rcases hb with rfl | ⟨h, hb, hf⟩
  · exact Or.inl bot_le
  rcases hb' with rfl | ⟨h', hb', hf'⟩
  · exact Or.inr (Or.inl bot_le)
  rcases le_total h h' with hle | hle
  · exact (walk hb hf hb' hle).imp_right Or.inr
  · exact Or.inr (walk hb' hf' hb hle)

/-- **Two nodes read ledgers that fit, and one node reads one chain**, or what they have seen
convicts a third. -/
theorem neverBack : (system V B Tx).Always .final (NeverBack Convict) := by
  intro f hf r hr
  obtain rfl := Option.some.inj hf
  refine ⟨?_, ?_, fun v i _ _ => ?_⟩
  · intro _ v i j _ hij _ _ _ a ha
    obtain ⟨b, hab, hb⟩ := ha
    exact ⟨b, hab, hb.mono (hr.keeps v i j hij).1⟩
  · intro u v i j _ _ _ _
    by_cases hc : Convict r u i v j
    · exact Or.inr hc
    left
    by_cases h : {a | ∃ b, a ≤ b ∧ Finalized r.chain (r.votes u i) b} ⊆
        {a | ∃ b, a ≤ b ∧ Finalized r.chain (r.votes v j) b}
    · exact Or.inl h
    obtain ⟨a, ⟨b, hab, hb⟩, hna⟩ := Set.not_subset.1 h
    refine Or.inr ?_
    rintro a' ⟨b', hab', hb'⟩
    rcases compare (hb.mono Set.subset_union_left) (hb'.mono Set.subset_union_right)
      with h | h | h
    · exact absurd ⟨b', hab.trans h, hb'⟩ hna
    · exact ⟨b, hab'.trans h, hb⟩
    · exact absurd h hc
  · by_cases hc : Convict r v i v i
    · exact Or.inr hc
    refine Or.inl fun a ⟨x, hax, hx⟩ b ⟨y, hby, hy⟩ => ?_
    rcases compare hx hy with h | h | h
    · exact hr.tree a b y (hax.trans h) hby
    · exact hr.tree a b x hax (hby.trans h)
    · exact absurd (by unfold Convict Offenders; rw [Set.union_self]; exact h) hc

omit [Finite V] in
/-- **Nobody honest commits an offence.** -/
theorem offenders {r : Run V B Tx} (hr : r.Follows) (u : V) (i : Nat) (v : V) (j : Nat) :
    Offenders r u i v j ⊆ r.faulty := by
  rintro x ⟨a, b, ha, hb, hc⟩
  by_contra hx
  have signed {c : Vote B} (h : (x, c) ∈ r.votes u i ∪ r.votes v j) : ∃ s, r.signs x c s :=
    h.elim (fun h => (hr.genuine _ _ x c hx h).imp fun _ => And.right)
      fun h => (hr.genuine _ _ x c hx h).imp fun _ => And.right
  obtain ⟨s, ha⟩ := signed ha
  obtain ⟨s', hb⟩ := signed hb
  match a, b, hc with
  | .block _, .block _, hc => exact hc.1 (hr.voteOnce x hx _ _ s s' ha hb hc.2)
  | .final _, .skip _, rfl => exact ((hr.final x hx _ s).1 ha).2.2 s' hb

/-- So with fewer than a third faulty no two views convict a third. -/
theorem not_convict {r : Run V B Tx} (hr : r.Follows) (hF : 3 * r.faulty.ncard < Nat.card V)
    (u : V) (i : Nat) (v : V) (j : Nat) : ¬ Convict r u i v j := fun h =>
  absurd (h.trans (Nat.mul_le_mul_left 3
    (Set.ncard_le_ncard (offenders hr u i v j) (Set.toFinite r.faulty)))) (not_le.2 hF)

/-- **With fewer than a third faulty final ledgers are safe at all times**, whatever the network
does. -/
theorem always_safe : (system V B Tx).Always .final fun r f =>
    3 * r.faulty.ncard < Nat.card V → ∀ t, ((system V B Tx).shown r).Safe f 0 t := by
  intro f hf r hr hF t
  have h := neverBack f hf r hr
  exact ⟨fun u v i j _ _ hu hv =>
    (h.accountable u v i j trivial trivial hu hv).resolve_right (not_convict hr hF u i v j),
    h.grows t, fun v i _ hv => (h.proper v i trivial hv).resolve_right (not_convict hr hF v i v i)⟩

/-- **What was final lasts through an outage**, whatever the number of faults. -/
theorem lasts : (system V B Tx).Always .final (Lasts .final Outage 1) := by
  intro f hf r hr
  obtain rfl := Option.some.inj hf
  rintro T b₀ b₁ t' ⟨⟨h0, h1, h2, hd⟩, -⟩ v hv t ht hend u hu
  have e : (system V B Tx).delays r 1 = r.delay := by
    change ((1 : Nat) : Int) * (r.delay : Int) = _
    simp
  rw [e] at ht
  rintro a ⟨b, hab, hb⟩
  have hle : max T.toNat b₁.toNat + r.delay ≤ t.toNat := by omega
  exact ⟨b, hab, hb.mono ((hd.seen v hv u hu T.toNat (by omega)).1.trans (hr.keeps u _ _ hle).1)⟩

omit [Finite V] in
theorem Run.Delivers.mono {r : Run V B Tx} (hr : r.Follows) {g g' e e' : Nat} (h : r.Delivers g e)
    (hg : g ≤ g') (he : e' ≤ e) : r.Delivers g' e' := by
  have key {t} (ht : max t g' + r.delay ≤ e') : max t g + r.delay ≤ e := by omega
  have le {t} : max t g + r.delay ≤ max t g' + r.delay := by omega
  exact ⟨fun u hu x t hs ht v hv => (hr.keeps v _ _ le).1 (h.signed u hu x t hs (key ht) v hv),
    fun u hu v hv t ht => ⟨(h.seen u hu v hv t (key ht)).1.trans (hr.keeps v _ _ le).1,
      (h.seen u hu v hv t (key ht)).2.trans (hr.keeps v _ _ le).2.2⟩,
    fun u hu b t hs ht v hv => (hr.keeps v _ _ le).2.1 (h.proposed u hu b t hs (key ht) v hv)⟩

omit [Finite V] in
theorem healthy_later : (system V B Tx).StartsLater Healthy :=
  fun _ hr _ _ _ h hg => ⟨h.1, h.2.mono hr (Int.toNat_le_toNat hg) le_rfl⟩

omit [Finite V] in
theorem healthy_earlier (g : Int) : (system V B Tx).EndsEarlier (Healthy · g ·) :=
  fun _ hr _ _ h ht => ⟨h.1, h.2.mono hr le_rfl (Int.toNat_le_toNat ht)⟩

omit [Finite V] in
theorem outage_earlier (T b₀ b₁ : Int) : (system V B Tx).EndsEarlier (Outage · T b₀ b₁ ·) :=
  fun _ hr _ _ h ht => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono hr le_rfl (Int.toNat_le_toNat ht)⟩

omit [Finite V] in
/-- **What a node reads users gave to an honest node before**, or a faulty leader put it in. -/
theorem noneInvented : (system V B Tx).Always .final
    fun r f => ((system V B Tx).shown r).NoneInvented (Planted r) f := by
  intro f hf r hr
  obtain rfl := Option.some.inj hf
  rintro v i - - x ⟨a, ⟨b, hab, hb⟩, hx⟩
  by_cases h : ∃ u ∉ r.faulty, ∃ t ≤ i, r.proposes u a t
  · obtain ⟨u, hu, t, ht, hp⟩ := h
    obtain ⟨t', ht', w, hw, hx⟩ := (hr.given u hu t).2 x (hr.noneInvented.2 u hu a t hp hx)
    exact Or.inl ⟨t', w, Int.ofNat_le.2 (ht'.trans ht), hw, hx⟩
  · push Not at h
    exact Or.inr ⟨a, b, hab, hb, hx, h⟩

omit [Finite V] in
theorem sound (r : Run V B Tx) : ((system V B Tx).shown r).Sound :=
  ⟨fun _ _ h => h, fun _ _ h0 _ => ⟨trivial, (Int.toNat_of_nonneg h0).le,
    fun _ _ h => (Int.le_toNat h0).2 h⟩⟩

end Safety

/-! ## Transactions become final -/

section Live
variable [PartialOrder B] [OrderBot B] [Finite V] {r : Run V B Tx}

private theorem reached_view {u v : V} {s t h : Nat} (hs : r.votes u s ⊆ r.votes v t)
    (hh : r.Reached u s h) : r.Reached v t h :=
  ⟨hh.1, hh.2.imp fun _ => (·.mono hs)⟩

omit [Finite V] in
private theorem reached_le {v : V} {t h h' : Nat} (hh : r.Reached v t h) (h1 : 1 ≤ h')
    (hle : h' ≤ h) : r.Reached v t h' :=
  ⟨h1, let ⟨_, hb⟩ := hh.2; hb.prefix (Nat.sub_le_sub_right hle 1)⟩

omit [Finite V] in
private theorem starts_of {v : V} {t h : Nat} (hh : r.Reached v t h) :
    ∃ s ≤ t, r.Starts v h s := by
  classical
  have hex : ∃ s, r.Reached v s h := ⟨t, hh⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hh, Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩

/-- Votes take time, so iterations do: a chain of height `k` is not notarized before time `k`. -/
private theorem le_of_notarized (hr : r.Follows) (hF : 3 * r.faulty.ncard < Nat.card V) :
    ∀ t v b k, Notarized r.chain (r.votes v t) b k → k ≤ t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro v b k hb
    cases hb with
    | genesis => exact Nat.zero_le _
    | block _ _ h2 hq =>
      obtain ⟨u, hu, hm⟩ := hq.honest hF
      obtain ⟨t', ht', hs⟩ := hr.genuine v t u _ hu hm
      obtain ⟨-, p, h, hp, -, h3⟩ := hr.voteStands u hu b t' hs
      have := ih t' ht' u p h hp
      omega
    | skip _ hq =>
      obtain ⟨u, hu, hm⟩ := hq.honest hF
      obtain ⟨t', ht', hs⟩ := hr.genuine v t u _ hu hm
      obtain ⟨t₀, hst, rfl, -⟩ := (hr.skip u hu _ t').1 hs
      obtain ⟨p, hp⟩ := hst.1.2
      have := ih t₀ (by omega) u p _ hp
      omega

variable {g e : Nat}

omit [Finite V] in
private theorem votes_sub (hd : r.Delivers g e) (hr : r.Follows) {u v : V} (hu : u ∉ r.faulty)
    (hv : v ∉ r.faulty) {s t : Nat} (h : max s g + r.delay ≤ t)
    (ht : max s g + r.delay ≤ e) : r.votes u s ⊆ r.votes v t :=
  (hd.seen u hu v hv s ht).1.trans (hr.keeps v _ t h).1

omit [Finite V] in
private theorem vote_seen (hd : r.Delivers g e) (hr : r.Follows) {u v : V} (hu : u ∉ r.faulty)
    (hv : v ∉ r.faulty) {x : Vote B} {s t : Nat} (hs : r.signs u x s)
    (h : max s g + r.delay ≤ t) (ht : max s g + r.delay ≤ e) : (u, x) ∈ r.votes v t :=
  (hr.keeps v _ t h).1 (hd.signed u hu x s hs ht v hv)

private theorem reached_mono (hr : r.Follows) {v : V} {s t h : Nat} (hst : s ≤ t)
    (hh : r.Reached v s h) : r.Reached v t h := reached_view (hr.keeps v s t hst).1 hh

/-- An iteration that all have started ends within 4 delays, whoever leads it. -/
private theorem next (hr : r.Follows) (hF : 3 * r.faulty.ncard < Nat.card V)
    (hd : r.Delivers g e) {T h : Nat} (hT : g ≤ T) (all : ∀ v ∉ r.faulty, r.Reached v T h)
    (ht : T + 4 * r.delay ≤ e) : ∀ v ∉ r.faulty, r.Reached v (T + 4 * r.delay) (h + 1) := by
  intro v hv
  by_cases hex : ∃ u ∉ r.faulty, r.Reached u (T + 3 * r.delay) (h + 1)
  · obtain ⟨u, hu, hh⟩ := hex
    exact reached_view (votes_sub hd hr hu hv (by omega) (by omega)) hh
  push Not at hex
  obtain ⟨h1, b, hb⟩ := reached_mono hr (Nat.le_add_right T (4 * r.delay)) (all v hv)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
  refine ⟨by omega, b, .skip hb (Quorum.of_honest hF fun u hu => ?_)⟩
  obtain ⟨t₀, ht₀, hst⟩ := starts_of (all u hu)
  have hs := (hr.skip u hu (k + 1) (t₀ + 3 * r.delay)).2
    ⟨t₀, hst, rfl, fun hh => hex u hu (reached_mono hr (by omega) hh)⟩
  exact vote_seen hd hr hu hv hs (by omega) (by omega)

private theorem next_many (hr : r.Follows) (hF : 3 * r.faulty.ncard < Nat.card V)
    (hd : r.Delivers g e) {T h : Nat} (hT : g ≤ T) (all : ∀ v ∉ r.faulty, r.Reached v T h) :
    ∀ j, T + j * (4 * r.delay) ≤ e →
      ∀ v ∉ r.faulty, r.Reached v (T + j * (4 * r.delay)) (h + j) := by
  intro j
  induction j with
  | zero => exact fun _ => by simpa using all
  | succ j ih =>
    intro ht v hv
    rw [Nat.succ_mul, ← add_assoc] at ht ⊢
    exact next hr hF hd (hT.trans (Nat.le_add_right _ _)) (ih (by omega)) ht v hv

/-- **An honest leader's block becomes final** within 4 delays of the first start of its
iteration, with all that the leader knew by then. -/
private theorem good (hr : r.Follows) (hF : 3 * r.faulty.ncard < Nat.card V)
    (hd : r.Delivers g e) {h σ : Nat} (hL : r.leader h ∉ r.faulty) (hσ : g ≤ σ)
    (first : ∃ w ∉ r.faulty, r.Reached w σ h)
    (least : ∀ v ∉ r.faulty, ∀ t, r.Reached v t h → σ ≤ t) {v : V} (hv : v ∉ r.faulty) {s : Nat}
    (hs : σ + 4 * r.delay ≤ s) (ht : s ≤ e) :
    ∃ b, r.chain.height b = h ∧
      (Notarized r.chain (r.votes v s) b h ∧ Quorum (r.votes v s) (.final h)) ∧
      ∀ x ∈ r.known (r.leader h) σ, ∃ a ≤ b, x ∈ r.chain.txs a := by
  have hΔ := hr.delay_pos
  obtain ⟨w₀, hw₀, hfirst⟩ := first
  obtain ⟨l, hl, hst⟩ := starts_of
    (reached_view (votes_sub hd hr hw₀ hL (t := σ + r.delay) (by omega) (by omega)) hfirst)
  have hσl := least _ hL l hst.1
  obtain ⟨b, hprop, hht, hstand, htx⟩ := hr.propose _ hL h l rfl hst
  have only : ∀ u ∉ r.faulty, ∀ a t, r.signs u (.block a) t → r.chain.height a = h → a = b :=
    fun u hu a t ha he => by
      obtain ⟨t', -, h1⟩ := hr.authentic u t a (he.symm ▸ hL) (hr.voteStands u hu a t ha).1
      rw [he] at h1
      exact hr.proposeOnce _ hL a b t' l h1 hprop (he.trans hht.symm)
  have late : ∀ u ∉ r.faulty, ∀ t, r.signs u (.skip h) t → σ + 3 * r.delay ≤ t := by
    intro u hu t ht
    obtain ⟨t₀, h1, rfl, -⟩ := (hr.skip u hu h t).1 ht
    have := least u hu t₀ h1.1
    omega
  have noskip {w : V} {s : Nat} (hs : s ≤ σ + 3 * r.delay) :
      ¬ Quorum (r.votes w s) (.skip h) := fun hq => by
    obtain ⟨z, hz, hm⟩ := hq.honest hF
    obtain ⟨t', ht', hsig⟩ := hr.genuine w _ z _ hz hm
    have := late z hz t' hsig
    omega
  -- by `σ + 3Δ` everybody sees a notarized chain that ends with the block
  have chain : ∀ u ∉ r.faulty, Notarized r.chain (r.votes u (σ + 3 * r.delay)) b h := by
    intro u hu
    by_cases hex : ∃ w ∉ r.faulty, r.Reached w (l + r.delay) (h + 1)
    · obtain ⟨w, hw, -, x, hx⟩ := hex
      refine Notarized.mono (votes_sub hd hr hw hu (by omega) (by omega)) (?_ :
        Notarized r.chain (r.votes w (l + r.delay)) b h)
      change Notarized r.chain (r.votes w (l + r.delay)) x h at hx
      have h1 := hst.1.1
      cases hx with
      | genesis => omega
      | skip _ hq => exact absurd hq (noskip (by omega))
      | block hp h2 h3 hq =>
        obtain ⟨z, hz, hm⟩ := hq.honest hF
        obtain ⟨t', -, hsig⟩ := hr.genuine w _ z _ hz hm
        exact only z hz x t' hsig h3 ▸ .block hp h2 h3 hq
    push Not at hex
    obtain ⟨p, k, hp, hcov, hk⟩ := id hstand
    obtain rfl : h = k + 1 := hht.symm.trans hk
    refine .block (hp.mono (votes_sub hd hr hL hu (by omega) (by omega))) hcov hk
      (Quorum.of_honest hF fun w hw => ?_)
    have hb := (hr.keeps w _ (l + r.delay) (by omega)).2.1 (hd.proposed _ hL b l hprop (by omega)
      w hw)
    rcases hr.vote w hw b (l + r.delay) (hht.symm ▸ hL) hb
      (hstand.mono (votes_sub hd hr hL hw (by omega) (by omega))) (hht.symm ▸ hex w hw) with
      ⟨t', ht', hsig⟩ | ⟨t', ht', hsig⟩
    · have := late w hw t' (hht ▸ hsig)
      omega
    · exact vote_seen hd hr hw hu hsig (by omega) (by omega)
  have ended : ∀ u ∉ r.faulty, r.Reached u (σ + 3 * r.delay) (h + 1) := fun u hu =>
    ⟨Nat.le_add_left 1 h, b, chain u hu⟩
  have never : ∀ u ∉ r.faulty, ∀ t, ¬ r.signs u (.skip h) t := by
    intro u hu t ht
    obtain ⟨-, -, -, hn⟩ := (hr.skip u hu h t).1 ht
    exact hn (reached_mono hr (late u hu t ht) (ended u hu))
  refine ⟨b, hht, ⟨(chain v hv).mono (hr.keeps v _ s (by omega)).1,
    Quorum.of_honest hF fun u hu => ?_⟩, fun x hx => htx x ((hr.keeps _ σ l hσl).2.2 hx)⟩
  obtain ⟨t, ht, hst'⟩ := starts_of (ended u hu)
  exact vote_seen hd hr hu hv ((hr.final u hu h t).2 ⟨hst.1.1, hst', never u hu⟩) (by omega)
    (by omega)

/-- **Transactions become final.** -/
theorem live : (system V B Tx).Always .final (LiveAgain Healthy Lucky pace) := by
  classical
  intro f hf r hr
  obtain rfl := Option.some.inj hf
  rintro i g e ⟨⟨hF, hd⟩, -⟩ x t t' ⟨s₀, w, hs₀, hw, hx⟩ hle hend luck v hv
  have hΔ := hr.delay_pos
  set T := max t.toNat g.toNat + r.delay with hT
  -- the read is late enough
  have time : T + 9 * r.delay + i * (4 * r.delay) ≤ t'.toNat := by
    have e : (system V B Tx).delays r (pace.latency i + 1) =
        5 * ((i * r.delay : Nat) : Int) + 11 * r.delay := by
      change ((5 * i + 10 + 1 : Nat) : Int) * (r.delay : Int) = _
      push_cast; ring
    have e' : pace.healed (system V B Tx) r i g = max g 0 + r.delay := by
      change max g 0 + ((1 : Nat) : Int) * (r.delay : Int) = _
      simp
    rw [e, e'] at hle
    have e'' : i * (4 * r.delay) = 4 * (i * r.delay) := by ring
    rw [e'']
    generalize i * r.delay = q at hle ⊢
    omega
  have stop : t'.toNat ≤ e.toNat := Int.toNat_le_toNat hend
  have known : ∀ u ∉ r.faulty, x ∈ r.known u T := fun u hu =>
    (hd.seen w hw u hu _ (by omega)).2 ((hr.keeps w s₀ _ (by omega)).2.2 ((hr.given w hw _).1 hx))
  -- the first iteration that no honest node has started by `T`
  have hex : ∃ h, 1 ≤ h ∧ ∀ u ∉ r.faulty, ¬ r.Reached u T h := by
    refine ⟨T + 2, by omega, fun u _ hh => ?_⟩
    obtain ⟨-, b, hb⟩ := hh
    have := le_of_notarized hr hF T u b _ hb
    omega
  obtain ⟨m, ⟨hm1, hm⟩, hmin⟩ : ∃ m, (1 ≤ m ∧ ∀ u ∉ r.faulty, ¬ r.Reached u T m) ∧
      ∀ k < m, ¬ (1 ≤ k ∧ ∀ u ∉ r.faulty, ¬ r.Reached u T k) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩
  have hm2 : 2 ≤ m := by
    rcases hm1.eq_or_lt with rfl | h
    · exact absurd ⟨le_rfl, ⊥, .genesis⟩ (hm v hv)
    · exact h
  obtain ⟨u, hu, hh⟩ : ∃ u ∉ r.faulty, r.Reached u T (m - 1) := by
    have := hmin (m - 1) (by omega)
    push Not at this
    exact this (by omega)
  have all : ∀ z ∉ r.faulty, r.Reached z (T + 5 * r.delay) m := by
    have h1 := next hr hF hd (T := T + r.delay) (h := m - 1) (by omega) (fun z hz =>
      reached_view (votes_sub hd hr hu hz (by omega) (by omega)) hh) (by omega)
    intro z hz
    have h2 := h1 z hz
    rw [Nat.sub_add_cancel hm1] at h2
    exact reached_mono hr (by omega) h2
  -- the schedule has not come to this iteration when luck starts to count
  have hreach : (sSup {h | ∃ v ∉ r.faulty, r.Reached v
      (pace.started (system V B Tx) r g).toNat h} : Nat) ≤ m := by
    refine csSup_le' fun h ⟨z, hz, hh⟩ => not_lt.1 fun hmh => hm z hz (reached_le (reached_mono hr
      ?_ hh) hm1 hmh.le)
    have e : pace.started (system V B Tx) r g = max g 0 + 1 := by
      change max g 0 + ((0 : Nat) : Int) * (r.delay : Int) + 1 = _
      simp
    omega
  -- and it has come `i` iterations further by `t'`
  have hahead : m + i ≤ sSup {h | ∃ v ∉ r.faulty, r.Reached v t'.toNat h} :=
    le_csSup ⟨t'.toNat + 1, fun h ⟨z, _, h1, b, hb⟩ => by
        have := le_of_notarized hr hF _ z b _ hb
        omega⟩
      ⟨v, hv, reached_mono hr (by omega) (next_many hr hF hd (by omega) all i (by omega) v hv)⟩
  obtain ⟨j, hj, hL⟩ := luck m hm1 (Int.ofNat_le.2 hreach) (Int.ofNat_le.2 hahead)
  have hj' : j * (4 * r.delay) ≤ i * (4 * r.delay) := Nat.mul_le_mul_right _ hj
  have hfirst : ∃ σ, ∃ z ∉ r.faulty, r.Reached z σ (m + j) :=
    ⟨_, v, hv, next_many hr hF hd (by omega) all j (by omega) v hv⟩
  have hσ := Nat.find_min' hfirst ⟨v, hv, next_many hr hF hd (by omega) all j (by omega) v hv⟩
  have hTσ : T < Nat.find hfirst := by
    by_contra h
    obtain ⟨z, hz, h1⟩ := Nat.find_spec hfirst
    exact hm z hz (reached_le (reached_mono hr (not_lt.1 h) h1) hm1 (by omega))
  obtain ⟨b, -, hb, htx⟩ := good hr hF hd hL (by omega) (Nat.find_spec hfirst)
    (fun z hz s h => Nat.find_min' hfirst ⟨z, hz, h⟩)
    hv (s := t'.toNat) (by omega) stop
  obtain ⟨a, hab, hxa⟩ := htx x ((hr.keeps _ T _ hTσ.le).2.2 (known _ hL))
  exact ⟨a, ⟨b, hab, Or.inr ⟨_, hb⟩⟩, hxa⟩

end Live

/-! ## The situations occur

One node `w` is faulty and does nothing. It leads iteration `M`, and an honest node leads all
others. A message takes `g + 1` units of time. The network delivers from `g` on: the first
proposal, sent at time 0, is late by `g`, and everything else takes one delay. Blocks are proposed
along one infinite chain `f` that starts at genesis, and nobody proposes in iteration `M`. Users
give the honest nodes all transactions when iteration `q` starts, so no earlier block has any. -/

section Occurs
variable [PartialOrder B] [OrderBot B]

theorem Endless.injective {f : Nat → B} (hf : Endless f) : Function.Injective f :=
  (strictMono_nat_of_lt_succ fun n => (hf.2 n).lt).injective

/-- What is below a block of the chain is on the chain. -/
theorem Endless.of_le {f : Nat → B} (hf : Endless f)
    (tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a) {b : B} : ∀ {n}, b ≤ f n → ∃ m ≤ n, f m = b
  | 0, hb => ⟨0, le_rfl, hf.1.trans (le_bot_iff.1 (hf.1 ▸ hb)).symm⟩
  | n + 1, hb => (tree b (f n) _ hb (hf.2 n).le).elim
      (fun h => let ⟨m, hm, e⟩ := hf.of_le tree h; ⟨m, hm.trans (Nat.le_succ n), e⟩)
      fun h => h.lt_or_eq.elim
        (fun h => ⟨n + 1, le_rfl, (hb.eq_of_not_lt fun h' => (hf.2 n).2 h h').symm⟩)
        fun h => ⟨n, Nat.le_succ n, h⟩

/-- When all nodes start an iteration. It lasts two delays, or four if its leader is faulty. The
first one lasts longer by `g`. -/
def start (g M : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | h + 2 => start g M (h + 1) +
      if h + 1 = M then 4 * (g + 1) else if h = 0 then g + 2 * (g + 1) else 2 * (g + 1)

/-- The iteration of a block, by its place in the chain. -/
def iter (M n : Nat) : Nat := if n < M then n else n + 1

/-- The place of the last block up to an iteration. -/
def upTo (M h : Nat) : Nat := if h < M then h else h - 1

private theorem start_succ {g M h : Nat} (h1 : 1 ≤ h) : start g M (h + 1) = start g M h +
    if h = M then 4 * (g + 1) else if h = 1 then g + 2 * (g + 1) else 2 * (g + 1) := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' h1
  simp [start]

private theorem start_mono {g M : Nat} : Monotone (start g M) :=
  monotone_nat_of_le_succ fun h => by
    rcases h.eq_zero_or_pos with rfl | h1
    · exact Nat.zero_le _
    · rw [start_succ h1]; exact Nat.le_add_right _ _

private theorem start_lt {g M h h' : Nat} (h1 : 1 ≤ h) (hh : h < h') : start g M h < start g M h' :=
  lt_of_lt_of_le (by rw [start_succ h1]; split_ifs <;> omega) (start_mono hh)

private theorem le_start {g M : Nat} : ∀ h, h ≤ start g M h + 1
  | 0 => Nat.zero_le _
  | 1 => by omega
  | h + 2 => by
    have := le_start (g := g) (M := M) (h + 1)
    rw [start_succ (Nat.le_add_left 1 h)]
    split_ifs <;> omega

variable (Tx) (w u : V) (f : Nat → B) (g M q : Nat)

/-- The run. -/
noncomputable def oneSilent : Run V B Tx where
  chain := ⟨fun b => iter M (sInf {n | f n = b}), fun b => {_x | q ≤ iter M (sInf {n | f n = b})}⟩
  delay := g + 1
  faulty := {w}
  leader h := if h = M then w else u
  votes _ t := {q | q.1 ≠ w ∧ match q.2 with
    | .block b => ∃ n, f n = b ∧ 1 ≤ n ∧ start g M (iter M n + 1) ≤ t
    | .skip h => h = M ∧ start g M (M + 1) ≤ t
    | .final h => 1 ≤ h ∧ h ≠ M ∧ start g M (h + 1) + (g + 1) ≤ t}
  blocks _ t := {b | ∃ n, f n = b ∧ 1 ≤ n ∧ start g M (iter M n + 1) ≤ t + (g + 1)}
  signs _ x t := match x with
    | .block b => ∃ n, f n = b ∧ 1 ≤ n ∧ t + (g + 1) = start g M (iter M n + 1)
    | .skip h => h = M ∧ t + (g + 1) = start g M (M + 1)
    | .final h => 1 ≤ h ∧ h ≠ M ∧ t = start g M (h + 1)
  proposes v b t := v = u ∧ ∃ n, f n = b ∧ 1 ≤ n ∧ t = start g M (iter M n)
  asked _ t := {_x | start g M q ≤ t}
  known _ t := {_x | start g M q ≤ t}

variable {Tx w u f g M q} [Finite V] {v : V} {t n h : Nat} {b : B}

private theorem quorum_iff (hV : 4 ≤ Nat.card V) (P : Prop) :
    2 * Nat.card V ≤ 3 * {v : V | v ≠ w ∧ P}.ncard ↔ P := by
  by_cases h : P
  · have h1 := Set.ncard_add_ncard_compl {w}
    have h2 : {v : V | v ≠ w ∧ P} = {w}ᶜ := by ext; simp [h]
    rw [Set.ncard_singleton] at h1
    rw [h2]
    exact iff_of_true (by omega) h
  · simp only [h, and_false, Set.ofPred_false, Set.ncard_empty, iff_false]
    omega

omit [Finite V] in
private theorem place (hf : Endless f) (n : Nat) : sInf {m | f m = f n} = n := by
  simp only [hf.injective.eq_iff, Set.ofPred_eq_eq_singleton, csInf_singleton]

omit [Finite V] in
private theorem silent_height (hf : Endless f) (n : Nat) :
    (oneSilent Tx w u f g M q).chain.height (f n) = iter M n :=
  congrArg (iter M) (place hf n)

private theorem silent_notarized (hV : 4 ≤ Nat.card V) (hM : 2 ≤ M) (hf : Endless f) :
    Notarized (oneSilent Tx w u f g M q).chain ((oneSilent Tx w u f g M q).votes v t) b h ↔
      b = f (upTo M h) ∧ start g M (h + 1) ≤ t := by
  constructor
  · intro hb
    induction hb with
    | genesis =>
      refine ⟨?_, Nat.zero_le _⟩
      rw [upTo, ite_eq_left (by omega)]
      exact hf.1.symm
    | block _ _ h2 hq =>
      obtain ⟨m, rfl, -, hm⟩ := (quorum_iff hV _).1 hq
      rw [silent_height hf] at h2
      refine ⟨congrArg f ?_, h2 ▸ hm⟩
      unfold iter upTo at *
      split_ifs at * <;> omega
    | skip _ hq ih =>
      obtain ⟨rfl, hm⟩ := (quorum_iff hV _).1 hq
      refine ⟨ih.1.trans (congrArg f ?_), hm⟩
      unfold upTo
      split_ifs <;> omega
  · rintro ⟨rfl, hh⟩
    induction h with
    | zero =>
      rw [upTo, ite_eq_left (by omega), hf.1]
      exact .genesis
    | succ h ih =>
      have hp := ih ((start_mono (Nat.le_succ _)).trans hh)
      by_cases e : h + 1 = M
      · have : upTo M (h + 1) = upTo M h := by unfold upTo; split_ifs <;> omega
        rw [this]
        exact .skip hp ((quorum_iff hV _).2 ⟨e, e ▸ hh⟩)
      · have e1 : upTo M (h + 1) = upTo M h + 1 := by unfold upTo; split_ifs <;> omega
        have e2 : iter M (upTo M h + 1) = h + 1 := by unfold upTo iter; split_ifs <;> omega
        rw [e1]
        exact .block hp (hf.2 _) ((silent_height hf _).trans e2)
          ((quorum_iff hV _).2 ⟨_, rfl, by omega, by rwa [e2]⟩)

private theorem silent_reached (hV : 4 ≤ Nat.card V) (hM : 2 ≤ M) (hf : Endless f) :
    (oneSilent Tx w u f g M q).Reached v t h ↔ 1 ≤ h ∧ start g M h ≤ t := by
  unfold Run.Reached
  simp only [silent_notarized hV hM hf, exists_eq_left]
  exact and_congr_right fun h1 => by rw [Nat.sub_add_cancel h1]

private theorem silent_starts (hV : 4 ≤ Nat.card V) (hM : 2 ≤ M) (hf : Endless f) :
    (oneSilent Tx w u f g M q).Starts v h t ↔ 1 ≤ h ∧ t = start g M h := by
  unfold Run.Starts
  simp only [silent_reached hV hM hf]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, le_antisymm (not_lt.1 fun h => h3 _ h ⟨h1, le_rfl⟩) h2⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨⟨h1, le_rfl⟩, fun t' ht h => absurd h.2 (not_le.2 ht)⟩

private theorem silent_stands (hV : 4 ≤ Nat.card V) (hM : 2 ≤ M) (hf : Endless f) (h1 : 1 ≤ n)
    (h2 : start g M (iter M n) ≤ t) : Stands (oneSilent Tx w u f g M q).chain
      ((oneSilent Tx w u f g M q).votes v t) (f n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have e : 1 ≤ iter M (m + 1) := by unfold iter; split_ifs <;> omega
  refine ⟨f m, iter M (m + 1) - 1, (silent_notarized hV hM hf).2 ⟨congrArg f ?_, ?_⟩, hf.2 m, ?_⟩
  · unfold iter upTo; split_ifs <;> omega
  · rwa [Nat.sub_add_cancel e]
  · rw [silent_height hf, Nat.sub_add_cancel e]

/-- An iteration with an honest leader lasts two delays, and the first one longer by `g`. -/
private theorem start_iter (hM : 2 ≤ M) (h1 : 1 ≤ n) : start g M (iter M n + 1) =
    start g M (iter M n) + if n = 1 then g + 2 * (g + 1) else 2 * (g + 1) := by
  rw [start_succ (by unfold iter; split_ifs <;> omega),
    ite_eq_right (by unfold iter; split_ifs <;> omega)]
  congr 1
  refine if_congr ?_ rfl rfl
  unfold iter; split_ifs <;> omega

private theorem start_two (hM : 2 ≤ M) : start g M 2 = g + 2 * (g + 1) := by
  rw [start_succ le_rfl, ite_eq_right (by omega), ite_eq_left rfl]; exact Nat.zero_add _

theorem silent_follows (tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a) (hV : 4 ≤ Nat.card V)
    (hu : u ≠ w) (hM : 2 ≤ M) (hq : 1 ≤ q) (hf : Endless f) :
    (oneSilent Tx w u f g M q).Follows where
  tree := tree
  delay_pos := Nat.succ_pos _
  genesis := by
    rw [← hf.1, silent_height hf]
    exact ite_eq_left (by omega)
  genuine v t z x _ hm := by
    obtain ⟨-, hm⟩ := hm
    cases x with
    | block b =>
      obtain ⟨n, hn, h1, h2⟩ := hm
      have := start_iter (g := g) hM h1
      change start g M (iter M n + 1) ≤ t at h2
      refine ⟨start g M (iter M n + 1) - (g + 1), ?_, n, hn, h1, ?_⟩ <;>
        split_ifs at this <;> omega
    | skip h =>
      obtain ⟨rfl, h2⟩ := hm
      have := start_succ (g := g) (M := h) (h := h) (by omega)
      rw [ite_eq_left rfl] at this
      change start g h (h + 1) ≤ t at h2
      exact ⟨start g h (h + 1) - (g + 1), by omega, rfl, by omega⟩
    | final h =>
      obtain ⟨h1, h2, h3⟩ := hm
      change start g M (h + 1) + (g + 1) ≤ t at h3
      exact ⟨start g M (h + 1), by omega, h1, h2, rfl⟩
  given _ _ t := ⟨subset_rfl, fun _ hx => ⟨t, le_rfl, u, hu, hx⟩⟩
  keeps v t t' h := by
    refine ⟨fun q ⟨hw, hq⟩ => ⟨hw, ?_⟩,
      fun b ⟨n, hn, h1, h2⟩ => ⟨n, hn, h1, h2.trans (Nat.add_le_add_right h _)⟩,
      fun _ hx => le_trans hx h⟩
    obtain ⟨u, x⟩ := q
    cases x with
    | block b =>
      obtain ⟨n, hn, h1, h2⟩ := hq
      exact ⟨n, hn, h1, h2.trans h⟩
    | skip h' => exact ⟨hq.1, hq.2.trans h⟩
    | final h' => exact ⟨hq.1, hq.2.1, hq.2.2.trans h⟩
  propose v hv h t hl hs := by
    obtain ⟨h1, rfl⟩ := (silent_starts hV hM hf).1 hs
    have hne : h ≠ M := fun e => hv (hl.symm.trans (ite_eq_left e))
    have e : iter M (upTo M h) = h := by unfold iter upTo; split_ifs <;> omega
    have e1 : 1 ≤ upTo M h := by unfold upTo; split_ifs <;> omega
    refine ⟨f (upTo M h), ⟨hl.symm.trans (ite_eq_right hne), _, rfl, e1, by rw [e]⟩,
      (silent_height hf _).trans e, silent_stands hV hM hf e1 (by rw [e]),
      fun x hx => ⟨_, le_rfl, ?_⟩⟩
    change start g M q ≤ start g M h at hx
    change q ≤ iter M (sInf {n | f n = f (upTo M h)})
    rw [place hf, e]
    exact not_lt.1 fun hq' => absurd (start_lt h1 hq') (not_lt.2 hx)
  noneInvented := by
    refine ⟨?_, ?_⟩
    · ext x
      change q ≤ iter M (sInf {n | f n = ⊥}) ↔ False
      rw [← hf.1, place hf, iter, ite_eq_left (by omega)]
      exact iff_of_false (by omega) id
    · rintro v - b t ⟨-, n, rfl, h1, rfl⟩ x hx
      change q ≤ iter M (sInf {m | f m = f n}) at hx
      rw [place hf] at hx
      exact start_mono hx
  authentic v t b _ hb := by
    obtain ⟨n, rfl, h1, h2⟩ := hb
    have := start_iter (g := g) hM h1
    change start g M (iter M n + 1) ≤ t + (g + 1) at h2
    refine ⟨start g M (iter M n), by split_ifs at this <;> omega, ?_, n, rfl, h1, rfl⟩
    rw [silent_height hf]
    exact ite_eq_right (by unfold iter; split_ifs <;> omega)
  proposeOnTime v _ b t h := by
    obtain ⟨rfl, n, rfl, h1, rfl⟩ := h
    rw [silent_height hf]
    exact ⟨ite_eq_right (by unfold iter; split_ifs <;> omega),
      (silent_starts hV hM hf).2 ⟨by unfold iter; split_ifs <;> omega, rfl⟩⟩
  proposeOnce _ _ a b _ _ ha hb h := by
    obtain ⟨-, m, rfl, -⟩ := ha
    obtain ⟨-, n, rfl, -⟩ := hb
    rw [silent_height hf, silent_height hf] at h
    exact congrArg f (by unfold iter at h; split_ifs at h <;> omega)
  voteOnce _ _ a b _ _ ha hb h := by
    obtain ⟨m, rfl, -⟩ := ha
    obtain ⟨n, rfl, -⟩ := hb
    rw [silent_height hf, silent_height hf] at h
    exact congrArg f (by unfold iter at h; split_ifs at h <;> omega)
  voteStands v _ b t h := by
    obtain ⟨n, rfl, h1, h2⟩ := h
    have := start_iter (g := g) hM h1
    exact ⟨⟨n, rfl, h1, h2.ge⟩, silent_stands hV hM hf h1 (by split_ifs at this <;> omega)⟩
  vote v _ b t _ hb _ _ := by
    obtain ⟨n, rfl, h1, h2⟩ := hb
    have := start_iter (g := g) hM h1
    change start g M (iter M n + 1) ≤ t + (g + 1) at h2
    refine Or.inr ⟨start g M (iter M n + 1) - (g + 1), by omega, n, rfl, h1, ?_⟩
    split_ifs at this <;> omega
  skip v _ h t := by
    simp only [silent_starts hV hM hf, silent_reached hV hM hf]
    change h = M ∧ t + (g + 1) = start g M (M + 1) ↔ ∃ t₀, (1 ≤ h ∧ t₀ = start g M h) ∧
      t = t₀ + 3 * (g + 1) ∧ ¬ (1 ≤ h + 1 ∧ start g M (h + 1) ≤ t)
    constructor
    · rintro ⟨rfl, h2⟩
      have := start_succ (g := g) (M := h) (h := h) (by omega)
      rw [ite_eq_left rfl] at this
      exact ⟨_, ⟨by omega, rfl⟩, by omega, by omega⟩
    · rintro ⟨_, ⟨h1, rfl⟩, rfl, h2⟩
      have := start_succ (g := g) (M := M) h1
      by_cases e : h = M
      · subst e
        rw [ite_eq_left rfl] at this
        exact ⟨rfl, by omega⟩
      · rw [ite_eq_right e] at this
        split_ifs at this <;> omega
  final v _ h t := by
    rw [silent_starts hV hM hf]
    change 1 ≤ h ∧ h ≠ M ∧ t = start g M (h + 1) ↔ 1 ≤ h ∧ (1 ≤ h + 1 ∧ t = start g M (h + 1)) ∧
      ∀ t', ¬ (h = M ∧ t' + (g + 1) = start g M (M + 1))
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, ⟨by omega, h3⟩, fun _ h => h2 h.1⟩
    · rintro ⟨h1, ⟨-, h3⟩, h4⟩
      refine ⟨h1, fun e => ?_, h3⟩
      have := start_succ (g := g) (M := M) (h := M) (by omega)
      rw [ite_eq_left rfl] at this
      exact h4 (start g M (M + 1) - (g + 1)) ⟨e, by omega⟩

omit [PartialOrder B] [OrderBot B] [Finite V] in
/-- The network delivers from every time from `g` on. -/
theorem silent_delivers (hM : 2 ≤ M) {g' : Nat} (hg : g ≤ g') {e : Nat} :
    (oneSilent Tx w u f g M q).Delivers g' e := by
  refine ⟨fun z hz x t hs _ v _ => ⟨hz, ?_⟩, fun z _ v _ t _ => ⟨fun q ⟨hw, hq⟩ => ⟨hw, ?_⟩,
    fun _ hx => ?_⟩, fun z _ b t hp _ v _ => ?_⟩
  · cases x with
    | block b =>
      obtain ⟨n, hn, h1, h2⟩ := hs
      refine ⟨n, hn, h1, ?_⟩
      change _ ≤ max t g' + (g + 1)
      omega
    | skip h =>
      refine ⟨hs.1, ?_⟩
      have := hs.2
      change _ ≤ max t g' + (g + 1)
      omega
    | final h =>
      refine ⟨hs.1, hs.2.1, ?_⟩
      have := hs.2.2
      change _ ≤ max t g' + (g + 1)
      omega
  · have hle : t ≤ max t g' + (g + 1) := by omega
    obtain ⟨u, x⟩ := q
    cases x with
    | block b =>
      obtain ⟨n, hn, h1, h2⟩ := hq
      exact ⟨n, hn, h1, h2.trans hle⟩
    | skip h => exact ⟨hq.1, hq.2.trans hle⟩
    | final h' => exact ⟨hq.1, hq.2.1, hq.2.2.trans hle⟩
  · change start g M q ≤ t at hx
    change start g M q ≤ max t g' + (g + 1)
    omega
  · obtain ⟨-, n, hn, h1, rfl⟩ := hp
    refine ⟨n, hn, h1, ?_⟩
    have := start_iter (g := g) hM h1
    change _ ≤ max (start g M (iter M n)) g' + (g + 1) + (g + 1)
    split_ifs at this with e
    · have h0 : start g M (iter M n) = 0 := by rw [e, iter, ite_eq_left (by omega)]; rfl
      omega
    · omega

omit [Finite V] in
/-- It does not deliver from any time before `g` on: the first proposal is late. -/
theorem silent_disturbed (hu : u ≠ w) (hM : 2 ≤ M) (hf : Endless f) {g' e : Nat} (hg : g' < g)
    (hs : g' + (g + 1) ≤ e) : ¬ (oneSilent Tx w u f g M q).Delivers g' e := by
  intro hd
  have h1 : iter M 1 = 1 := ite_eq_left (by omega)
  obtain ⟨n, hn, -, h⟩ := hd.proposed u hu (f 1) 0 ⟨rfl, 1, rfl, le_rfl, by rw [h1]; rfl⟩
    (by change max 0 g' + (g + 1) ≤ e; omega) u hu
  obtain rfl := hf.injective hn
  rw [h1, start_two hM] at h
  change _ ≤ max 0 g' + (g + 1) + (g + 1) at h
  omega

/-- Nobody reads a transaction before iteration `q` is over. -/
private theorem silent_read (tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a)
    (hV : 4 ≤ Nat.card V) (hM : 2 ≤ M) (hq : 1 ≤ q) (hf : Endless f) (x : Tx)
    (ht : t ≤ start g M q) : ¬ ∃ a, (∃ b, a ≤ b ∧ Finalized (oneSilent Tx w u f g M q).chain
      ((oneSilent Tx w u f g M q).votes v t) b) ∧
        x ∈ (oneSilent Tx w u f g M q).chain.txs a := by
  have low {n} (h : iter M n < q) : x ∉ (oneSilent Tx w u f g M q).chain.txs (f n) := fun hx => by
    change q ≤ iter M (sInf {m | f m = f n}) at hx
    rw [place hf] at hx
    omega
  have zero : iter M 0 < q := by rw [iter, ite_eq_left (by omega)]; omega
  rintro ⟨a, ⟨b, hab, rfl | ⟨h, hb, hq'⟩⟩, hx⟩
  · exact low zero (hf.1.trans (le_bot_iff.1 hab).symm ▸ hx)
  · obtain ⟨h1, -, h2⟩ := (quorum_iff hV _).1 hq'
    obtain ⟨rfl, -⟩ := (silent_notarized hV hM hf).1 hb
    have hh : h + 1 ≤ q := not_lt.1 fun hh => by
      have := start_mono (g := g) (M := M) hh.le
      omega
    obtain ⟨n, hn, rfl⟩ := hf.of_le tree hab
    refine low ?_ hx
    unfold iter upTo at *
    split_ifs at * <;> omega

private theorem silent_schedule (hV : 4 ≤ Nat.card V) (hu : u ≠ w) (hM : 2 ≤ M) (hf : Endless f)
    {t : Int} {h : Nat} (h1 : 1 ≤ h) :
    (h : Int) ≤ (system V B Tx).reached (oneSilent Tx w u f g M q) t ↔
      start g M h ≤ t.toNat := by
  have hb : BddAbove {h | ∃ v ∉ (oneSilent Tx w u f g M q).faulty,
      (oneSilent Tx w u f g M q).Reached v t.toNat h} := ⟨t.toNat + 1, fun h ⟨_, _, hh⟩ => by
    have h1 := ((silent_reached hV hM hf).1 hh).2
    have h2 := le_start (g := g) (M := M) h
    omega⟩
  refine Int.ofNat_le.trans ⟨fun hh => ?_, fun hh =>
    le_csSup hb ⟨u, hu, (silent_reached hV hM hf).2 ⟨h1, hh⟩⟩⟩
  obtain ⟨_, _, hm⟩ := Nat.sSup_mem
    ⟨1, (⟨u, hu, (silent_reached hV hM hf).2 ⟨le_rfl, Nat.zero_le _⟩⟩ :
      ∃ v ∉ (oneSilent Tx w u f g M q).faulty,
        (oneSilent Tx w u f g M q).Reached v t.toNat 1)⟩ hb
  exact (start_mono hh).trans ((silent_reached hV hM hf).1 hm).2

/-- The time at which the transactions are due. -/
def due (g M q i : Nat) : Nat := start g M q + (5 * i + 11) * (g + 1)

/-- The run shows that Simplex recovers, if the iteration with the faulty leader does not come
before the transactions are due, or the pace allows for one. -/
private theorem silent_shows [Nonempty Tx] (tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a)
    (hV : 4 ≤ Nat.card V) (hu : u ≠ w) (hM : 2 ≤ M) (hq : 2 ≤ q) (hf : Endless f) {i : Nat}
    (hi : 1 ≤ i ∨ due g M q i + 2 ≤ M) :
    LiveAgain.Shows (system V B Tx) Healthy Lucky pace
      (fun r v i => {a | ∃ b, a ≤ b ∧ Finalized r.chain (r.votes v i) b}) i g
      (oneSilent Tx w u f g M q) (start g M q : Nat) (due g M q i : Nat) := by
  obtain ⟨x⟩ := ‹Nonempty Tx›
  obtain ⟨v, hv⟩ : ∃ v, v ∉ ({w, u} : Set V) := by
    by_contra h
    push Not at h
    have h1 := Set.ncard_le_ncard (s := Set.univ) (t := {w, u}) (fun v _ => h v) (Set.toFinite _)
    have h2 := Set.ncard_insert_le w {u}
    rw [Set.ncard_singleton] at h2
    rw [Set.ncard_univ] at h1
    omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
  have big : start g M q + 11 * (g + 1) ≤ due g M q i :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) _
  have late := start_mono (g := g) (M := M) hq
  rw [start_two hM] at late
  have healed : pace.healed (system V B Tx) (oneSilent Tx w u f g M q) i g =
      ((2 * g + 1 : Nat) : Int) := by
    change max (g : Int) 0 + ((1 : Nat) : Int) * ((g + 1 : Nat) : Int) = _
    push_cast
    omega
  refine ⟨silent_follows tree hV hu hM (by omega) hf, ⟨⟨?_, silent_delivers hM le_rfl⟩, not_false⟩,
    fun g' h0 hg h => ?_, fun h h1 _ hb => ?_, ?_, ?_, ?_⟩
  · change 3 * ({w} : Set V).ncard < _
    rw [Set.ncard_singleton]
    omega
  · have e : pace.started (system V B Tx) (oneSilent Tx w u f g M q) g' = max g' 0 + 1 := by
      change max g' 0 + ((0 : Nat) : Int) * _ + 1 = _
      simp
    exact silent_disturbed hu hM hf (by omega) (by omega) h.2
  · by_cases e : h = M
    · subst e
      rcases hi with hi | hi
      · exact ⟨1, hi, fun h2 => hu ((ite_eq_right (by omega)).symm.trans h2)⟩
      · have h2 := (silent_schedule hV hu hM hf h1).1 (le_trans (by omega) hb)
        have h3 := le_start (g := g) (M := h) h
        simp only [Int.toNat_natCast] at h2
        omega
    · exact ⟨0, Nat.zero_le _, fun h2 => hu ((ite_eq_right e).symm.trans h2)⟩
  · rw [healed]
    omega
  · refine ⟨x, u, ⟨start g M q, u, le_rfl, hu, le_refl (start g M q)⟩,
      ⟨u, 0, trivial, Int.natCast_nonneg _, hu⟩,
      fun z j _ hj _ => silent_read tree hV hM (by omega) hf x (Int.ofNat_le.1 hj), ?_, hu⟩
    change ((start g M q : Nat) : Int) + ((5 * i + 10 + 1 : Nat) : Int) * ((g + 1 : Nat) : Int) ≤ _
    unfold due
    push_cast
    exact le_rfl
  · rw [healed]
    exact ⟨u, v, (2 * g + 2 : Nat), (2 * g + 3 : Nat), hv.2 ∘ Eq.symm, by omega, by omega, by omega,
      hu, hv.1, hu⟩

end Occurs

section Claim
variable [PartialOrder B] [OrderBot B] [Finite V] {f : Nat → B}

omit [PartialOrder B] [OrderBot B] in
private theorem two (hV : 4 ≤ Nat.card V) : ∃ w u : V, u ≠ w := by
  obtain ⟨w⟩ := (Nat.card_pos_iff.1 (by omega : 0 < Nat.card V)).1
  have h := Set.ncard_add_ncard_compl {w}
  rw [Set.ncard_singleton] at h
  obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (s := {w}ᶜ) (by omega)
  exact ⟨w, u, hu⟩

/-- The start of an iteration before `M` does not depend on `M`. -/
private theorem start_eq {g M M' : Nat} : ∀ {h}, h ≤ M → h ≤ M' → start g M h = start g M' h
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | h + 2, h1, h2 => by
    have := start_eq (g := g) (h := h + 1) (Nat.le_of_succ_le h1) (Nat.le_of_succ_le h2)
    simp only [start, this, show h + 1 ≠ M by omega, show h + 1 ≠ M' by omega, ↓reduceIte]

/-- **The situation occurs** at every pace and from every time. -/
theorem occurs [Nonempty Tx] (tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a)
    (hV : 4 ≤ Nat.card V) (hf : Endless f) (i : Nat) (g : Int) (hg : 0 ≤ g) :
    LiveAgain.Occurs (system V B Tx) Healthy Lucky pace .final i g := by
  obtain ⟨g, rfl⟩ := Int.eq_ofNat_of_zero_le hg
  obtain ⟨w, u, hu⟩ := two hV
  refine ⟨_, _, _, _, rfl, silent_shows (M := due g 2 2 i + 2) tree hV hu (by omega) le_rfl hf
    (Or.inr ?_)⟩
  rw [due, due, start_eq (M' := 2) (by omega) le_rfl]

/-- **It occurs also in a run that has gone past a faulty leader**, at every pace above 0. -/
theorem occurs_past [Nonempty Tx] (tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a)
    (hV : 4 ≤ Nat.card V) (hf : Endless f) (i : Nat) (g : Int) (hi : 1 ≤ i) (hg : 0 ≤ g) :
    LiveAgain.OccursPast (system V B Tx) Healthy Lucky pace Missed .final i g := by
  obtain ⟨g, rfl⟩ := Int.eq_ofNat_of_zero_le hg
  obtain ⟨w, u, hu⟩ := two hV
  refine ⟨_, _, _, _, rfl, silent_shows (M := 2) (q := 3) tree hV hu le_rfl (by omega) hf
    (Or.inl hi), (2 : Nat), ?_, ?_, 2, by omega, rfl,
    (ite_eq_left rfl : (if 2 = 2 then w else u) = w)⟩
  · refine Int.lt_add_one_iff.1 (not_le.1 fun h => ?_)
    have h1 := start_mono (g := g) (M := 2) (show 2 ≤ 2 + 1 by omega)
    have h2 := (silent_schedule hV hu le_rfl hf (h := 2 + 1) (by omega)).1 h
    have e : pace.started (system V B Tx) (oneSilent Tx w u f g 2 3) g = (g : Int) + 1 := by
      change max (g : Int) 0 + ((0 : Nat) : Int) * _ + 1 = _
      simp
    rw [e] at h2
    rw [start_two le_rfl] at h1
    omega
  · exact Int.add_one_le_iff.1 ((silent_schedule hV hu le_rfl hf (h := 2 + 1) (by omega)).2 le_rfl)

/-- **An outage occurs**, after a read that has a transaction in it. -/
theorem occurs_outage [Nonempty Tx] (tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a)
    (hV : 4 ≤ Nat.card V) (hf : Endless f) : Lasts.Occurs (system V B Tx) Outage 1 .final := by
  obtain ⟨x⟩ := ‹Nonempty Tx›
  obtain ⟨w, u, hu⟩ := two hV
  refine ⟨_, oneSilent Tx w u f 0 3 2, 5, 5, 6, 7, rfl,
    silent_follows tree hV hu (by omega) (by omega) hf,
    ⟨⟨by omega, le_rfl, by omega, silent_delivers (by omega) (Nat.zero_le _)⟩, not_false⟩, by omega,
    ⟨u, x, hu, ⟨f 2, ⟨f 2, le_rfl, Or.inr ⟨2, ?_, ?_⟩⟩, ?_⟩, u, 0, trivial,
      show ((0 : Nat) : Int) < 5 by omega, hu,
      silent_read tree hV (by omega) (by omega) hf x (Nat.zero_le _)⟩, 7, u, le_rfl, le_rfl, hu⟩
  · exact (silent_notarized hV (by omega) hf).2 ⟨rfl, show start 0 3 3 ≤ 5 by decide⟩
  · exact (quorum_iff hV _).2 ⟨by omega, by omega, show start 0 3 3 + 1 ≤ 5 by decide⟩
  · change 2 ≤ iter 3 (sInf {n | f n = f 2})
    rw [place hf]
    decide

/-- **The claim holds** for every finite set of four or more validators, every kind of transaction,
and all blocks that form a tree with an infinite chain from genesis on. -/
theorem claim [Nonempty Tx] (hV : 4 ≤ Nat.card V)
    (tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a) (hf : Endless f) : Claim V B Tx :=
  ⟨rfl, fun r _ => sound r, healthy_later, healthy_earlier, outage_earlier, neverBack,
    fun _ hr => offenders hr, always_safe, live, lasts, noneInvented, occurs tree hV hf,
    occurs_past tree hV hf, occurs_outage tree hV hf⟩

end Claim

end Consensus.Layers.Simplex

set_option linter.style.whitespace false
set_option linter.style.longLine false

/-- info: 'Consensus.Layers.Simplex.neverBack' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Simplex.neverBack

/-- info: 'Consensus.Layers.Simplex.live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Consensus.Layers.Simplex.live

/-- info: 'Consensus.Layers.Simplex.claim' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Simplex.claim
end
