module
public import ConsensusLeanTest.Layers.Neutral.Simplex
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.SuccPred.Nat
import Mathlib.Order.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring

public section

/-! # A check of the claim about Simplex

Not part of the design and not measured. The guarantees hold for all finite `V` (`neverBack`,
`oneChain`, `live`). The situation occurs (`occurs`) for two or more validators and any tree of
blocks with an infinite chain. `claim_iff` shows that the claim holds for these types and for no
others. With fewer than a third faulty nobody is convicted (`not_convict`), so final blocks never
conflict. -/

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

theorem Stands.mono {c : Chain B Tx} {b : B} (h : S ⊆ S') (hb : Stands c S b) : Stands c S' b :=
  let ⟨p, h1, h2, h3, h4⟩ := hb
  ⟨p, h1, h2.imp_right (·.mono h), h3, fun k h5 h6 => (h4 k h5 h6).mono h⟩

theorem Finalized.mono {c : Chain B Tx} {b : B} (h : S ⊆ S') (hb : Finalized c S b) :
    Finalized c S' b :=
  ⟨hb.1.mono h, fun a h1 h2 => ⟨(hb.2 a h1 h2).1.mono h, (hb.2 a h1 h2).2.mono h⟩⟩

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

/-- Walk down from the higher block to the height of the lower one. -/
private theorem walk (h0 : c.height ⊥ = 0) {b b' : B} (hb : Finalized c S b)
    (hb' : Finalized c S b') (hpos : ⊥ < b) : ∀ n a, c.height a = n → ⊥ < a → a ≤ b' →
      c.height b ≤ c.height a → b ≤ b' ∨ Third c S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn ha hab hle
    obtain ⟨hq, p, hcov, -, hlt, hskip⟩ := hb'.2 a ha hab
    rcases hle.eq_or_lt with he | he
    · by_cases hba : b = a
      · exact Or.inl (hba ▸ hab)
      · exact Or.inr (third_of (hb.2 b hpos le_rfl).1 hq ⟨hba, he⟩)
    by_cases h : c.height b ≤ c.height p
    · refine ih _ (hn ▸ hlt) p rfl (bot_lt_iff_ne_bot.2 ?_) (hcov.le.trans hab) h
      rintro rfl
      obtain ⟨-, q, -, -, hlt', -⟩ := hb.2 b hpos le_rfl
      omega
    · exact Or.inr (third_of hb.1 (hskip _ (not_le.1 h) he) rfl)

private theorem compare (h0 : c.height ⊥ = 0) {b b' : B} (hb : Finalized c S b)
    (hb' : Finalized c S b') : b ≤ b' ∨ b' ≤ b ∨ Third c S := by
  rcases eq_or_ne b ⊥ with rfl | h
  · exact Or.inl bot_le
  rcases eq_or_ne b' ⊥ with rfl | h'
  · exact Or.inr (Or.inl bot_le)
  have h := bot_lt_iff_ne_bot.2 h
  have h' := bot_lt_iff_ne_bot.2 h'
  rcases le_total (c.height b) (c.height b') with hle | hle
  · exact (walk h0 hb hb' h _ b' rfl h' le_rfl hle).imp_right Or.inr
  · exact Or.inr (walk h0 hb' hb h' _ b rfl h le_rfl hle)

/-- **Two nodes read ledgers that fit**, or what they have seen convicts a third. -/
theorem neverBack : (system V B Tx).Always .final (NeverBack Convict) := by
  intro f hf r hr
  obtain rfl := Option.some.inj hf
  constructor
  · intro v i j _ _ hij _ _ _ _ a ha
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
    rcases compare hr.genesis (hb.mono Set.subset_union_left) (hb'.mono Set.subset_union_right)
      with h | h | h
    · exact absurd ⟨b', hab.trans h, hb'⟩ hna
    · exact ⟨b, hab'.trans h, hb⟩
    · exact absurd h hc

omit [PartialOrder B] [OrderBot B] [Finite V] in
private theorem convict_self {r : Run V B Tx} {v : V} {t : Nat} (h : Third r.chain (r.votes v t)) :
    Convict r v t v t := by
  unfold Convict
  rw [Set.union_self]
  exact h

/-- **One node reads one chain**, or it has seen what convicts a third. -/
theorem oneChain : (system V B Tx).Always .final OneChain := by
  intro f hf r hr v _ i
  obtain rfl := Option.some.inj hf
  by_cases hc : Convict r v i v i
  · exact Or.inr hc
  refine Or.inl fun a ⟨x, hax, hx⟩ b ⟨y, hby, hy⟩ => ?_
  rcases compare hr.genesis hx hy with h | h | h
  · exact hr.tree a b y (hax.trans h) hby
  · exact hr.tree a b x hax (hby.trans h)
  · exact absurd (convict_self h) hc

/-- **Nobody honest commits an offence**, so with fewer than a third faulty no two views convict a
third. -/
theorem not_convict {r : Run V B Tx} (hr : r.Follows) (hF : 3 * r.faulty.ncard < Nat.card V)
    (u : V) (i : Nat) (v : V) (j : Nat) : ¬ Convict r u i v j := by
  intro h
  refine absurd (h.trans (Nat.mul_le_mul_left 3 (Set.ncard_le_ncard ?_ (Set.toFinite r.faulty))))
    (not_le.2 hF)
  rintro x ⟨a, b, ha, hb, hc⟩
  by_contra hx
  have signed {c : Vote B} (h : (x, c) ∈ r.votes u i ∪ r.votes v j) : ∃ s, r.signs x c s :=
    h.elim (fun h => (hr.genuine _ _ x c hx h).imp fun _ => And.right)
      fun h => (hr.genuine _ _ x c hx h).imp fun _ => And.right
  obtain ⟨s, ha⟩ := signed ha
  obtain ⟨s', hb⟩ := signed hb
  match a, b, hc with
  | .block _, .block _, hc => exact hc.1 (hr.voteOnce x hx _ _ s s' ha hb hc.2)
  | .final _, .skip _, rfl => exact ((hr.final x hx _ s).1 ha).2.2.2 s' hb

end Safety

/-! ## Transactions become final -/

section Live
variable [PartialOrder B] [OrderBot B] [Finite V] {r : Run V B Tx}

/-- A view shows how iteration `k` ended. -/
private def Ended (r : Run V B Tx) (v : V) (t k : Nat) : Prop :=
  Quorum (r.votes v t) (.skip k) ∨ ∃ b, r.chain.height b = k ∧ Quorum (r.votes v t) (.block b)

omit [PartialOrder B] [OrderBot B] in
private theorem Ended.view {u v : V} {s t k : Nat} (h : r.votes u s ⊆ r.votes v t)
    (he : Ended r u s k) : Ended r v t k :=
  he.imp (·.mono h) fun ⟨b, h1, h2⟩ => ⟨b, h1, h2.mono h⟩

omit [PartialOrder B] [OrderBot B] in
private theorem reached_view {u v : V} {s t h : Nat} (hs : r.votes u s ⊆ r.votes v t)
    (hh : r.Reached u s h) : r.Reached v t h :=
  ⟨hh.1, fun i h1 h2 => Ended.view hs (hh.2 i h1 h2)⟩

omit [PartialOrder B] [OrderBot B] [Finite V] in
private theorem reached_le {v : V} {t h h' : Nat} (hh : r.Reached v t h) (h1 : 1 ≤ h')
    (hle : h' ≤ h) : r.Reached v t h' :=
  ⟨h1, fun i h2 h3 => hh.2 i h2 (h3.trans_le hle)⟩

omit [PartialOrder B] [OrderBot B] [Finite V] in
private theorem reached_succ {v : V} {t h : Nat} (hh : r.Reached v t h) (he : Ended r v t h) :
    r.Reached v t (h + 1) :=
  ⟨Nat.le_add_left 1 h, fun i h1 h2 => (Nat.lt_succ_iff_lt_or_eq.1 h2).elim (hh.2 i h1)
    fun e => e ▸ he⟩

omit [PartialOrder B] [OrderBot B] [Finite V] in
private theorem starts_of {v : V} {t h : Nat} (hh : r.Reached v t h) :
    ∃ s ≤ t, r.Starts v h s := by
  classical
  have hex : ∃ s, r.Reached v s h := ⟨t, hh⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hh, Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩

/-- Votes take time, so iterations do: iteration `k` does not end before time `k`. -/
private theorem le_of_ended (hr : r.Follows) (hF : 3 * r.faulty.ncard < Nat.card V) :
    ∀ t v k, 1 ≤ k → Ended r v t k → k ≤ t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rintro v k hk (hq | ⟨b, rfl, hq⟩)
    · obtain ⟨u, hu, hm⟩ := hq.honest hF
      obtain ⟨t', ht', hs⟩ := hr.genuine v t u _ hu hm
      obtain ⟨t₀, hst, rfl, -⟩ := (hr.skip u hu k t').1 hs
      rcases hk.eq_or_lt with rfl | hk'
      · omega
      · have := ih t₀ (by omega) u (k - 1) (by omega) (hst.1.2 (k - 1) (by omega) (by omega))
        omega
    · obtain ⟨u, hu, hm⟩ := hq.honest hF
      obtain ⟨t', ht', hs⟩ := hr.genuine v t u _ hu hm
      obtain ⟨-, p, -, hp, hlt, hskip⟩ := hr.voteStands u hu b t' hs
      rcases hk.eq_or_lt with h1 | hk'
      · omega
      have he : Ended r u t' (r.chain.height b - 1) := by
        by_cases h : r.chain.height p = r.chain.height b - 1
        · refine Or.inr ⟨p, h, hp.resolve_left ?_⟩
          rintro rfl
          have := hr.genesis
          omega
        · exact Or.inl (hskip _ (by omega) (by omega))
      have := ih t' ht' u _ (by omega) he
      omega

variable {g : Nat}

omit [Finite V] in
private theorem votes_sub (hd : r.DeliversFrom g) (hr : r.Follows) {u v : V} (hu : u ∉ r.faulty)
    (hv : v ∉ r.faulty) {s t : Nat} (h : max s g + r.delay ≤ t) : r.votes u s ⊆ r.votes v t :=
  (hd.seen u hu v hv s).1.trans (hr.keeps v _ t h).1

omit [Finite V] in
private theorem vote_seen (hd : r.DeliversFrom g) (hr : r.Follows) {u v : V} (hu : u ∉ r.faulty)
    (hv : v ∉ r.faulty) {x : Vote B} {s t : Nat} (hs : r.signs u x s)
    (h : max s g + r.delay ≤ t) : (u, x) ∈ r.votes v t :=
  (hr.keeps v _ t h).1 (hd.signed u hu x s hs v hv)

private theorem reached_mono (hr : r.Follows) {v : V} {s t h : Nat} (hst : s ≤ t)
    (hh : r.Reached v s h) : r.Reached v t h := reached_view (hr.keeps v s t hst).1 hh

/-- An iteration that all have started ends within 4 delays, whoever leads it. -/
private theorem next (hr : r.Follows) (hF : 3 * r.faulty.ncard < Nat.card V)
    (hd : r.DeliversFrom g) {T h : Nat} (hT : g ≤ T) (all : ∀ v ∉ r.faulty, r.Reached v T h) :
    ∀ v ∉ r.faulty, r.Reached v (T + 4 * r.delay) (h + 1) := by
  intro v hv
  by_cases hex : ∃ u ∉ r.faulty, r.Reached u (T + 3 * r.delay) (h + 1)
  · obtain ⟨u, hu, hh⟩ := hex
    exact reached_view (votes_sub hd hr hu hv (by omega)) hh
  push Not at hex
  refine reached_succ (reached_mono hr (by omega) (all v hv))
    (Or.inl (Quorum.of_honest hF fun u hu => ?_))
  obtain ⟨t₀, ht₀, hst⟩ := starts_of (all u hu)
  have hs := (hr.skip u hu h (t₀ + 3 * r.delay)).2
    ⟨t₀, hst, rfl, fun hh => hex u hu (reached_mono hr (by omega) hh)⟩
  exact vote_seen hd hr hu hv hs (by omega)

private theorem next_many (hr : r.Follows) (hF : 3 * r.faulty.ncard < Nat.card V)
    (hd : r.DeliversFrom g) {T h : Nat} (hT : g ≤ T) (all : ∀ v ∉ r.faulty, r.Reached v T h) :
    ∀ j, ∀ v ∉ r.faulty, r.Reached v (T + j * (4 * r.delay)) (h + j) := by
  intro j
  induction j with
  | zero => simpa using all
  | succ j ih =>
    intro v hv
    have := next hr hF hd (hT.trans (Nat.le_add_right _ _)) ih v hv
    rwa [Nat.succ_mul, ← add_assoc]

/-- Every ancestor of a block that an honest node saw standing by time `τ` stands and has a quorum
in a view that contains all honest views up to `τ`. -/
private theorem ancestors (hr : r.Follows) (hF : 3 * r.faulty.ncard < Nat.card V)
    {S : Set (V × Vote B)} {τ : Nat} (hS : ∀ u ∉ r.faulty, ∀ t ≤ τ, r.votes u t ⊆ S) :
    ∀ n b u t, r.chain.height b = n → u ∉ r.faulty → t ≤ τ → Stands r.chain (r.votes u t) b →
      Quorum S (.block b) → ∀ a, ⊥ < a → a ≤ b →
        Quorum S (.block a) ∧ Stands r.chain S a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b u t hn hu ht hb hq a ha hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨hq, hb.mono (hS u hu t ht)⟩
    obtain ⟨p, hcov, hp, hh, -⟩ := hb
    have hap : a ≤ p := (hr.tree a p b hab hcov.le).elim id fun hpa =>
      (eq_or_lt_of_le hpa).elim (fun e => e.ge) fun h => absurd hlt (hcov.2 h)
    have hp := hp.resolve_left fun e => (ha.trans_le hap).ne' e
    obtain ⟨w, hw, hm⟩ := hp.honest hF
    obtain ⟨t', ht', hs⟩ := hr.genuine u t w _ hw hm
    exact ih _ (hn ▸ hh) p w t' rfl hw (ht'.le.trans ht) (hr.voteStands w hw p t' hs).2
      (hp.mono (hS u hu t ht)) a ha hap

/-- **An honest leader's block becomes final** within 4 delays of the first start of its
iteration, with all that the leader knew by then. -/
private theorem good (hr : r.Follows) (hF : 3 * r.faulty.ncard < Nat.card V)
    (hd : r.DeliversFrom g) {h σ : Nat} (hL : r.leader h ∉ r.faulty) (hσ : g ≤ σ)
    (first : ∃ w ∉ r.faulty, r.Reached w σ h)
    (least : ∀ v ∉ r.faulty, ∀ t, r.Reached v t h → σ ≤ t) {v : V} (hv : v ∉ r.faulty) {s : Nat}
    (hs : σ + 4 * r.delay ≤ s) :
    ∃ b, r.chain.height b = h ∧ Finalized r.chain (r.votes v s) b ∧
      ∀ x ∈ r.known (r.leader h) σ, ∃ a ≤ b, x ∈ r.chain.txs a := by
  have hΔ := hr.delay_pos
  obtain ⟨w₀, hw₀, hfirst⟩ := first
  obtain ⟨l, hl, hst⟩ := starts_of
    (reached_view (votes_sub hd hr hw₀ hL (t := σ + r.delay) (by omega)) hfirst)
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
  have reach : ∀ u ∉ r.faulty, r.Reached u (l + r.delay) h := fun u hu =>
    reached_view (votes_sub hd hr hL hu (by omega)) hst.1
  -- by `σ + 3Δ` everybody sees a quorum for the block
  have quorum : ∀ u ∉ r.faulty, Quorum (r.votes u (σ + 3 * r.delay)) (.block b) := by
    intro u hu
    by_cases hex : ∃ w ∉ r.faulty, Ended r w (l + r.delay) h
    · obtain ⟨w, hw, hq | ⟨a, ha, hq⟩⟩ := hex
      · obtain ⟨z, hz, hm⟩ := hq.honest hF
        obtain ⟨t', ht', hsig⟩ := hr.genuine w _ z _ hz hm
        have := late z hz t' hsig
        omega
      · obtain ⟨z, hz, hm⟩ := hq.honest hF
        obtain ⟨t', -, hsig⟩ := hr.genuine w _ z _ hz hm
        obtain rfl := only z hz a t' hsig ha
        exact hq.mono (votes_sub hd hr hw hu (by omega))
    push Not at hex
    refine Quorum.of_honest hF fun w hw => ?_
    have hb := (hr.keeps w _ (l + r.delay) (by omega)).2.1 (hd.proposed _ hL b l hprop w hw)
    rcases hr.vote w hw b (l + r.delay) hb
      (hstand.mono (votes_sub hd hr hL hw (by omega))) (hht.symm ▸ reach w hw)
      (fun hh => hex w hw (hh.2 h hst.1.1 (by omega))) with
      ⟨t', ht', hsig⟩ | ⟨a, t', ht', ha, hsig⟩
    · have := late w hw t' (hht ▸ hsig)
      omega
    · obtain rfl := only w hw a t' hsig (ha.trans hht)
      exact vote_seen hd hr hw hu hsig (by omega)
  have ended : ∀ u ∉ r.faulty, r.Reached u (σ + 3 * r.delay) (h + 1) := fun u hu =>
    reached_succ (reached_mono hr (by omega) (reach u hu)) (Or.inr ⟨b, hht, quorum u hu⟩)
  have noskip : ∀ u ∉ r.faulty, ∀ t, ¬ r.signs u (.skip h) t := by
    intro u hu t ht
    obtain ⟨-, -, -, hn⟩ := (hr.skip u hu h t).1 ht
    exact hn (reached_mono hr (late u hu t ht) (ended u hu))
  refine ⟨b, hht, ⟨Quorum.of_honest hF fun u hu => ?_, ?_⟩,
    fun x hx => htx x ((hr.keeps _ σ l hσl).2.2 hx)⟩
  · obtain ⟨t, ht, hst'⟩ := starts_of (ended u hu)
    rw [hht]
    refine vote_seen hd hr hu hv ((hr.final u hu h t).2 ⟨hst.1.1, hst', ?_, noskip u hu⟩) (by omega)
    refine (hst'.1.2 h hst.1.1 (Nat.lt_succ_self h)).resolve_left fun hq => ?_
    obtain ⟨z, hz, hm⟩ := hq.honest hF
    obtain ⟨t', -, hsig⟩ := hr.genuine u _ z _ hz hm
    exact noskip z hz t' hsig
  · exact ancestors hr hF (τ := l) (fun u hu t ht => votes_sub hd hr hu hv (by omega)) _ b _ l rfl
      hL le_rfl hstand ((quorum v hv).mono (hr.keeps v _ s (by omega)).1)

/-- **Transactions become final.** -/
theorem live : (system V B Tx).Promises .final (LiveAgain Healthy Lucky pace) := by
  classical
  intro f hf r hr
  obtain rfl := Option.some.inj hf
  right
  rintro i g ⟨hF, hd⟩ luck x t t' ⟨ht0, w, hw, hx⟩ hle - v hv
  have hΔ := hr.delay_pos
  set T := max t.toNat g.toNat + r.delay with hT
  have known : ∀ u ∉ r.faulty, x ∈ r.known u T := fun u hu => (hd.seen w hw u hu _).2 hx
  -- the first iteration that no honest node has started by `T`
  have hex : ∃ h, 1 ≤ h ∧ ∀ u ∉ r.faulty, ¬ r.Reached u T h := by
    refine ⟨T + 2, by omega, fun u _ hh => ?_⟩
    have := le_of_ended hr hF T u (T + 1) (by omega) (hh.2 (T + 1) (by omega) (by omega))
    omega
  obtain ⟨m, ⟨hm1, hm⟩, hmin⟩ : ∃ m, (1 ≤ m ∧ ∀ u ∉ r.faulty, ¬ r.Reached u T m) ∧
      ∀ k < m, ¬ (1 ≤ k ∧ ∀ u ∉ r.faulty, ¬ r.Reached u T k) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩
  have hm2 : 2 ≤ m := by
    rcases hm1.eq_or_lt with rfl | h
    · exact absurd ⟨le_rfl, fun i h1 h2 => absurd h1 (by omega)⟩ (hm v hv)
    · exact h
  obtain ⟨u, hu, hh⟩ : ∃ u ∉ r.faulty, r.Reached u T (m - 1) := by
    have := hmin (m - 1) (by omega)
    push Not at this
    exact this (by omega)
  have all : ∀ z ∉ r.faulty, r.Reached z (T + 5 * r.delay) m := by
    have h1 := next hr hF hd (T := T + r.delay) (h := m - 1) (by omega) fun z hz =>
      reached_view (votes_sub hd hr hu hz (by omega)) hh
    intro z hz
    have h2 := h1 z hz
    rw [Nat.sub_add_cancel hm1] at h2
    exact reached_mono hr (by omega) h2
  obtain ⟨j, hj, hL⟩ := luck m hm1
  have hfirst : ∃ σ, ∃ z ∉ r.faulty, r.Reached z σ (m + j) :=
    ⟨_, v, hv, next_many hr hF hd (by omega) all j v hv⟩
  have hσ := Nat.find_min' hfirst ⟨v, hv, next_many hr hF hd (by omega) all j v hv⟩
  have hTσ : T < Nat.find hfirst := by
    by_contra h
    obtain ⟨z, hz, h1⟩ := Nat.find_spec hfirst
    exact hm z hz (reached_le (reached_mono hr (not_lt.1 h) h1) hm1 (by omega))
  have hj' : j * (4 * r.delay) ≤ i * (4 * r.delay) := Nat.mul_le_mul_right _ hj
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
  obtain ⟨b, -, hb, htx⟩ := good hr hF hd hL (by omega) (Nat.find_spec hfirst)
    (fun z hz s h => Nat.find_min' hfirst ⟨z, hz, h⟩)
    hv (s := t'.toNat) (by omega)
  obtain ⟨a, hab, hxa⟩ := htx x ((hr.keeps _ T _ hTσ.le).2.2 (known _ hL))
  exact ⟨a, ⟨b, hab, hb⟩, hxa⟩

end Live

/-! ## The situation occurs

Everybody is honest. Blocks are proposed along one infinite chain `f` that starts at genesis: `f h`
is proposed in iteration `h`. No other block is seen. All start iteration `h` at time `2 * h - 2`,
and a message takes one unit of time. -/

section Occurs
variable [PartialOrder B] [OrderBot B]

/-- An infinite chain of blocks from genesis on. -/
@[expose] def Endless (f : Nat → B) : Prop := f 0 = ⊥ ∧ ∀ n, f n ⋖ f (n + 1)

theorem Endless.injective {f : Nat → B} (hf : Endless f) : Function.Injective f :=
  (strictMono_nat_of_lt_succ fun n => (hf.2 n).lt).injective

variable (V Tx) [Finite V] [Nonempty V]

/-- The run. Everybody knows all transactions, and every block has them all. -/
noncomputable def steady (f : Nat → B) : Run V B Tx where
  chain := ⟨fun b => sInf {n | f n = b}, fun _ => Set.univ⟩
  delay := 1
  faulty := ∅
  leader _ := Classical.arbitrary V
  votes _ t := {q | match q.2 with
    | .block b => ∃ n, f n = b ∧ 1 ≤ n ∧ 2 * n ≤ t
    | .skip _ => False
    | .final h => 1 ≤ h ∧ 2 * h + 1 ≤ t}
  blocks _ t := {b | ∃ n, f n = b ∧ 1 ≤ n ∧ 2 * n - 1 ≤ t}
  signs _ x t := match x with
    | .block b => ∃ n, f n = b ∧ 1 ≤ n ∧ t = 2 * n - 1
    | .skip _ => False
    | .final h => 1 ≤ h ∧ t = 2 * h
  proposes v b t := v = Classical.arbitrary V ∧ ∃ n, f n = b ∧ 1 ≤ n ∧ t = 2 * n - 2
  known _ _ := Set.univ

private theorem quorum_const (P : Prop) : 2 * Nat.card V ≤ 3 * {_v : V | P}.ncard ↔ P := by
  have : 0 < Nat.card V := Nat.card_pos
  by_cases h : P
  · simp only [h, Set.ofPred_true, Set.ncard_univ, iff_true]; omega
  · simp only [h, Set.ofPred_false, Set.ncard_empty, iff_false]; omega

variable {V Tx} {f : Nat → B} {v : V} {t n h : Nat}

omit [Finite V] in
private theorem steady_height (hf : Endless f) (n : Nat) :
    (steady V Tx f).chain.height (f n) = n := by
  change sInf {m | f m = f n} = n
  simp only [hf.injective.eq_iff, Set.ofPred_eq_eq_singleton, csInf_singleton]

omit [PartialOrder B] [OrderBot B] in
private theorem steady_block {b : B} : Quorum ((steady V Tx f).votes v t) (.block b) ↔
    ∃ n, f n = b ∧ 1 ≤ n ∧ 2 * n ≤ t :=
  quorum_const V _

omit [PartialOrder B] [OrderBot B] in
private theorem steady_skip : ¬ Quorum ((steady V Tx f).votes v t) (.skip h) :=
  (quorum_const V False).1

private theorem steady_reached (hf : Endless f) :
    (steady V Tx f).Reached v t h ↔ 1 ≤ h ∧ 2 * h - 2 ≤ t := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases h1.eq_or_lt with rfl | h3
    · exact Nat.zero_le _
    obtain hq | ⟨b, hb, hq⟩ := h2 (h - 1) (by omega) (by omega)
    · exact absurd hq steady_skip
    · obtain ⟨n, rfl, -, hn⟩ := steady_block.1 hq
      rw [steady_height hf] at hb
      omega
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i h3 h4 =>
      Or.inr ⟨f i, steady_height hf i, steady_block.2 ⟨i, rfl, h3, by omega⟩⟩⟩

private theorem steady_starts (hf : Endless f) :
    (steady V Tx f).Starts v h t ↔ 1 ≤ h ∧ t = 2 * h - 2 := by
  unfold Run.Starts
  simp only [steady_reached hf]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, le_antisymm (not_lt.1 fun h => h3 _ h ⟨h1, le_rfl⟩) h2⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨⟨h1, le_rfl⟩, fun t' ht h => absurd h.2 (not_le.2 ht)⟩

private theorem steady_stands (hf : Endless f) (h1 : 1 ≤ n) (h2 : 2 * n - 2 ≤ t) :
    Stands (steady V Tx f).chain ((steady V Tx f).votes v t) (f n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
  refine ⟨f m, hf.2 m, ?_, ?_, fun h h3 h4 => ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | h
    · exact Or.inl hf.1
    · exact Or.inr (steady_block.2 ⟨m, rfl, h, by omega⟩)
  · rw [steady_height hf, steady_height hf]; omega
  · rw [steady_height hf] at h3 h4; omega

theorem steady_follows (tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a) (hf : Endless f) :
    (steady V Tx f).Follows where
  tree := tree
  delay_pos := Nat.one_pos
  genesis := hf.1 ▸ steady_height hf 0
  genuine v t u x _ hm := by
    cases x with
    | block b =>
      obtain ⟨n, hn, h1, h2⟩ := hm
      change 2 * n ≤ t at h2
      exact ⟨2 * n - 1, by omega, n, hn, h1, rfl⟩
    | skip h => exact hm.elim
    | final h =>
      obtain ⟨h1, h2⟩ := hm
      change 2 * h + 1 ≤ t at h2
      exact ⟨2 * h, by omega, h1, rfl⟩
  keeps v t t' h := by
    refine ⟨fun q hq => ?_, fun b ⟨n, hn, h1, h2⟩ => ⟨n, hn, h1, h2.trans h⟩, fun _ h => h⟩
    obtain ⟨u, x⟩ := q
    cases x with
    | block b =>
      obtain ⟨n, hn, h1, h2⟩ := hq
      exact ⟨n, hn, h1, h2.trans h⟩
    | skip h => exact hq
    | final h' => exact ⟨hq.1, hq.2.trans h⟩
  propose v _ h t hl hs := by
    obtain ⟨h1, rfl⟩ := (steady_starts hf).1 hs
    exact ⟨f h, ⟨hl.symm, h, rfl, h1, rfl⟩, steady_height hf h, steady_stands hf h1 le_rfl,
      fun x _ => ⟨f h, le_rfl, trivial⟩⟩
  authentic v t b _ hb := by
    obtain ⟨n, rfl, h1, h2⟩ := hb
    change 2 * n - 1 ≤ t at h2
    exact ⟨2 * n - 2, by omega, rfl, n, rfl, h1, rfl⟩
  proposeOnTime v _ b t h := by
    obtain ⟨hv, n, rfl, h⟩ := h
    rw [steady_height hf]
    exact ⟨hv.symm, (steady_starts hf).2 h⟩
  proposeOnce _ _ a b _ _ ha hb h := by
    obtain ⟨-, m, rfl, -⟩ := ha
    obtain ⟨-, n, rfl, -⟩ := hb
    rw [steady_height hf, steady_height hf] at h
    exact congrArg f h
  voteOnce _ _ a b _ _ ha hb h := by
    obtain ⟨m, rfl, -⟩ := ha
    obtain ⟨n, rfl, -⟩ := hb
    rw [steady_height hf, steady_height hf] at h
    exact congrArg f h
  voteStands v _ b t h := by
    obtain ⟨n, rfl, h1, rfl⟩ := h
    exact ⟨⟨n, rfl, h1, le_rfl⟩, steady_stands hf h1 (by omega)⟩
  vote v _ b t hb _ _ _ := by
    obtain ⟨n, rfl, h1, h2⟩ := hb
    exact Or.inr ⟨f n, 2 * n - 1, h2, rfl, n, rfl, h1, rfl⟩
  skip v _ h t := by
    refine ⟨fun h => h.elim, ?_⟩
    rintro ⟨t₀, hs, rfl, hn⟩
    obtain ⟨h1, rfl⟩ := (steady_starts hf).1 hs
    refine hn ((steady_reached hf).2 ⟨by omega, ?_⟩)
    change _ ≤ _ + 3 * 1
    omega
  final v _ h t := by
    rw [steady_starts hf]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨h1, ⟨by omega, by omega⟩,
        ⟨f h, steady_height hf h, steady_block.2 ⟨h, rfl, h1, le_rfl⟩⟩, fun _ h => h⟩
    · rintro ⟨h1, ⟨-, rfl⟩, -⟩
      exact ⟨h1, by omega⟩

omit [PartialOrder B] [OrderBot B] in
theorem steady_healthy (g : Int) : Healthy (steady V Tx f) g := by
  refine ⟨?_, fun u _ x t hs v _ => ?_, fun u _ v _ t => ⟨fun q hq => ?_, fun _ h => h⟩,
    fun u _ b t hp v _ => ?_⟩
  · change 3 * (∅ : Set V).ncard < _
    rw [Set.ncard_empty]
    exact Nat.card_pos
  · have hle : t + 1 ≤ max t g.toNat + 1 := by omega
    cases x with
    | block b =>
      obtain ⟨n, hn, h1, rfl⟩ := hs
      exact ⟨n, hn, h1, le_trans (by omega) hle⟩
    | skip h => exact hs.elim
    | final h =>
      obtain ⟨h1, rfl⟩ := hs
      exact ⟨h1, hle⟩
  · have hle : t ≤ max t g.toNat + 1 := by omega
    obtain ⟨u, x⟩ := q
    cases x with
    | block b =>
      obtain ⟨n, hn, h1, h2⟩ := hq
      exact ⟨n, hn, h1, h2.trans hle⟩
    | skip h => exact hq
    | final h' => exact ⟨hq.1, hq.2.trans hle⟩
  · obtain ⟨-, n, hn, h1, rfl⟩ := hp
    refine ⟨n, hn, h1, ?_⟩
    change 2 * n - 1 ≤ max (2 * n - 2) g.toNat + 1
    omega

end Occurs

/-- **The situation occurs** for blocks that form a tree with an infinite chain. -/
theorem occurs [PartialOrder B] [OrderBot B] [Finite V] [Nontrivial V] [Nonempty Tx]
    (tree : ∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a) {f : Nat → B} (hf : Endless f)
    (i : Nat) (g : Int) : LiveAgain.Occurs (system V B Tx) Healthy Lucky pace i g := by
  obtain ⟨x⟩ := ‹Nonempty Tx›
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact ⟨steady V Tx f, ⟨steady_follows tree hf, not_false⟩, steady_healthy g,
    fun _ _ => ⟨0, Nat.zero_le _, Set.notMem_empty _⟩,
    ⟨x, 0, _, u, ⟨le_rfl, u, Set.notMem_empty _, trivial⟩, le_rfl, trivial, Set.notMem_empty _⟩,
    ⟨u, v, _, _, huv, lt_add_one _, lt_add_one _, trivial, Set.notMem_empty _, Set.notMem_empty _,
      Set.notMem_empty _⟩⟩

/-! ## No other types will do -/

section Needed
variable [PartialOrder B] [OrderBot B] [Finite V] {r : Run V B Tx} {g : Nat}

/-- Final blocks get arbitrarily high. -/
private theorem finals (hr : r.Follows) (hF : 3 * r.faulty.ncard < Nat.card V)
    (hd : r.DeliversFrom g) (luck : ∀ h, 1 ≤ h → ∃ j, r.leader (h + j) ∉ r.faulty) {v : V}
    (hv : v ∉ r.faulty) (n : Nat) :
    ∃ t b, n ≤ r.chain.height b ∧ Finalized r.chain (r.votes v t) b := by
  classical
  obtain ⟨j, hL⟩ := luck (g + n + 2) (by omega)
  have hex : ∃ σ, ∃ z ∉ r.faulty, r.Reached z σ (g + n + 2 + j) :=
    ⟨_, v, hv, by
      have := next_many hr hF hd (T := g) (h := 1) le_rfl
        (fun _ _ => ⟨le_rfl, fun i h1 h2 => absurd h1 (by omega)⟩) (g + n + 1 + j) v hv
      rwa [show 1 + (g + n + 1 + j) = g + n + 2 + j by omega] at this⟩
  obtain ⟨z, hz, h1⟩ := Nat.find_spec hex
  have := le_of_ended hr hF _ z (g + n + 1 + j) (by omega) (h1.2 _ (by omega) (by omega))
  obtain ⟨b, hb, hfin, -⟩ := good hr hF hd hL (by omega) (Nat.find_spec hex)
    (fun z hz s h => Nat.find_min' hex ⟨z, hz, h⟩) hv le_rfl
  exact ⟨_, b, by omega, hfin⟩

/-- In a healthy and lucky run the final blocks form an infinite chain. -/
private theorem exists_endless (hr : r.Follows) (hF : 3 * r.faulty.ncard < Nat.card V)
    (hd : r.DeliversFrom g) (luck : ∀ h, 1 ≤ h → ∃ j, r.leader (h + j) ∉ r.faulty) {v : V}
    (hv : v ∉ r.faulty) : ∃ f : Nat → B, Endless f := by
  let C := {a : B // ∃ t b, a ≤ b ∧ Finalized r.chain (r.votes v t) b}
  have step (a : C) : ∃ c : C, a.1 ⋖ c.1 := by
    obtain ⟨a, t, b, hab, hb⟩ := a
    obtain ⟨t', b', hh, hb'⟩ := finals hr hF hd luck hv (r.chain.height b + 1)
    have hbb : b ≤ b' := by
      rcases eq_or_ne b ⊥ with rfl | h
      · exact bot_le
      have h' : b' ≠ ⊥ := by rintro rfl; have := hr.genesis; omega
      exact (walk hr.genesis (hb.mono (hr.keeps v t (max t t') (le_max_left ..)).1)
        (hb'.mono (hr.keeps v t' (max t t') (le_max_right ..)).1) (bot_lt_iff_ne_bot.2 h) _ b' rfl
        (bot_lt_iff_ne_bot.2 h') le_rfl (by omega)).resolve_right fun h =>
          not_convict hr hF v _ v _ (convict_self h)
    -- go down from `b'` to the block right above `a`
    have down : ∀ n x, r.chain.height x = n → x ≤ b' → a < x → ∃ c ≤ b', a ⋖ c := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x hn hx hax
        obtain ⟨-, p, hp, -, hlt, -⟩ := hb'.2 x (bot_le.trans_lt hax) hx
        rcases hr.tree a p x hax.le hp.le with h | h
        · rcases h.eq_or_lt with rfl | h
          · exact ⟨x, hx, hp⟩
          · exact ih _ (hn ▸ hlt) p rfl (hp.le.trans hx) h
        · rcases h.eq_or_lt with rfl | h
          · exact ⟨x, hx, hp⟩
          · exact absurd hax (hp.2 h)
    obtain ⟨c, hc, hac⟩ := down _ b' rfl le_rfl
      ((hab.trans hbb).lt_of_ne fun e => by
        obtain rfl := le_antisymm hbb (e ▸ hab); omega)
    exact ⟨⟨c, t', b', hc, hb'⟩, hac⟩
  choose next hnext using step
  obtain ⟨t, b, -, hb⟩ := finals hr hF hd luck hv 0
  exact ⟨fun n => (next^[n] ⟨⊥, t, b, bot_le, hb⟩).1, rfl, fun n => by
    beta_reduce
    rw [Function.iterate_succ_apply']; exact hnext _⟩

end Needed

/-- **For which types the claim holds.** There are finitely many validators, at least two of them,
and a transaction. The blocks form a tree with an infinite chain from genesis on. A run needs all
of this: without two validators no readers can be compared, and transactions become final for
ever only on an infinite chain. -/
theorem claim_iff [PartialOrder B] [OrderBot B] : Claim V B Tx ↔
    Finite V ∧ Nontrivial V ∧ Nonempty Tx ∧ (∀ a b c : B, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a) ∧
      ∃ f : Nat → B, Endless f := by
  constructor
  · rintro ⟨-, -, -, -, h⟩
    obtain ⟨r, ⟨hr, -⟩, ⟨hF, hd⟩, luck, ⟨x, -⟩, u, v, _, _, huv, -, -, -, hu, -⟩ := h 0 0 le_rfl
    have : Finite V := Nat.finite_of_card_ne_zero (by omega)
    exact ⟨this, ⟨u, v, huv⟩, ⟨x⟩, hr.tree, exists_endless hr hF hd
      (fun h h1 => (luck h h1).imp fun _ => And.right) hu⟩
  · rintro ⟨_, _, _, tree, f, hf⟩
    exact ⟨rfl, neverBack, oneChain, live, fun i g _ => occurs tree hf i g⟩

/-- **The claim holds** for blocks numbered by `ℕ`, any two or more validators and any
transactions. -/
theorem claim [Finite V] [Nontrivial V] [Nonempty Tx] : Claim V Nat Tx :=
  claim_iff.2 ⟨‹_›, ‹_›, ‹_›, fun a b _ _ _ => le_total a b, id, rfl, fun n =>
    Order.covBy_add_one n⟩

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

/-- info: 'Consensus.Layers.Simplex.claim_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in #print axioms Consensus.Layers.Simplex.claim_iff
end
