
namespace Consensus.EpbsGoldilocks.Votes

variable {V W α : Type*} [Finite V] {signer : W → V} {C : Set V} {c : Nat} {T T' P : Set W}

/-- The pool `P` has the vote, or two votes of its signer. -/
def Held (signer : W → V) (P : Set W) (w : W) : Prop :=
  w ∈ P ∨ ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ signer a = signer w ∧ signer b = signer w

/-- The votes `T` confirm: in a regular confirmation from the pool `P` they are the only ones of
their signers there and a majority of its at most `c` voters; in an optimistic one they are three
quarters of `c`. -/
def Confirm (signer : W → V) (c : Nat) (T : Set W) : Option (Set W) → Prop
  | some P => (signer '' P).ncard ≤ c ∧ (∀ w ∈ T, w ∈ P ∧ ∀ a ∈ P, signer a = signer w → a = w) ∧
      (signer '' P).ncard < 2 * (signer '' T).ncard
  | none => 3 * c ≤ 4 * (signer '' T).ncard

/-- Votes held by a pool, and the counted votes there for something else, have different signers. -/
theorem disjoint_count (hT : ∀ w ∈ T, Held signer P w)
    (hT' : ∀ w ∈ T', w ∈ P ∧ ∀ a ∈ P, signer a = signer w → a = w)
    (h : ¬ ∃ w ∈ T, w ∈ T') :
    (signer '' T).ncard + (signer '' T').ncard ≤ (signer '' P).ncard := by
  have hd : Disjoint (signer '' T) (signer '' T') := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
    obtain ⟨-, hu⟩ := hT' w' hw'
    rcases hT w hw with hp | ⟨a, ha, b, hb, hne, hsa, hsb⟩
    · exact h ⟨w, hw, hu w hp he.symm ▸ hw'⟩
    · exact hne ((hu a ha (hsa.trans he.symm)).trans (hu b hb (hsb.trans he.symm)).symm)
  rw [← Set.ncard_union_eq hd]
  refine Set.ncard_le_ncard ?_
  rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
  · rcases hT w hw with hp | ⟨a, ha, -, -, -, hsa, -⟩
    · exact ⟨w, hp, rfl⟩
    · exact ⟨a, ha, hsa⟩
  · exact ⟨w, (hT' w hw).1, rfl⟩

/-- **Two confirmations of one slot count a common vote**, when each regular one holds the votes
that the other counts, and two optimistic ones have fewer than half of the committee `C` faulty. -/
theorem Confirm.meet {p p' : Option (Set W)} (h : Confirm signer c T p)
    (h' : Confirm signer c T' p') (forth : ∀ P ∈ p', ∀ w ∈ T, Held signer P w)
    (back : ∀ P ∈ p, ∀ w ∈ T', Held signer P w)
    (one : p = none → p' = none → signer '' T ⊆ C ∧ signer '' T' ⊆ C ∧
      C.ncard ≤ c ∧ ∃ F : Set V, 2 * (C ∩ F).ncard < c ∧
      ∀ w ∈ T, ∀ w' ∈ T', signer w = signer w' → signer w ∉ F → w = w') :
    ∃ w ∈ T, w ∈ T' := by
  by_contra hn
  have hn' : ¬ ∃ w ∈ T', w ∈ T := fun ⟨w, a, b⟩ => hn ⟨w, b, a⟩
  rcases p with _ | P <;> rcases p' with _ | P'
  · obtain ⟨hC, hC', hc, F, hF, he⟩ := one rfl rfl
    have hi := Set.ncard_union_add_ncard_inter (signer '' T) (signer '' T')
    have hu := Set.ncard_le_ncard (Set.union_subset hC hC')
    have hs : signer '' T ∩ signer '' T' ⊆ C ∩ F := by
      rintro _ ⟨⟨w, hw, rfl⟩, w', hw', hs⟩
      refine ⟨hC ⟨w, hw, rfl⟩, by_contra fun hf => hn ⟨w, hw, ?_⟩⟩
      exact he w hw w' hw' hs.symm hf ▸ hw'
    have := Set.ncard_le_ncard hs
    change 3 * _ ≤ _ at h h'
    omega
  · have := disjoint_count (forth P' rfl) h'.2.1 hn
    have := h'.1
    have := h'.2.2
    change 3 * _ ≤ _ at h
    omega
  · have := disjoint_count (back P rfl) h.2.1 hn'
    have := h.1
    have := h.2.2
    change 3 * _ ≤ _ at h'
    omega
  · have := disjoint_count (forth P' rfl) h'.2.1 hn
    have := disjoint_count (back P rfl) h.2.1 hn'
    have := h.2.2
    have := h'.2.2
    omega

/-- **A confirmation counts a vote of an honest validator**, when the honest voters of a regular
one outnumber the faulty seats, and fewer than half of the seats of an optimistic one are faulty. -/
theorem Confirm.honest {p : Option (Set W)} (h : Confirm signer c T p) {F : Set V}
    (reg : ∀ P ∈ p, signer '' P ⊆ C ∧ (C ∩ F).ncard < (signer '' P \ F).ncard)
    (opt : p = none → signer '' T ⊆ C ∧ 2 * (C ∩ F).ncard < c) : ∃ w ∈ T, signer w ∉ F := by
  by_contra! hn
  rcases p with _ | P
  · obtain ⟨hC, _⟩ := opt rfl
    change 3 * _ ≤ _ at h
    have := Set.ncard_le_ncard (s := signer '' T) (t := C ∩ F)
      (by rintro _ ⟨w, hw, rfl⟩; exact ⟨hC ⟨w, hw, rfl⟩, hn w hw⟩)
    omega
  · obtain ⟨hC, _⟩ := reg P rfl
    obtain ⟨-, hP, hm⟩ := h
    have hT : signer '' T ⊆ signer '' P ∩ F := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨w, (hP w hw).1, rfl⟩, hn w hw⟩
    have := Set.ncard_le_ncard hT
    have := Set.ncard_le_ncard (Set.inter_subset_inter_left F hC)
    have := Set.ncard_inter_add_ncard_sdiff_eq_ncard (signer '' P) F (Set.toFinite _)
    omega

end Consensus.EpbsGoldilocks.Votes

namespace Consensus.EpbsGoldilocks

open Model Votes
open private supporter_admitted_early regular_early_relay_at_call sleepy_optimistic_support_input
  regular_held_pooled regular_participants_seated regular_margin_of_ready_casts
  regular_support_rooted from ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant

open private mem_score_set from
  ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V]
  {r : (epbsSystem ep V).Run} {b : Time} {s : Nat} {x z : Node}

open Classical in
/-- A regular score confirms: the votes it counts are the only ones of their signers. -/
theorem confirm_of_score {n c : Nat} {α : Type} {Q : Declaration n α} {q : α → Prop}
    (h : Q.participants.card < 2 * Q.score q) (hc : Q.participants.card ≤ c) :
    Confirm Ballot.signer c {a | a ∈ Q.held ∧ a ∈ Q.support ∧ q a.target ∧
      ∀ c ∈ Q.held, c.signer = a.signer → c = a} (some ↑Q.held) := by
  unfold Declaration.score at h
  have hp : (Ballot.signer '' (↑Q.held : Set (Ballot n α))).ncard = Q.participants.card := by
    rw [← Finset.coe_image, Set.ncard_coe_finset]; rfl
  refine ⟨hp.trans_le hc, fun a ha => ⟨ha.1, ha.2.2.2⟩, hp.trans_lt (h.trans_le
    (Nat.mul_le_mul_left 2 ?_))⟩
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard fun k hk => ?_
  obtain ⟨-, hc, a, ha, rfl, hs, hxa⟩ := mem_score_set.mp hk
  exact ⟨a, ⟨ha, hs, hxa, fun c hc' hce => Finset.card_le_one.mp hc c
    (Finset.mem_filter.mpr ⟨hc', hce⟩) a (Finset.mem_filter.mpr ⟨ha, rfl⟩)⟩, rfl⟩

theorem HoldsOrEquivocates.held {n : Nat} {α : Type} {Q : Declaration n α} {v : Ballot n α}
    (h : HoldsOrEquivocates Q v) : Held Ballot.signer (↑Q.held : Set (Ballot n α)) v :=
  h.imp id fun ⟨a, ha, b, hb, hne, _, _, h1, h2, _⟩ => ⟨a, ha, b, hb, hne, h1, h2⟩

theorem majorities_share_ballot' {n : Nat} {α : Type} (P Q : Declaration n α) (p q : α → Prop)
    (hPQ : ∀ v ∈ P.support, HoldsOrEquivocates Q v)
    (hQP : ∀ v ∈ Q.support, HoldsOrEquivocates P v)
    (hP : P.participants.card < 2 * P.score p) (hQ : Q.participants.card < 2 * Q.score q) :
    ∃ v ∈ P.held, p v.target ∧ q v.target :=
  let ⟨v, h, h'⟩ := (confirm_of_score hP (le_max_left _ _)).meet (C := ∅)
    (confirm_of_score hQ (le_max_right _ _)) (by rintro _ ⟨⟩ v h; exact (hPQ v h.2.1).held)
    (by rintro _ ⟨⟩ v h; exact (hQP v h.2.1).held) nofun
  ⟨v, h.1, h.2.2.1, h'.2.2.1⟩

theorem quorum_meets_majority' {n : Nat} {α : Type} (Q : Declaration n α) (X : Finset (Ballot n α))
    (p q : α → Prop) (c : Nat) (hXp : ∀ v ∈ X, p v.target)
    (hX : ∀ v ∈ X, HoldsOrEquivocates Q v) (hXc : 3 * c ≤ 4 * (X.image Ballot.signer).card)
    (hPc : Q.participants.card ≤ c) (hQ : Q.participants.card < 2 * Q.score q) :
    ∃ v ∈ Q.held, p v.target ∧ q v.target := by
  rw [← Set.ncard_coe_finset, Finset.coe_image] at hXc
  obtain ⟨v, h, h'⟩ := Confirm.meet (C := ∅) (p := none) hXc (confirm_of_score hQ hPc)
    (by rintro _ ⟨⟩ v h; exact (hX v h).held) nofun nofun
  exact ⟨v, h'.1, hXp v h, h'.2.2.1⟩

theorem quorums_share_ballot' {n : Nat} {α : Type} (X Y : Finset (Ballot n α)) (p q : α → Prop)
    (C F : Finset (Fin n)) (c : Nat) (hXp : ∀ v ∈ X, p v.target) (hYq : ∀ v ∈ Y, q v.target)
    (hXC : X.image Ballot.signer ⊆ C) (hYC : Y.image Ballot.signer ⊆ C) (hC : C.card ≤ c)
    (hF : 2 * (C ∩ F).card < c)
    (hX : 3 * c ≤ 4 * (X.image Ballot.signer).card) (hY : 3 * c ≤ 4 * (Y.image Ballot.signer).card)
    (hone : ∀ a ∈ X, ∀ b ∈ Y, a.signer = b.signer → a.signer ∉ F → a = b) :
    ∃ v : Ballot n α, p v.target ∧ q v.target := by
  rw [← Set.ncard_coe_finset, Finset.coe_image] at hX hY
  rw [← Finset.coe_subset, Finset.coe_image] at hXC hYC
  rw [← Set.ncard_coe_finset, Finset.coe_inter] at hF
  obtain ⟨v, h, h'⟩ := Confirm.meet (p := none) (p' := none) hX hY nofun nofun fun _ _ =>
    ⟨hXC, hYC, (Set.ncard_coe_finset C).trans_le hC, _, hF, hone⟩
  exact ⟨v, hXp v h, hYq v h'⟩

/-- The keys that are faulty by `t`. -/
def faultyKeys (r : (epbsSystem ep V).Run) (t : Time) : Set (Fin (Fintype.card V)) :=
  {k | ¬ r.2.point.HonestAt (r.2.key k) t}

/-- An honest confirmation of `x` in slot `s`: reader, event, the votes `T` it counts, and the pool
of a regular one. -/
structure Source (r : (epbsSystem ep V).Run) (s : Nat) (x : Node) (y : V) (i : Nat)
    (T : Set (HeadVote (Fintype.card V))) (pool : Option (Set (HeadVote (Fintype.card V)))) :
    Prop where
  lt : i < r.2.events.length
  honest : r.2.point.HonestAt y (evtTime r i)
  confirm : Confirm Ballot.signer (r.2.sel (.c1 s)).card T pool
  above : ∀ a ∈ T, RunExtends r x a.target
  early : ∀ a ∈ T, a.slot = s ∧ ∃ k, SendOrAdmitAt r y k (.head a) ∧
    r.2.point.HonestAt y (evtTime r k) ∧ 0 ≤ evtTime r k ∧
      evtTime r k < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC
  emitted : ∀ a ∈ T, r.2.point.HonestAt (r.2.key a.signer) (evtTime r i) →
    ∃ j ≤ i, EmittedAt r a j ∧ (pool ≠ none → j < i)
  opt : pool = none → Ballot.signer '' T ⊆ ↑(r.2.sel (.c1 s)) ∧ 4 * r.1.ΔAC * s ≤ evtTime r i ∧
     evtTime r i ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC

/-- A regular confirmation holds every vote that an honest node had by `t_s + 2Δ`. -/
theorem Source.held (hv : (epbsSystem ep V).Valid r) (svc : ACServiceBefore r b) {y w : V}
    {j p : Nat} {f : LogEntry (Family.params (Reads.atCut r w j))}
    (hf : (eventLog r w j)[p]? = some f) {q : Tally (Fintype.card V)} (hq : q ∈ tallyDelta f)
    (hk : q.kind = .regular) (hw : r.2.point.HonestAt w (evtTime r j)) (hb : evtTime r j ≤ b)
    {a : HeadVote (Fintype.card V)} (ha : a.slot = q.slot ∧ ∃ k, SendOrAdmitAt r y k (.head a) ∧
      r.2.point.HonestAt y (evtTime r k) ∧ 0 ≤ evtTime r k ∧
        evtTime r k < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC) :
    Held Ballot.signer (↑q.heads.held : Set (HeadVote (Fintype.card V))) a := by
  obtain ⟨hs, k, hak, hh, h0, he⟩ := ha
  obtain ⟨ℓ, hℓ⟩ := tallyDelta_ac hf hq
  exact (regular_early_relay_at_call hv svc hh hak h0 hw hf hℓ (tallyDelta_eq f ▸ hq) hk hs hb
    (hs ▸ he)).imp id fun ⟨u, hu, v, hv, hne, _, _, h1, h2, _⟩ => ⟨u, hu, v, hv, hne, h1, h2⟩

open Classical in
/-- The votes behind a regular confirmation. -/
theorem source_regular (hv : (epbsSystem ep V).Valid r) {y : V} {i p : Nat}
    {e : LogEntry (Family.params (Reads.atCut r y i))} (he : (eventLog r y i)[p]? = some e)
    {q : Tally (Fintype.card V)} (hq : q ∈ tallyDelta e) (hk : q.kind = .regular)
    (hx : Confirmation.getConfirmation q.frame q.slot q.heads = some x)
    (hy : r.2.point.HonestAt y (evtTime r i)) :
    ∃ T, Source r q.slot x y i T (some ↑q.heads.held) := by
  have hqr := (mem_talliesAt_iff hv).mpr ⟨p, e, he, hq⟩
  obtain ⟨hi, _⟩ := Family.regular_event hv y hqr hk
  refine ⟨_, hi, hy, confirm_of_score (Confirmation.deepest_spec hx).1.2
      (Finset.card_le_card (regular_participants_seated hv hqr hk)),
    fun a ha => runExtends_of_tally hv hi hy hqr ha.2.2.1,
    fun a ha => supporter_admitted_early hv hy hqr hi (.inl hk) ha.2.1, fun a ha hh => ?_, nofun⟩
  · obtain ⟨u, hu, _⟩ := regular_held_pooled hv hqr hk ha.1
    obtain ⟨j, hj, hem⟩ := pool_ballot_emitted hv hi.le hu fun hf =>
      hh (r.2.point.faultyAt_mono (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r
        hv).cutTime_mono i (i + 1) (Nat.le_succ i) hi) hf)
    exact ⟨j, hj.le, hem, fun _ => hj⟩

open Classical in
/-- The votes behind an optimistic confirmation. -/
theorem source_optimistic (hv : (epbsSystem ep V).Valid r) (budget : OptimisticCommitteeBudget r)
    {y : V} {i p : Nat} {e : LogEntry (Family.params (Reads.atCut r y i))}
    (he : (eventLog r y i)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y i)))} (hℓ : e.cut = .ac ℓ)
    {U : State (Fintype.card V)} (hu : OptimisticInput e ℓ (evtTime r i) U)
    (hs : s = (Family.params (Reads.atCut r y i)).slot (evtTime r i))
    (hx : let sp := Family.params (Reads.atCut r y i)
      let t := evtTime r i
      let Φ := eraseFrame ℓ.frame
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) (hy : r.2.point.HonestAt y (evtTime r i)) :
    ∃ T, Source r s x y i T none := by
  obtain ⟨q, S, hi, hq, hk, hqs, -, hS, hm⟩ :=
    sleepy_optimistic_support_input hv budget he hℓ hu hs hx
  obtain ⟨-, -, hpool⟩ := AC.optTally_iff.mp (Family.optimistic_event hv y hq hk)
  have pool : ∀ a ∈ S, ∃ u, (a, u) ∈ (Reads.atCut r y (i + 1)).node.ac.heads := fun a ha =>
    let ⟨u, hu, _⟩ := hpool a (hm a ha).1; ⟨u, hu⟩
  have early := fun a (ha : a ∈ S) => supporter_admitted_early hv hy hq hi (.inr hk) (hm a ha).1
  have hC := (show r.2.ExecutionValid from hv).selValid (.c1 s)
  change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at hC
  have ht := (slottedConfirmation_time (s := s) hv (slottedConfirmation_iff.mpr
    ⟨e, he, ℓ, hℓ, .inr ⟨hs, U, hu, hx⟩⟩))
  have ht2 : evtTime r i < 4 * r.1.ΔAC * s + 2 * r.1.ΔAC := by
    simp only [Confirmation.optimisticSelect] at hx
    split at hx
    · rename_i hg; rw [hs]; exact hg.2.2
    · contradiction
  refine ⟨↑S, hi, hy, ?_, fun a ha => runExtends_of_tally hv hi hy hq (hm a ha).2,
    fun a ha => hqs ▸ early a ha, fun a ha hh => ?_, fun _ => ⟨?_, ht.1, ht2.le⟩⟩
  · change 3 * _ ≤ _
    rw [← Finset.coe_image, Set.ncard_coe_finset, hC, min_comm]
    exact hS
  · obtain ⟨u, hu⟩ := pool a ha
    obtain ⟨j, hj, hem⟩ := pool_ballot_emitted hv hi hu hh
    exact ⟨j, by omega, hem, fun h => (h rfl).elim⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨u, hu⟩ := pool a ha
    exact hqs ▸ (early a ha).1 ▸ (Compat.seated_iff.mp (Compat.seated_atCut hv y (i + 1))).2 _ hu

/-- Fewer than half of the seats are faulty by `t_s + 2Δ`. -/
theorem optimistic_faults (hv : (epbsSystem ep V).Valid r) (budget : OptimisticCommitteeBudget r)
    {i : Nat} (hi : i < r.2.events.length) (h0 : 4 * r.1.ΔAC * s ≤ evtTime r i)
    (h2 : evtTime r i ≤ 4 * r.1.ΔAC * s + 2 * r.1.ΔAC) (y : V) :
    2 * ((↑(r.2.sel (.c1 s)) : Set _) ∩ faultyKeys r (evtTime r i)).ncard <
      (r.2.sel (.c1 s)).card := by
  classical
  have hC := (show r.2.ExecutionValid from hv).selValid (.c1 s)
  change (r.2.sel (.c1 s)).card = min ep.headSeats (Fintype.card V) at hC
  have hne : (r.2.sel (.c1 s)).Nonempty := Finset.card_pos.mp (by
    rw [hC]; exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  have := budget s _ h0 (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r
    hv).cutTime_le_horizon (i + 1) hi) h2 hne
  rw [hC, min_comm, show (↑(r.2.sel (.c1 s)) : Set _) ∩
    faultyKeys r (evtTime r i) = ↑((r.2.sel (.c1 s)).filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) (evtTime r i)) by ext; simp [faultyKeys],
    Set.ncard_coe_finset]
  exact this

theorem origins_same_slot' (clean : CleanRun r) (svc : ACServiceBefore r b)
    (budget : OptimisticCommitteeBudget r) (hx : OriginBy r b s x) (hz : OriginBy r b s z) :
    CompatibleNodes r x z := by
  have hv := clean.1
  have src : ∀ {x}, OriginBy r b s x → ∃ y i T pool, Source r s x y i T pool ∧
      ∀ P ∈ pool, ∀ w a, (a.slot = s ∧ ∃ k, SendOrAdmitAt r w k (.head a) ∧
        r.2.point.HonestAt w (evtTime r k) ∧ 0 ≤ evtTime r k ∧
          evtTime r k < 4 * r.1.ΔAC * a.slot + 2 * r.1.ΔAC) → Held Ballot.signer P a := by
    rintro x ⟨y, i, p, hi, ht, hy, hx⟩
    obtain ⟨e, he, ℓ, hℓ, ⟨q, hq, hk, rfl, hc⟩ | ⟨hs, U, hu, hc⟩⟩ := slottedConfirmation_iff.mp hx
    · have hq := (tallyDelta_eq e).symm ▸ hq
      obtain ⟨T, hT⟩ := source_regular hv he hq hk hc hy
      refine ⟨y, i, T, _, hT, ?_⟩
      rintro _ ⟨⟩ w a ha
      exact Source.held hv svc he hq hk hy ht ha
    · obtain ⟨T, hT⟩ := source_optimistic hv budget he hℓ hu hs hc hy
      exact ⟨y, i, T, _, hT, nofun⟩
  obtain ⟨y, i, T, p, h, hold⟩ := src hx
  obtain ⟨w, j, T', p', h', hold'⟩ := src hz
  obtain ⟨a, ha, ha'⟩ := h.confirm.meet h'.confirm (fun P hP a ha => hold' P hP y a (h.early a ha))
    (fun P hP a ha => hold P hP w a (h'.early a ha)) fun hp hp' => by
      refine ⟨(h.opt hp).1, (h'.opt hp').1, (Set.ncard_coe_finset _).le, faultyKeys r (max (evtTime r i) (evtTime r j)), ?_, fun a ha c hc hac hf => ?_⟩
      · rcases le_total (evtTime r i) (evtTime r j) with hij | hij
        · rw [max_eq_right hij]
          exact optimistic_faults hv budget h'.lt (h'.opt hp').2.1 (h'.opt hp').2.2 w
        · rw [max_eq_left hij]
          exact optimistic_faults hv budget h.lt (h.opt hp).2.1 (h.opt hp).2.2 w
      · have hh := not_not.mp hf
        obtain ⟨k, -, hk, -⟩ := h.emitted a ha fun hf => hh (r.2.faultyAt_mono (le_max_left _ _) hf)
        obtain ⟨l, -, hl, -⟩ := h'.emitted c hc fun hf =>
          hh (hac ▸ r.2.faultyAt_mono (le_max_right _ _) hf)
        exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a c k l hk hl hac
          ((h.early a ha).1.trans (h'.early c hc).1.symm)
  exact run_extends_total clean (h.above a ha) (h'.above a ha')

/-- An honest vote behind a confirmation, from the bound on faulty seats. -/
theorem Source.supporter (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat} {T pool}
    (h : Source r s x y i T pool)
    (reg : ∀ P ∈ pool, Ballot.signer '' P ⊆ ↑(r.2.sel (.c1 s)) ∧ ((↑(r.2.sel (.c1 s)) : Set _) ∩ faultyKeys r (evtTime r i)).ncard <
      (Ballot.signer '' P \ faultyKeys r (evtTime r i)).ncard)
    (opt : pool = none → 2 * ((↑(r.2.sel (.c1 s)) : Set _) ∩ faultyKeys r (evtTime r i)).ncard <
      (r.2.sel (.c1 s)).card) :
    ∃ w j k a, HonestHeadAt r w j k a ∧ EmittedAt r a j ∧ j ≤ i ∧ (pool ≠ none → j < i) ∧
      a.slot = s ∧ RunExtends r x a.target := by
  obtain ⟨a, ha, hF⟩ := h.confirm.honest reg fun hp => ⟨(h.opt hp).1, opt hp⟩
  obtain ⟨j, hj, hem, hlt⟩ := h.emitted a ha (not_not.mp hF)
  obtain ⟨Q, hQ, ha', hw⟩ := emittedAt_iff.mp hem
  obtain ⟨p, hp⟩ := honestHeadAt_of_recorded hv hQ ha' hw
  exact ⟨_, j, p, a, hp, hem, hj, hlt, (h.early a ha).1, h.above a ha⟩

open Classical in
theorem regular_selection_supporter_emitted' (hv : (epbsSystem ep V).Valid r) {b : Time}
    (svc : ACServiceBefore r b)
    (budget : ∀ s : Nat, let t := 4 * r.1.ΔAC * s + r.1.ΔAC
      let d := 4 * r.1.ΔAC * s + 6 * r.1.ΔAC
      let K := (r.2.sel (.c1 s)).map r.2.key.toEmbedding
      d ≤ r.2.horizon → (r.2.sel (.c1 s)).Nonempty → (r.2.point.faultyAt d ∩ K).card <
        ((r.2.point.retain d).readyAt (19 * r.1.ΔAC) t ∩ K).card)
    {y : V} {j p : Nat} {x : Node}
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {q : Tally (Fintype.card V)} (hq : q ∈ tallyDelta e) (hk : q.kind = .regular)
    (hx : Confirmation.getConfirmation q.frame q.slot q.heads = some x)
    (hy : r.2.point.HonestAt y (evtTime r j)) (hb : evtTime r j ≤ b) :
    ∃ w i k a, HonestHeadAt r w i k a ∧ EmittedAt r a i ∧ i < j ∧
      a.slot = q.slot ∧ RunExtends r x a.target := by
  have hC := (show r.2.ExecutionValid from hv).selValid (.c1 q.slot)
  change (r.2.sel (.c1 q.slot)).card = min ep.headSeats (Fintype.card V) at hC
  have hne : (r.2.sel (.c1 q.slot)).Nonempty := Finset.card_pos.mp (by
    rw [hC]; exact lt_min ep.headSeats_pos (Fintype.card_pos_iff.mpr ⟨y⟩))
  obtain ⟨T, hT⟩ := source_regular hv he hq hk hx hy
  obtain ⟨w, i, k, a, h1, h2, -, h3, h4, h5⟩ := hT.supporter hv (by
    rintro _ ⟨⟩
    have := regular_margin_of_ready_casts hv svc he hℓ hq hk hy hb
      (fun _ hh ht => ht.symm ▸ budget q.slot (ht ▸ hh) hne)
    have hs := Finset.coe_subset.mpr (regular_participants_seated hv
      ((mem_talliesAt_iff hv).mpr ⟨p, e, he, hq⟩) hk)
    refine ⟨by rwa [Declaration.participants, Finset.coe_image] at hs, ?_⟩
    rw [← Finset.coe_image, show faultyKeys r (evtTime r j) = ↑(Finset.univ.filter fun k =>
      ¬ r.2.point.HonestAt (r.2.key k) (evtTime r j)) by ext; simp [faultyKeys],
      ← Finset.coe_inter, ← Finset.coe_sdiff, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact this) nofun
  exact ⟨w, i, k, a, h1, h2, h3 nofun, h4, h5⟩

theorem optimistic_selection_supporter_emitted' (hv : (epbsSystem ep V).Valid r)
    (budget : OptimisticCommitteeBudget r)
    {y : V} {j p s : Nat} {x : Node} (hy : r.2.point.HonestAt y (evtTime r j))
    {e : LogEntry (Family.params (Reads.atCut r y j))} (he : (eventLog r y j)[p]? = some e)
    {ℓ : Goldilocks.ACLabel (epbsAC (Family.params (Reads.atCut r y j)))} (hℓ : e.cut = .ac ℓ)
    {U : State (Fintype.card V)} (hu : OptimisticInput e ℓ (evtTime r j) U)
    (hs : s = (Family.params (Reads.atCut r y j)).slot (evtTime r j))
    (hx : let sp := Family.params (Reads.atCut r y j)
      let t := evtTime r j
      let Φ := eraseFrame ℓ.frame
      Confirmation.optimisticSelect sp Φ t (AC.joined sp U t) (AC.veto sp U Φ t)
        (U.headView Φ (sp.slot t) ⊤) = some x) :
    ∃ w i k a, HonestHeadAt r w i k a ∧ EmittedAt r a i ∧ i ≤ j ∧
      a.slot = s ∧ RunExtends r x a.target := by
  obtain ⟨T, hT⟩ := source_optimistic hv budget he hℓ hu hs hx hy
  obtain ⟨w, i, k, a, h1, h2, h3, -, h⟩ := hT.supporter hv nofun fun _ =>
    optimistic_faults hv budget hT.lt (hT.opt rfl).2.1 (hT.opt rfl).2.2 y
  exact ⟨w, i, k, a, h1, h2, h3, h⟩

theorem prefixKernel_of_steps' {b : Time} (clean : CleanRun r)
    (same : ∀ s x z, OriginBy r b s x → OriginBy r b s z → CompatibleNodes r x z)
    (supporter : ∀ s z, OriginBy r b s z → ∃ y i p v, HonestHeadAt r y i p v ∧
      evtTime r i ≤ b ∧ v.slot = s ∧ RunExtends r z v.target)
    (carry : ∀ s,
      (∀ k l x z, k ≤ s → l ≤ s → OriginBy r b k x → OriginBy r b l z → CompatibleNodes r x z) →
      (∀ k x, OriginBy r b k x → ∀ y i p v, HonestHeadAt r y i p v →
        evtTime r i ≤ b → k < v.slot → v.slot ≤ s → RunExtends r x v.target) →
      ∀ k x, OriginBy r b k x → ∀ y i p v, HonestHeadAt r y i p v →
        evtTime r i ≤ b → k < v.slot → v.slot ≤ s + 1 → RunExtends r x v.target)
    (readOrigin : ∀ y T, T ≤ b → ReadyRead ep r y T →
      let L := Reads.atCut r y (((epbsSystem ep V).trace r).endCut T)
      let a := confirmedRead r y T
      let f : Node := ⟨L.node.fg.F.root, .pending⟩
      a = ⟨ep.genesisRoot, .pending⟩ ∨
        (∃ s x, OriginBy r T s x ∧ 4 * r.1.ΔAC * s ≤ T ∧ RunExtends r a x) ∨
        (RunExtends r a f ∧ (f = ⟨ep.genesisRoot, .pending⟩ ∨
          ∃ s x, OriginBy r T s x ∧ 4 * r.1.ΔAC * s ≤ T ∧ RunExtends r f x))) :
    PrefixKernel r b := by
  have agree : ∀ s, (∀ k x, OriginBy r b k x → ∀ y i p v, HonestHeadAt r y i p v →
      evtTime r i ≤ b → k < v.slot → v.slot ≤ s → RunExtends r x v.target) →
      ∀ k l x z, k ≤ s → l ≤ s → OriginBy r b k x → OriginBy r b l z → CompatibleNodes r x z := by
    intro s votes
    have lt : ∀ k l x z, l ≤ s → k < l → OriginBy r b k x → OriginBy r b l z →
        CompatibleNodes r x z := fun k l x z hl hkl hx hz =>
      let ⟨y, i, p, v, hv, ht, hs, h⟩ := supporter l z hz
      run_extends_total clean (votes k x hx y i p v hv ht (hs ▸ hkl) (hs ▸ hl)) h
    intro k l x z hk hl hx hz
    rcases lt_trichotomy k l with h | rfl | h
    · exact lt k l x z hl h hx hz
    · exact same k x z hx hz
    · exact (lt l k z x hk h hz hx).symm
  have votes : ∀ s k x, OriginBy r b k x → ∀ y i p v, HonestHeadAt r y i p v →
      evtTime r i ≤ b → k < v.slot → v.slot ≤ s → RunExtends r x v.target := by
    intro s
    induction s with
    | zero => intros; omega
    | succ s ih => exact carry s (agree s ih) ih
  exact ⟨fun s t x z => agree (max s t) (votes _) s t x z (le_max_left ..) (le_max_right ..),
    fun s x hx y i p v hv ht hs => votes v.slot s x hx y i p v hv ht hs le_rfl, readOrigin⟩

end Consensus.EpbsGoldilocks
#print axioms Consensus.EpbsGoldilocks.origins_same_slot'
#print axioms Consensus.EpbsGoldilocks.regular_selection_supporter_emitted'
#print axioms Consensus.EpbsGoldilocks.optimistic_selection_supporter_emitted'
#print axioms Consensus.EpbsGoldilocks.prefixKernel_of_steps'
