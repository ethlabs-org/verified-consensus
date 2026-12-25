module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Spec.System

/-!
# What the ePBS calls leave unchanged

One place for the facts that a proof needs about a single AC or node call: the state fields that a
call keeps, when a stamp or a ballot read passes a cut, and the slot and duty arithmetic of the node
clock. Everything here follows from the definitions in `Spec`, so any proof file can import it.
-/

public section

namespace Consensus.EpbsGoldilocks
open Goldilocks.AC (ACParams ETime)

theorem eraseBlock_root {n : Nat} (B : Beacon n) : (eraseBlock B).root = B.root := by
  cases B; rfl

theorem eraseBlock_idem {n : Nat} (B : Beacon n) : eraseBlock (eraseBlock B) = eraseBlock B := by
  rfl

/-- Refined ancestry in the erased frame is refined ancestry in the frame. -/
theorem extends_of_eraseFrame {n : Nat} {Φ : Frame n} {x y : Node}
    (h : Extends (eraseFrame Φ) x y) : Extends Φ x y := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨_, ⟨B, hB, rfl⟩, hr, hc⟩ := he
    refine ih.tail ⟨B, hB, hr, ?_⟩
    rcases hc with hc | ⟨hp, _, ⟨C, hC, rfl⟩, hCr, hbind⟩
    · exact Or.inl hc
    · exact Or.inr ⟨hp, C, hC, hCr, hbind⟩

/-- Readiness persists when the envelope and sample pools grow. -/
theorem readyPayload_mono {n : Nat} {C : Beacon n} {A B : State n}
    (h : ReadyPayload C A.holds A.sampled id) (he : ∀ x ∈ A.envelopes, x ∈ B.envelopes)
    (ho : ∀ x ∈ A.observations, x ∈ B.observations) : ReadyPayload C B.holds B.sampled id :=
  let ⟨P, ⟨u, hu⟩, hb, ⟨w, hw⟩⟩ := h
  ⟨P, ⟨u, he _ hu⟩, hb, ⟨w, ho _ hw⟩⟩

theorem Confirmation.deepest_mem {n : Nat} {Φ : Frame n} {f : Node → Prop} {x : Node}
    (h : Confirmation.deepest Φ f = some x) : f x := by
  unfold Confirmation.deepest at h
  split at h
  · rename_i he
    exact (Option.some.inj h) ▸ he.choose_spec.1
  · cases h

namespace AC

/-! ## Stamps and ballot reads -/

theorem stamp_lt_iff {α : Type} {entries : List (α × Time)} {ok : α → Prop} {cut : ETime} :
    State.stamp entries ok < cut ↔ ∃ e ∈ entries, ok e.1 ∧ ETime.of e.2 < cut := by
  classical
  have fold (u : ETime) :
      entries.foldl (fun u e => if ok e.1 then min u (ETime.of e.2) else u) u < cut ↔
        u < cut ∨ ∃ e ∈ entries, ok e.1 ∧ ETime.of e.2 < cut := by
    induction entries generalizing u with
    | nil => simp
    | cons e es ih =>
      simp only [List.foldl_cons, ih, List.mem_cons, exists_eq_or_imp]
      by_cases h : ok e.1
      · simp [h, min_lt_iff, or_assoc]
      · simp [h]
  simpa only [State.stamp, not_top_lt, false_or] using fold ⊤

theorem headStamp_lt_iff {n : Nat} {A : State n} {Φ : Frame n} {v : HeadVote n} {cut : ETime} :
    A.headStamp Φ v < cut ↔
    (∃ B ∈ Φ.tree, B.root = v.target.root ∧ B.slot ≤ v.slot ∧
      (B.slot = v.slot → v.target.status = .pending)) ∧
    (∃ B u, (B,u) ∈ A.blocks ∧ B.root = v.target.root ∧ ETime.of u < cut) ∧
    (v.target.status = .full → ∃ E u, (E,u) ∈ A.envelopes ∧ ETime.of u < cut ∧
      ∃ B w, (B,w) ∈ A.blocks ∧ B.root = v.target.root ∧ E.Binds B id) := by
  classical
  unfold State.headStamp State.targetStamp
  split
  · rename_i h
    rw [and_iff_right h]
    split_ifs with hs
    · simp only [hs, max_lt_iff, stamp_lt_iff, true_implies, Prod.exists]
      constructor
      · rintro ⟨hb,E,u,he,hBind,hcut⟩
        exact ⟨hb,E,u,he,hcut,hBind⟩
      · rintro ⟨hb,E,u,he,hcut,hBind⟩
        exact ⟨hb,E,u,he,hBind,hcut⟩
    · simp only [hs, stamp_lt_iff, false_implies, and_true, Prod.exists]
  · rename_i h
    simp only [not_top_lt, h, false_and]

theorem mem_read_held {n : Nat} {α : Type} {pool : Pool n α} {s : Nat} {cut : ETime}
    {stamp : Ballot n α → ETime} {v : Ballot n α} :
    v ∈ (pool.read s cut stamp).held ↔ ∃ u, (v,u) ∈ pool ∧ v.slot = s ∧ ETime.of u < cut := by
  classical
  unfold Pool.read
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨b,u⟩,⟨hm,hs,hu⟩,rfl⟩
    exact ⟨u,hm,hs,hu⟩
  · rintro ⟨u,hm,hs,hu⟩
    exact ⟨(v,u),⟨hm,hs,hu⟩,rfl⟩

theorem mem_read_support {n : Nat} {α : Type} {pool : Pool n α} {s : Nat} {cut : ETime}
    {stamp : Ballot n α → ETime} {v : Ballot n α} :
    v ∈ (pool.read s cut stamp).support ↔
      v ∈ (pool.read s cut stamp).held ∧ stamp v < cut := by
  classical
  exact Finset.mem_filter

theorem beacon_eq_of_mem {sp : ACParams} {Φ : Frame sp.n}
    (unique : ∀ B ∈ Φ.tree, ∀ C ∈ Φ.tree, B.root = C.root → B = C)
    {X : Beacon sp.n} {x : Node} (hX : X ∈ Φ.tree) (hx : X.root = x.root) :
    beacon sp Φ x = X := by
  unfold beacon
  split
  · rename_i h
    exact unique _ h.choose_spec.1 X hX (h.choose_spec.2.trans hx.symm)
  · rename_i h
    exact (h ⟨X, hX, hx⟩).elim

/-! ## The outcomes of a call -/

section Outcomes

variable (sp : ACParams) {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- **A receipt** adds at most the message `m` itself, stamped now, to its own pool. A received
envelope also stamps its payload, unless the payload already has a stamp. -/
theorem receive_eq (A : State sp.n) (t : Time) (m : Message sp.n) :
    ∃ hs ps os es pl, receive sp A t m = {A with
        heads := hs ++ A.heads, ptc := ps ++ A.ptc, offers := A.offers ++ os
        envelopes := es ++ A.envelopes, observations := pl ++ A.observations} ∧
      (∀ e ∈ hs, m = .head e.1 ∧ e.2 = t ∧ e.1.slot ≤ sp.slot t) ∧
      (∀ e ∈ ps, m = .ptc e.1 ∧ e.2 = t ∧ e.1.slot ≤ sp.slot t) ∧
      (∀ b ∈ os, m = .bid b) ∧
      (∀ e ∈ es, m = .envelope e.1 ∧ e.2 = t ∧ e.1.root ≠ sp.genesisRoot) ∧
      ∀ o ∈ pl, o.2 = t ∧ m = .observation o.1 := by
  classical
  have pool {α : Type} (P : Pool sp.n α) (v : Ballot sp.n α) : ∃ l,
      P.receive sp t (fun _ => True) v = l ++ P ∧ ∀ e ∈ l, e = (v, t) ∧ v.slot ≤ sp.slot t := by
    unfold Pool.receive
    dsimp only
    split
    · rename_i h
      exact ⟨[(v, t)], rfl, List.forall_mem_singleton.mpr ⟨rfl, h.2.1⟩⟩
    · exact ⟨[], rfl, List.forall_mem_nil _⟩
  have none {α : Type} {Q : α → Prop} : ∀ e ∈ ([] : List α), Q e := List.forall_mem_nil _
  cases m with
  | head v =>
    obtain ⟨l, hl, h⟩ := pool A.heads v
    refine ⟨l, [], [], [], [], ?_, fun e he => ?_, none, none, none, none⟩
    · simp only [receive, hl, List.nil_append, List.append_nil]
    · obtain ⟨rfl, hs⟩ := h e he
      exact ⟨rfl, rfl, hs⟩
  | ptc v =>
    obtain ⟨l, hl, h⟩ := pool A.ptc v
    refine ⟨[], l, [], [], [], ?_, none, fun e he => ?_, none, none, none⟩
    · simp only [receive, hl, List.nil_append, List.append_nil]
    · obtain ⟨rfl, hs⟩ := h e he
      exact ⟨rfl, rfl, hs⟩
  | bid b =>
    simp only [receive]
    split
    · exact ⟨[], [], [], [], [], by simp, none, none, none, none, none⟩
    · exact ⟨[], [], [b], [], [], by simp, none, none, List.forall_mem_singleton.mpr rfl, none,
        none⟩
  | envelope P =>
    simp only [receive]
    split
    · exact ⟨[], [], [], [], [], by simp, none, none, none, none, none⟩
    rename_i hn
    exact ⟨[], [], [], [(P, t)], [], by simp, none, none, none,
      List.forall_mem_singleton.mpr ⟨rfl, rfl, fun h => hn (.inr h)⟩, none⟩
  | observation o =>
    simp only [receive]
    split
    · exact ⟨[], [], [], [], [], by simp, none, none, none, none, none⟩
    · exact ⟨[], [], [], [], [(o, t)], by simp, none, none, none, none,
        List.forall_mem_singleton.mpr ⟨rfl, rfl⟩⟩

/-- A HEAD in the pool after a receipt was there, or is the received one, stamped now. -/
theorem receive_heads {A : State sp.n} {t : Time} {m : Message sp.n} {e}
    (he : e ∈ (receive sp A t m).heads) :
    e ∈ A.heads ∨ m = .head e.1 ∧ e.2 = t ∧ e.1.slot ≤ sp.slot t := by
  obtain ⟨hs, _, _, _, _, h, hh, -⟩ := receive_eq sp A t m
  rw [h] at he
  exact (List.mem_append.mp he).symm.imp_right (hh e)

/-- An envelope held after a receipt was held, or is the received one, stamped now. -/
theorem receive_envelopes {A : State sp.n} {t : Time} {m : Message sp.n} {e}
    (he : e ∈ (receive sp A t m).envelopes) :
    e ∈ A.envelopes ∨ m = .envelope e.1 ∧ e.2 = t ∧ e.1.root ≠ sp.genesisRoot := by
  obtain ⟨_, _, _, es, _, h, -, -, -, hE, -⟩ := receive_eq sp A t m
  rw [h] at he
  exact (List.mem_append.mp he).symm.imp_right (hE e)

/-- A payload stamp after a receipt was there, or is that of the received envelope. -/
theorem receive_observations {A : State sp.n} {t : Time} {m : Message sp.n} {o}
    (ho : o ∈ (receive sp A t m).observations) :
    o ∈ A.observations ∨ o.2 = t ∧ m = .observation o.1 := by
  obtain ⟨_, _, _, _, pl, h, -, -, -, -, hO⟩ := receive_eq sp A t m
  rw [h] at ho
  exact (List.mem_append.mp ho).symm.imp_right (hO o)

/-- A receipt keeps every pooled ballot, envelope and payload stamp. -/
theorem receive_sub (A : State sp.n) (t : Time) (m : Message sp.n) :
    A.heads ⊆ (receive sp A t m).heads ∧ A.ptc ⊆ (receive sp A t m).ptc ∧
      A.envelopes ⊆ (receive sp A t m).envelopes ∧
      A.observations ⊆ (receive sp A t m).observations := by
  obtain ⟨_, _, _, _, _, h, -⟩ := receive_eq sp A t m
  rw [h]
  exact ⟨List.subset_append_right _ _, List.subset_append_right _ _,
    List.subset_append_right _ _, List.subset_append_right _ _⟩

/-- **An optimistic step** changes the locks and the confirmation and adds at most one tally, of its
read. -/
theorem optimistic_eq (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    ∃ lk lc qs, optimistic sp A Φ t =
      {A with locks := lk, latestConfirmed := lc, tallies := qs ++ A.tallies} ∧
      ∀ q ∈ qs,
        q = ⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤, none, none, none⟩ := by
  classical
  obtain ⟨B, hB, hq⟩ : ∃ qs, (if joined sp A t ∧ 0 < sp.slot t ∧
      t < sp.ts (sp.slot t) + 2 * sp.Δ then {A with tallies :=
        ⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤, none, none, none⟩ :: A.tallies}
      else A) = {A with tallies := qs ++ A.tallies} ∧ ∀ q ∈ qs,
        q = ⟨.optimistic, Φ, t, sp.slot t, A.headView Φ (sp.slot t) ⊤, none, none, none⟩ := by
    split
    · exact ⟨[_], rfl, fun _ h => List.mem_singleton.mp h⟩
    · exact ⟨[], rfl, List.forall_mem_nil _⟩
  unfold optimistic record
  dsimp only
  rw [hB]
  split
  · exact ⟨_, _, _, rfl, hq⟩
  · split_ifs <;> exact ⟨_, _, _, rfl, hq⟩

/-- **A regular step** changes the confirmations and the locks and adds one tally. -/
@[elab_as_elim]
theorem regular_ind {Q : State sp.n → Prop} {s : Nat}
    (h : ∀ sv lc lk (q : Tally sp.n), q.kind = .regular → q.emittedHead = none →
      Q { A with saved := sv, latestConfirmed := lc, locks := lk, tallies := q :: A.tallies }) :
    Q (regular sp A Φ t s) := by
  classical
  unfold regular record
  dsimp only
  split
  · exact h _ _ _ _ rfl rfl
  · split_ifs <;> exact h _ _ _ _ rfl rfl

/-- **The three outcomes of a HEAD attempt**: nothing, a walk with no ballot, or an own ballot `b`,
which the node receives before an optimistic step. -/
@[elab_as_elim]
theorem tryHead_ind {Q : State sp.n × List (Em sp) → Prop} {k : Fin sp.n} (same : Q (A, []))
    (walk : ∀ lk q, q.kind = .voter → q.emittedHead = none →
      Q ({ A with locks := lk, voted := sp.slot t, tallies := q :: A.tallies }, []))
    (cast : A.mayHead (sp.slot t) = true → ∀ lk (q : Tally sp.n) (b : HeadVote sp.n) rp dh,
      q.kind = .voter → b.signer = k → b.slot = sp.slot t →
      Q (optimistic sp (receive sp { A with
        locks := lk
        voted := sp.slot t
        tallies := {q with emittedHead := some b} :: A.tallies } t (.head b)) Φ t,
        [⟨.head b, rp, dh⟩])) :
    Q (tryHead sp A Φ t k) := by
  classical
  obtain ⟨lk, q, hW, hk, hn⟩ : ∃ lk q, (AC.walk sp A Φ t false).1 =
      {A with locks := lk, tallies := q :: A.tallies} ∧ q.kind = .voter ∧ q.emittedHead = none :=
    ⟨_, _, rfl, rfl, rfl⟩
  unfold tryHead
  generalize AC.walk sp A Φ t false = w at hW
  obtain ⟨U, H, d⟩ := w
  obtain rfl : U = _ := hW
  dsimp only
  split; · exact same
  split; · exact same
  split
  · exact walk lk q hk hn
  · rename_i hm
    exact cast (not_not.mp hm) lk q _ _ _ hk rfl rfl

/-- **The outcomes of a tick**: nothing, a HEAD attempt, or the regular step `U` (none in slot
`0`), alone or with an own PTC ballot, which the node receives. -/
@[elab_as_elim]
theorem tick_ind {Q : State sp.n × List (Em sp) → Prop} {k : Fin sp.n} (same : Q (A, []))
    (head : t = sp.ts (sp.slot t) + sp.Δ → Q (tryHead sp A Φ t k))
    (regular : t = sp.ts (sp.slot t) + 2 * sp.Δ →
      ∀ U, U = A ∨ U = regular sp A Φ t (sp.slot t - 1) → Q (U, []))
    (ptc : t = sp.ts (sp.slot t) + 2 * sp.Δ →
      ∀ U, U = A ∨ U = AC.regular sp A Φ t (sp.slot t - 1) → U.mayPtc (sp.slot t) = true →
      ∀ (q : Tally sp.n) (v : PtcVote sp.n) rp dh, q.kind = .voter → q.emittedHead = none →
      v.signer = k ∧ v.slot = sp.slot t →
      Q ({ receive sp { U with tallies := q :: U.tallies } t (.ptc v) with
        sampledSlot := sp.slot t },
        [⟨.ptc v, rp, dh⟩])) :
    Q (tick sp A Φ t k) := by
  classical
  unfold tick
  dsimp only
  split; · exact same
  split
  · rename_i h
    exact head h
  split
  · rename_i h
    have hU : (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = A ∨
        (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) =
          AC.regular sp A Φ t (sp.slot t - 1) := ite_eq_or_eq ..
    generalize (if sp.slot t = 0 then A else AC.regular sp A Φ t (sp.slot t - 1)) = U at hU ⊢
    split
    · rename_i hm
      exact ptc h U hU hm.1 _ _ _ _ rfl rfl ⟨rfl, rfl⟩
    · exact regular h U hU
  · exact same

/-- **A proposal call** adds at most one tally. -/
theorem proposal_eq : ∃ qs, (proposal sp A Φ t).1 = {A with tallies := qs ++ A.tallies} ∧
    ∀ q ∈ qs, q.kind = .proposer ∧ q.emittedHead = none := by
  classical
  unfold proposal
  dsimp only
  split
  · exact ⟨[], rfl, List.forall_mem_nil _⟩
  · exact ⟨[_], rfl, List.forall_mem_singleton.mpr ⟨rfl, rfl⟩⟩

end Outcomes

/-! ## Fields kept by a call -/

variable (sp : ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time)

theorem receive_voted (m : Message sp.n) : (receive sp A t m).voted = A.voted := by
  cases m <;> dsimp only [receive] <;> (try split_ifs) <;> rfl

theorem receive_restartTime (m : Message sp.n) :
    (receive sp A t m).restartTime = A.restartTime := by
  cases m <;> dsimp only [receive] <;> (try split_ifs) <;> rfl

theorem receive_blocks (m : Message sp.n) : (receive sp A t m).blocks = A.blocks := by
  cases m <;> dsimp only [receive] <;> (try split_ifs) <;> rfl

theorem receive_tallies (m : Message sp.n) : (receive sp A t m).tallies = A.tallies := by
  cases m <;> dsimp only [receive] <;> (try split_ifs) <;> rfl

theorem receive_receipts (m : Message sp.n) :
    (receive sp A t m).proposalReceipts = A.proposalReceipts := by
  cases m <;> dsimp only [receive] <;> (try split_ifs) <;> rfl

theorem receive_voted_restartTime (m : Message sp.n) :
    (receive sp A t m).voted = A.voted ∧ (receive sp A t m).restartTime = A.restartTime :=
  ⟨receive_voted .., receive_restartTime ..⟩

theorem receive_voted_tallies (m : Message sp.n) :
    (receive sp A t m).voted = A.voted ∧ (receive sp A t m).tallies = A.tallies :=
  ⟨receive_voted .., receive_tallies ..⟩

theorem receive_envelope_holds (P : Envelope sp.n) (hg : P.root ≠ sp.genesisRoot) :
    (receive sp A t (.envelope P)).holds P := by
  classical
  simp only [receive]
  split
  · rename_i h; exact h.resolve_right hg
  · exact ⟨t, List.mem_cons_self⟩

theorem optimistic_voted : (optimistic sp A Φ t).voted = A.voted := by
  obtain ⟨_, _, _, h, -⟩ := optimistic_eq sp A Φ t; rw [h]

theorem optimistic_restartTime : (optimistic sp A Φ t).restartTime = A.restartTime := by
  obtain ⟨_, _, _, h, -⟩ := optimistic_eq sp A Φ t; rw [h]

theorem optimistic_blocks : (optimistic sp A Φ t).blocks = A.blocks := by
  obtain ⟨_, _, _, h, -⟩ := optimistic_eq sp A Φ t; rw [h]

theorem optimistic_heads : (optimistic sp A Φ t).heads = A.heads := by
  obtain ⟨_, _, _, h, -⟩ := optimistic_eq sp A Φ t; rw [h]

theorem optimistic_receipts :
    (optimistic sp A Φ t).proposalReceipts = A.proposalReceipts := by
  obtain ⟨_, _, _, h, -⟩ := optimistic_eq sp A Φ t; rw [h]

theorem optimistic_voted_restartTime : (optimistic sp A Φ t).voted = A.voted ∧
    (optimistic sp A Φ t).restartTime = A.restartTime :=
  ⟨optimistic_voted .., optimistic_restartTime ..⟩

theorem optimistic_tallies : ∃ qs, (optimistic sp A Φ t).tallies = qs ++ A.tallies ∧
    ∀ q ∈ qs, q.emittedHead = none := by
  obtain ⟨_, _, qs, h, hq⟩ := optimistic_eq sp A Φ t
  exact ⟨qs, by rw [h], fun q hq' => by rw [hq q hq']⟩

/-- A state field that the calls keep up to a tick. -/
private theorem tryHead_field {α : Type} (f : State sp.n → α)
    (h : ∀ (A : State sp.n) lk v tal, f { A with locks := lk, voted := v, tallies := tal } = f A)
    (o : ∀ A, f (optimistic sp A Φ t) = f A) (r : ∀ A b, f (receive sp A t (.head b)) = f A)
    (k : Fin sp.n) : f (tryHead sp A Φ t k).1 = f A :=
  tryHead_ind sp (Q := fun x => f x.1 = f A) rfl (fun _ _ _ _ => h ..) fun _ _ _ _ _ _ _ _ _ =>
    (o _).trans ((r _ _).trans (h ..))

theorem regular_receipts (s : Nat) :
    (regular sp A Φ t s).proposalReceipts = A.proposalReceipts :=
  regular_ind sp fun _ _ _ _ _ _ => rfl

theorem tryHead_receipts (k : Fin sp.n) :
    (tryHead sp A Φ t k).1.proposalReceipts = A.proposalReceipts :=
  tryHead_field sp A Φ t (·.proposalReceipts) (fun _ _ _ _ => rfl)
    (fun _ => optimistic_receipts ..) (fun _ _ => rfl) k

theorem tryHead_restartTime (k : Fin sp.n) :
    (tryHead sp A Φ t k).1.restartTime = A.restartTime :=
  tryHead_field sp A Φ t (·.restartTime) (fun _ _ _ _ => rfl)
    (fun _ => optimistic_restartTime ..) (fun _ _ => rfl) k

theorem tryHead_blocks (k : Fin sp.n) : (tryHead sp A Φ t k).1.blocks = A.blocks :=
  tryHead_field sp A Φ t (·.blocks) (fun _ _ _ _ => rfl)
    (fun _ => optimistic_blocks ..) (fun _ _ => rfl) k

theorem tick_blocks (k : Fin sp.n) : (tick sp A Φ t k).1.blocks = A.blocks := by
  have hU (U) (h : U = A ∨ U = regular sp A Φ t (sp.slot t - 1)) : U.blocks = A.blocks := by
    rcases h with rfl | rfl
    exacts [rfl, regular_ind sp fun _ _ _ _ _ _ => rfl]
  exact tick_ind sp (Q := fun x => x.1.blocks = A.blocks) rfl (fun _ => tryHead_blocks ..)
    (fun _ => hU) fun _ U h _ _ _ _ _ _ _ _ => hU U h

/-- An AC call other than a block's keeps the block log, up to the payment evidence. -/
theorem step_blocks (k : Fin sp.n) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (c : (epbsAC sp).Call) (hc : ∀ B, c ≠ .block B) :
    ((epbsAC sp).step k A Ψ t c).1.blocks = (eraseState A).blocks := by
  cases c with
  | tick => exact tick_blocks ..
  | proposal =>
    obtain ⟨_, h, -⟩ := proposal_eq sp (A := eraseState A) (Φ := eraseFrame Ψ) (t := t)
    change (proposal sp (eraseState A) (eraseFrame Ψ) t).1.blocks = _
    rw [h]
  | toFG => rfl
  | restart => rfl
  | message m =>
    exact (tryHead_blocks ..).trans ((optimistic_blocks ..).trans (receive_blocks ..))
  | block B => exact absurd rfl (hc B)

/-- A block call logs the block, without payment evidence, when its root is new. -/
theorem step_block_blocks (k : Fin sp.n) (A : State sp.n) (Ψ : Frame sp.n) (t : Time)
    (B : Beacon sp.n) (h : ¬ ∃ C u, (C, u) ∈ (eraseState A).blocks ∧ C.root = B.root) :
    ((epbsAC sp).step k A Ψ t (.block B)).1.blocks =
      (eraseBlock B, t) :: (eraseState A).blocks := by
  refine (tryHead_blocks ..).trans ((optimistic_blocks ..).trans ?_)
  rw [ite_eq_right (by simpa only [eraseBlock_root] using h)]

/-- The head call emits head votes only. -/
theorem tryHead_emits (i : Fin sp.n) :
    ∀ em ∈ (tryHead sp A Φ t i).2, ∃ v, em.msg = .head v :=
  tryHead_ind sp (Q := fun x => ∀ em ∈ x.2, ∃ v, em.msg = .head v) (List.forall_mem_nil _)
    (fun _ _ _ _ => List.forall_mem_nil _) fun _ _ _ b _ _ _ _ _ =>
      List.forall_mem_singleton.mpr ⟨b, rfl⟩

end AC

namespace Family
open Model
variable {ep : EpbsParams} {p : Public}

/-! ## The node -/

theorem lookup_mem {α β : Type} [BEq α] :
    ∀ (l : List (α × β)) (a : α) (b : β), l.lookup a = some b → ∃ k, (k, b) ∈ l
  | [], _, _, h => by cases h
  | (k, v) :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨k, List.mem_cons_self⟩
    · obtain ⟨k', hk⟩ := lookup_mem l a b h
      exact ⟨k', List.mem_cons_of_mem _ hk⟩

theorem committee_pos (L : Local ep p) : 0 < (params L).committeeSize := by
  change 0 < min p.n ep.headSeats
  exact lt_min (Nat.zero_lt_of_lt L.key.isLt) ep.headSeats_pos

theorem params_slot_mono (L : Local ep p) {t u : Time} (h : t ≤ u) :
    (params L).slot t ≤ (params L).slot u := by
  change (params L).toParams.slotOf t ≤ (params L).toParams.slotOf u
  unfold Goldilocks.Params.slotOf
  exact Nat.findGreatest_mono (fun _ hs => hs.trans h) (Int.toNat_le_toNat h)

/-- The slot at the start of slot `s` is `s`. -/
theorem clock_slot_start (ep : EpbsParams) (p : Public) (hn : 0 < p.n) (s : Nat) :
    (clock ep p hn).slot (4 * p.ΔAC * s) = s := by
  change Nat.findGreatest (fun j => 4 * p.ΔAC * j ≤ 4 * p.ΔAC * s)
    (4 * p.ΔAC * (s : Int)).toNat = s
  have hpos : 0 < 4 * p.ΔAC := Int.mul_pos (by decide) p.ΔAC_pos
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun _ => le_rfl, fun j hj _ h => ?_⟩
  · have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ 4 * p.ΔAC from hpos)
      (Int.natCast_nonneg s)
    exact (Int.le_toNat (Int.mul_nonneg hpos.le (Int.natCast_nonneg s))).2 (by simpa using h)
  · exact (Int.mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr hj) hpos).not_ge h

theorem release_fields (L : Local ep p) :
    (release L).key = L.key ∧ (release L).node = L.node ∧
      (release L).time = L.time ∧ (release L).atTick = L.atTick := by
  unfold release
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem release_node (L : Local ep p) : (release L).node = L.node := (release_fields L).2.1

theorem release_pending (L : Local ep p) : (release L).pending = L.pending := by
  unfold release
  dsimp only
  split <;> rfl

/-- **A property that every step of recording an own object keeps.** To prove `Q` of `recordOwn`,
prove it after the object is ingested and show that a release check and the retries keep it. A proof
that uses this lemma instead of unfolding `recordOwn` does not depend on how many retries it
makes. -/
theorem recordOwn_ind {Q : Local ep p → Prop} {L : Local ep p} {o : Wire.Object p.n}
    {ds : List (Wire.Item p.n × Nat)} (ingest : Q (ingest (noteProposals L [o] ds) o ds))
    (release : ∀ U, Q U → Q (release U)) (retry : ∀ k U, Q U → Q (retry k U))
    (sample : ∀ U e, o.msg = .data (.ac (.envelope e)) → e.signer = L.key →
      (∃ B u, (B, u) ∈ U.node.ac.blocks ∧ e.Binds B id) → Q U →
      Q (publish U none (Goldilocks.Node.onMessage U.key U.node U.time
        (.observation ⟨e.slot, e.root, e.payload⟩)))) :
    Q (recordOwn L o ds) := by
  classical
  have h := retry (if L.atTick then 0 else (Family.release (Family.ingest (noteProposals L [o] ds)
    o ds)).pending.length) _ (release _ ingest)
  unfold recordOwn
  dsimp only
  generalize Family.retry _ _ = U at h ⊢
  split
  · rename_i e he
    exact iteInduction (motive := Q) (fun hc => retry _ _ (sample U e he hc.1 hc.2.2 h)) fun _ => h
  · exact h

/-- At a tick, recording an own object retries nothing. -/
theorem recordOwn_of_atTick {L : Local ep p} (h : L.atTick = true) (o : Wire.Object p.n)
    (ds : List (Wire.Item p.n × Nat)) :
    recordOwn L o ds = release (ingest (noteProposals L [o] ds) o ds) := by
  unfold recordOwn
  simp only [h, ↓reduceIte]
  rfl

/-- Released objects are among the candidates. -/
theorem mem_releaseAll {pub : Public} {Out : Type} {P : Protocol pub Out} {hash : P.Item → Nat}
    {k : Key pub} {nd : Model.Node P} {cs : List P.Object} {o : P.Object}
    (ho : o ∈ (releaseAll P hash k nd cs).2) : o ∈ cs := by
  induction cs generalizing nd with
  | nil => cases ho
  | cons c cs ih =>
    simp only [releaseAll] at ho
    split at ho
    · rcases List.mem_cons.mp ho with rfl | ho
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih ho)
    · exact List.mem_cons_of_mem _ (ih ho)

/-! ## Duties and cut times -/

/-- The tick and delivery duties at `t` carry no other time. -/
theorem duty_time {V : Type} [Fintype V] {E : Env V} {t : Time} {d : Duty}
    (hd : d ∈ (protoOf (epbsFamily ep) E).duties t ∨
      d ∈ (protoOf (epbsFamily ep) E).deliverDuties t) {u : Time}
    (hu : d = .receive u ∨ d = .tick u) : u = t := by
  have hd' : d ∈ (List.append ([.tick t] ++
      (if t > 0 ∧ t % (4*E.ΔAC) = 0 then [.propose (t / (4*E.ΔAC)).toNat] else []) ++
      (if t % (4*E.ΔAC) = 2*E.ΔAC then [.offer ((t / (4*E.ΔAC)).toNat+1)] else []))
      [.receive t, .release, .attest, .retry] : List Duty) ∨
      d ∈ ([.receive t, .release] : List Duty) := hd
  rcases hu with rfl | rfl <;> rcases hd' with hd | hd <;> (try split_ifs at hd) <;>
    simp only [List.append_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Duty.receive.injEq, Duty.tick.injEq, reduceCtorEq, false_or] at hd <;> exact hd

theorem tick_duty_time {V : Type} [Fintype V] {E : Env V} {t u : Time}
    (hd : Duty.tick u ∈ (protoOf (epbsFamily ep) E).duties t) : u = t :=
  duty_time (.inl hd) (.inr rfl)

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

theorem cutTime_succ_mem (hv : (epbsSystem ep V).Valid r) {j : Nat}
    (hj : j < r.2.events.length) :
    0 ≤ r.2.cutTime (j + 1) ∧ r.2.cutTime (j + 1) ≤ r.2.horizon := by
  have hv' : r.2.ExecutionValid := hv
  simp only [Run.cutTime, List.getElem?_eq_getElem hj]
  exact hv'.in_horizon _ (List.getElem_mem hj)

theorem cutTime_nonneg (hv : (epbsSystem ep V).Valid r) {i : Nat}
    (hi : i ≤ r.2.events.length) : 0 ≤ r.2.cutTime i := by
  cases i with
  | zero => exact le_rfl
  | succ j => exact (cutTime_succ_mem hv hi).1

end Family

section Time
open Family Wire
variable {ep : EpbsParams} {p : Model.Public}

theorem release_time (L : Local ep p) : (release L).time = L.time := (release_fields L).2.2.1

end Time
end Consensus.EpbsGoldilocks
