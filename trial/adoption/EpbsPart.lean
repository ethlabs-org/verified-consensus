/-! ## ePBS -/

namespace Consensus.EpbsGoldilocks
open ProtocolBlocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The confirmation of slot `m` by `y` at event `k`, for a reader ready within four delays after. -/
structure ReadyUpdate (r : (epbsSystem ep V).Run) (y : V) (k m : Nat) (u : Time) : Prop where
  run : RunSleepy r
  service : ACServiceBefore r r.2.horizon
  tick : r.2.events[k]? = some (.tick y (updateTime r m))
  ready : ReadyRead ep r y u
  le : updateTime r m ≤ u
  lt : u < updateTime r m + 4 * r.1.ΔAC
  joined : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
    (updateTime r m)

/-- The cutoff `t_m + 2Δ` of a confirmation of slot `m`. -/
abbrev cutoff (r : (epbsSystem ep V).Run) (m : Nat) : Time := 4 * r.1.ΔAC * m + 2 * r.1.ΔAC

open Classical in
/-- Who counts for `x` in a view: `Declaration.score` counts these signers. -/
noncomputable def supporters {n : Nat} (D : Declaration n Node) (P : Node → Prop) : Finset (Fin n) :=
  D.participants.filter fun i => let own := D.held.filter fun v => v.signer = i
    if 1 < own.card then false = true else ∃ v ∈ own, v ∈ D.support ∧ P v.target

theorem card_supporters {n : Nat} {D : Declaration n Node} {P : Node → Prop} :
    (supporters D P).card = D.score P := by
  unfold supporters Declaration.score
  congr!

theorem mem_supporters {n : Nat} {D : Declaration n Node} {P : Node → Prop} {a : HeadVote n}
    (hh : a ∈ D.held) (hs : a ∈ D.support) (hu : ∀ b ∈ D.held, b.signer = a.signer → b = a)
    (hP : P a.target) : a.signer ∈ supporters D P := by
  classical
  have h1 : D.held.filter (fun v => v.signer = a.signer) = {a} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu v h.1 h.2, by rintro rfl; exact ⟨hh, rfl⟩⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, hh, rfl⟩, ?_⟩
  simp only [h1, Finset.card_singleton, lt_irrefl, ite_false, Finset.mem_singleton, exists_eq_left]
  exact ⟨hs, hP⟩

theorem of_mem_supporters {n : Nat} {D : Declaration n Node} {P : Node → Prop} {i : Fin n}
    (hi : i ∈ supporters D P) : ∃ a ∈ D.held, a.signer = i ∧ P a.target := by
  classical
  have h := (Finset.mem_filter.mp hi).2
  dsimp only at h
  split_ifs at h
  obtain ⟨a, ha, -, hP⟩ := h
  exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, hP⟩

/-- The confirmation is a deepest candidate with a strict majority of the participants. -/
theorem regular_deepest {n : Nat} {Φ : Frame n} {s : Nat} {D : Declaration n Node} (hT : Φ.tree.Finite)
    (hR : Set.InjOn (fun B : Beacon n => B.root) Φ.tree) {b : Node}
    (hb : Confirmation.Candidate Φ s b)
    (hmaj : D.participants.card < 2 * (supporters D (Extends Φ b)).card) :
    ∃ c, Confirmation.getConfirmation Φ s D = some c ∧
      D.participants.card < 2 * (supporters D (Extends Φ c)).card ∧
      (Extends Φ b c ∨ Extends Φ c b → Extends Φ b c) := by
  simp only [card_supporters] at hmaj ⊢
  obtain ⟨c, hc⟩ := Confirmation.deepest_exists (p := fun x => Confirmation.Candidate Φ s x ∧
    D.participants.card < 2 * D.score (Extends Φ x)) hT ⟨hb, hmaj⟩
      (by rintro x ⟨⟨B, hB, -, hr, -⟩, -⟩; exact ⟨B, hB, hr⟩)
  exact ⟨c, hc, (Confirmation.deepest_spec hc).1.2,
    Confirmation.extends_deepest hT hR hc ⟨hb, hmaj⟩⟩

theorem AC.pool_of_held {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n} {s : Nat}
    {a : HeadVote sp.n} (ha : a ∈ (AC.regularView A Φ s).held) : a.slot = s ∧ ∃ t, (a, t) ∈ A.heads := by
  classical
  unfold AC.regularView State.headView Pool.read at ha
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
  obtain ⟨⟨_, t⟩, ⟨he, hs, -⟩, rfl⟩ := ha
  exact ⟨hs, t, he⟩

theorem AC.early_sub_held {sp : Goldilocks.AC.ACParams} {A : State sp.n} {Φ : Frame sp.n} {s : Nat} :
    (AC.regularView A Φ s).support ⊆ (AC.regularView A Φ s).held := by
  classical
  intro a ha
  unfold AC.regularView State.headView Pool.read at ha ⊢
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at ha ⊢
  obtain ⟨⟨p, ⟨hp, hs, -⟩, rfl⟩, -⟩ := ha
  exact ⟨p, ⟨hp, hs, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _)⟩, rfl⟩

namespace ReadyUpdate

variable {y : V} {k m : Nat} {u : Time} (U : ReadyUpdate r y k m u)
include U

theorem time_eq : evtTime r k = updateTime r m := by
  simp only [evtTime, Model.Run.cutTime, U.tick]; rfl

theorem cutoff_le : cutoff r m ≤ evtTime r k := by
  rw [U.time_eq]; unfold updateTime; linarith [r.1.ΔAC_pos]

theorem honest : r.2.point.HonestAt y (evtTime r k) := by
  rw [U.time_eq]; exact fun hf => U.ready.2.2.1 (r.2.faultyAt_mono U.le hf)

theorem lt_length : k < r.2.events.length := (List.getElem?_eq_some_iff.mp U.tick).1

theorem cut_le : r.2.cutTime k ≤ updateTime r m := by
  rw [← U.time_eq]
  exact ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r U.run.clean.1).cutTime_mono k (k + 1)
    (Nat.le_succ k) U.lt_length

theorem cut : HonestCut r y k :=
  ⟨U.lt_length.le, fun hf => U.honest (r.2.faultyAt_mono (U.time_eq ▸ U.cut_le) hf)⟩

theorem le_horizon : evtTime r k ≤ r.2.horizon :=
  U.time_eq.le.trans (U.le.trans U.ready.2.1)

/-- The reader's restarts are before its awake window, hence at or before `t_m`: what is sent by
`t_m + Δ` is due by the cutoff. -/
theorem deadline_le {τ : Time} (hτ : τ ≤ 4 * r.1.ΔAC * m + r.1.ΔAC) {i : Nat} (hi : i ≤ k) :
    deadline r y i τ r.1.ΔAC ≤ cutoff r m := by
  have hΔ := r.1.ΔAC_pos
  have h := Family.deadline_le (y := y) (k := i) (S := 4 * r.1.ΔAC * m) (τ := τ) (δ := r.1.ΔAC)
    fun i' hi' hR => (ready_restart_le U.run.clean.1 U.ready hR
      ((evtTime_mono U.run.clean.1 (hi'.trans hi) U.lt_length).trans (U.time_eq.le.trans U.le))).trans
      (max_le (by positivity) (by have := U.lt; unfold updateTime at this; linarith))
  have := max_le hτ (show 4 * r.1.ΔAC * m ≤ 4 * r.1.ΔAC * m + r.1.ΔAC by linarith)
  unfold cutoff; linarith

/-- **A message sent by `t_m + Δ` that the confirmation reads is held with a stamp before the
cutoff**: a ballot of the slot, or an envelope for a block of the frame. -/
theorem message_in_time {x : V} {i : Nat} {M : Message (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i M)
    (hi : evtTime r i ≤ 4 * r.1.ΔAC * m + r.1.ΔAC)
    (hM : (∃ a, M = .head a ∧ a.slot = m) ∨ ∃ P, M = .envelope P ∧
      ∃ B ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree, P.Binds B id) :
    RetainedBefore (Reads.atCut r y k).node.ac M (cutoff r m) := by
  obtain ⟨e, he, h1, h2, h3, h4⟩ := tick_consumes r U.run.clean.1 U.tick U.joined
  have hc : Consumes e (evtTime r k) M := by
    rcases hM with ⟨a, rfl, ha⟩ | ⟨P, rfl, hP⟩
    exacts [h3 a ha, h4 P hP]
  obtain ⟨ℓ, hℓ, -⟩ := id hc
  have hdk := U.deadline_le hi le_rfl
  obtain ⟨_, he', k', p, _, hearl, -, -, -, hKeep⟩ := U.service.message x i M hx hs
    (evtTime_nonneg U.run.clean.1 i) y k 0 e ℓ U.honest he hℓ
    (hdk.trans (U.cutoff_le.trans U.le_horizon)) (hdk.trans U.cutoff_le)
  obtain rfl := Option.some.inj (he.symm.trans he')
  have hd := U.deadline_le hi (show k' ≤ k by rcases hearl with h | ⟨h, -⟩ <;> omega)
  have hg := hKeep hc
  rcases hM with ⟨a, rfl, -⟩ | ⟨P, rfl, -⟩
  · change Pool.counts (e.acPre.heads.filter fun b => decide (b.2 < _)) a at hg
    rw [h1] at hg
    have mono : ∀ b ∈ ((Reads.atCut r y k).node.ac.heads.filter fun b => decide
        (b.2 < deadline r y k' (evtTime r i) r.1.ΔAC)).map Prod.fst,
        b ∈ ((Reads.atCut r y k).node.ac.heads.filter fun b => decide (b.2 < cutoff r m)).map
          Prod.fst := by
      intro b hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
      obtain ⟨hp, hlt⟩ := List.mem_filter.mp hp
      exact List.mem_map_of_mem (List.mem_filter.mpr
        ⟨hp, decide_eq_true ((of_decide_eq_true hlt).trans_le hd)⟩)
    exact hg.imp (mono a) fun ⟨b, hb, c, hc, h⟩ => ⟨b, mono b hb, c, mono c hc, h⟩
  · obtain ⟨t, ht, hP⟩ := hg
    exact ⟨t, ht.trans_le hd, h2 ▸ hP⟩

/-- **The block of a node above the reader's finalized block, held by an honest node by `t_m + Δ`, is
in the reader's frame with a stamp before the cutoff.** -/
theorem block_in_time {x : V} {j : Nat} {T : Beacon (Fintype.card V)} {z : Node}
    (hx : r.2.point.HonestAt x (evtTime r j)) (hj : j < r.2.events.length)
    (ht : evtTime r j ≤ 4 * r.1.ΔAC * m + r.1.ΔAC) (hT : T ∈ (Reads.atCut r x (j + 1)).node.fg.tree)
    (hz : T.root = z.root) (hF : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ z) :
    T ∈ (eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)).tree ∧
      ∃ t < cutoff r m, (T, t) ∈ (eraseState (Reads.atCut r y k).node.ac).blocks := by
  classical
  have hv := U.run.clean.1
  have hΔ := r.1.ΔAC_pos
  have hTH : T ∈ HonestBlocks r := honestBlocks_of_cut hv ⟨hj, hx⟩ hT
  -- it is in the reader's store, with a stamp
  have key : T ∈ (Reads.atCut r y k).node.fg.tree ∧ ∃ t < cutoff r m,
      (eraseBlock T, t) ∈ (Reads.atCut r y k).node.ac.blocks := by
    rcases Family.tree_first x hT with h0 | ⟨i, hi, hn, h1⟩
    · have h0' : T ∈ (Reads.atCut r y 0).node.fg.tree := h0
      obtain ⟨t, ht⟩ := (blockCorrespondence_iff.mp (blockCorrespondence_atCut r y 0)).1 T h0'
      obtain rfl : t = 0 := by
        change (eraseBlock T, t) ∈ [((Family.params (Reads.atCut r y 0)).toParams.genesisBlock
          (epbsAC (Family.params (Reads.atCut r y 0))).genesisPayload, (0 : Time))] at ht
        exact (Prod.mk.inj (List.mem_singleton.mp ht)).2
      exact ⟨store_tree_mono_le (Nat.zero_le k) U.lt_length.le h0', 0, by unfold cutoff; positivity,
        Family.blocks_persist hv y (Nat.zero_le k) ht⟩
    obtain ⟨hacc, -⟩ := Family.new_block hv x hn h1
    have hij : evtTime r i ≤ evtTime r j := evtTime_mono hv (by omega) hj
    have hAnc : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r y k).node.fg.F T := by
      obtain ⟨hr, -⟩ := AC.nodeChain_iff.mp (Family.nodeChain_atCut r y k)
      obtain ⟨C, -, hext⟩ := hF
      obtain ⟨T', hT', hT'r, hanc⟩ := anc_of_extends (Φ := ⟨HonestBlocks r, C, ∅⟩)
        (honestBlocks_root_inj U.run.clean)
        (honestBlocks_of_cut hv U.cut (Goldilocks.Store.cache_invariants _ _ _ _ hr).1) hext
      exact honestBlocks_root_inj U.run.clean hT' hTH (hT'r.trans hz.symm) ▸ hanc
    obtain ⟨e, he, -⟩ := tick_consumes r hv U.tick U.joined
    have hdk := U.deadline_le (hij.trans ht) le_rfl
    obtain ⟨k', p, e', hearl, he', hc', hlt⟩ := U.service.relay x i T
      (fun hf => hx (r.2.faultyAt_mono hij hf)) hacc (evtTime_nonneg hv i) y k 0 U.honest
      (List.getElem?_eq_some_iff.mp he).1 (hdk.trans (U.cutoff_le.trans U.le_horizon))
      (hdk.trans U.cutoff_le) hAnc
    have hk'k : k' < k := by rcases hearl with h | ⟨-, h⟩ <;> omega
    have hA : AcceptAt r y k' T := ⟨by have := U.lt_length; omega, e', List.mem_of_getElem? he', hc'⟩
    obtain ⟨t, ht, htle⟩ := Family.stored_block_entry hv y hA.1 hk'k (Family.accept_tree hv hA)
    exact ⟨store_tree_mono_le hk'k U.lt_length.le (Family.accept_tree hv hA), t,
      htle.trans_lt (hlt.trans_le (U.deadline_le (hij.trans ‹_›) hk'k.le)), ht⟩
  obtain ⟨hTk, t, ht, hb⟩ := key
  have hTe : eraseBlock T = T := (store_honest_erased hv U.cut hTk).2
  refine ⟨hTe ▸ ⟨T, target_frame U.run.clean U.cut hTk hz hF, rfl⟩, t, ht, ?_⟩
  have := List.mem_map_of_mem (f := Prod.map eraseBlock id) hb
  change (eraseBlock (eraseBlock T), t) ∈ _ at this
  rwa [hTe, hTe] at this

/-! ### The reading -/

/-- The frame that the confirmation reads. -/
noncomputable abbrev frame (_ : ReadyUpdate r y k m u) :=
  eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node)

/-- What the confirmation of slot `m` reads. -/
noncomputable def reading : Reading (Fin (Fintype.card V)) (HeadVote (Fintype.card V)) Node :=
  let D : Declaration (Fintype.card V) Node := AC.regularView (eraseState (Reads.atCut r y k).node.ac) U.frame m
  { signer := Ballot.signer
    seats := ↑(r.2.sel (.c1 m))
    honest := {v | r.2.point.HonestAt (r.2.key v) (updateTime r m)}
    Cast := fun a => HonestHead r a ∧ a.slot = m
    held := ↑D.held
    early := ↑D.support
    Below := fun x a => Extends U.frame x a.target
    supp := fun x => ↑(supporters D fun z => Extends U.frame x z)
    Cand := Confirmation.Candidate U.frame m
    result := Confirmation.getConfirmation U.frame m D
    Le := Extends U.frame }

/-- **Every honest vote above the reader's finalized block arrives in time.** The caster held the
target block and, for a FULL target, an envelope that binds it. -/
theorem vote_arrives {a : HeadVote (Fintype.card V)} {j : Nat} (hE : EmittedAt r a j)
    (ham : a.slot = m) (hhd : r.2.point.HonestAt (r.2.key a.signer) (updateTime r m))
    (hF : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ a.target) :
    a ∈ (AC.regularView (eraseState (Reads.atCut r y k).node.ac) U.frame m).support := by
  classical
  have hv := U.run.clean.1
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp hE
  obtain ⟨hsend, hjt, -, hhi⟩ := head_cast_sends hv hq hqa
  rw [ham] at hhi
  obtain ⟨e0, he0, -⟩ := cast_event r hv hq hqa
  have hjl : j < r.2.events.length := (List.getElem?_eq_some_iff.mp he0).1
  have hx : r.2.point.HonestAt (r.2.key a.signer) (evtTime r j) := hjt ▸ hhon
  obtain ⟨T, hT, hTr⟩ := emitted_target_held hv hq hqa
  have hTH := honestBlocks_of_cut hv ⟨hjl, hx⟩ hT
  obtain ⟨hTΦ, t, ht, hTb⟩ := U.block_in_time hx hjl hhi hT hTr hF
  obtain ⟨hsl, hpend⟩ := emitted_target_slot r U.run.clean hE hTH hTr
  -- the ballot: a second ballot of the same honest signer and slot would be the same emission
  have own : ∀ b ∈ ((Reads.atCut r y k).node.ac.heads.filter fun b => decide
      (b.2 < cutoff r m)).map Prod.fst, b.signer = a.signer → b.slot = a.slot → b = a := by
    intro b hb hs hsl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    obtain ⟨j', -, hj'⟩ := pool_ballot_emitted hv U.lt_length.le (List.mem_filter.mp hp).1
      fun hf => hhd (hs ▸ r.2.faultyAt_mono U.cut_le hf)
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) _ _ j' j hj' hE hs hsl
  have hballot : ∃ t < cutoff r m, (a, t) ∈ (Reads.atCut r y k).node.ac.heads := by
    have hheld : a ∈ ((Reads.atCut r y k).node.ac.heads.filter fun b => decide
        (b.2 < cutoff r m)).map Prod.fst := by
      rcases U.message_in_time hx hsend hhi (Or.inl ⟨a, rfl, ham⟩) with h | ⟨b, hb, -, -, -, h, -, h', -⟩
      · exact h
      · exact own b hb h' h ▸ hb
    obtain ⟨⟨_, t⟩, hp, rfl⟩ := List.mem_map.mp hheld
    exact ⟨t, of_decide_eq_true (List.mem_filter.mp hp).2, (List.mem_filter.mp hp).1⟩
  refine honest_votes_in_early_view ham hballot ⟨T, hTΦ, hTr, hsl, hpend⟩ ⟨T, t, hTb, hTr, ht⟩
    fun hfull => ?_
  -- the envelope that the caster held
  obtain ⟨-, -, hfr, -⟩ := Family.mem_talliesAt hv hq hqa
  obtain ⟨B', hB', hB'r, P, hP, hPb⟩ :=
    AC.fullReady_iff.mp hfr (cast_frame_F_mem r hv hq hqa) hfull
  obtain ⟨D, hD, rfl⟩ := (tally_frame_retained r.2 hv _ j hjl q hq).2 hB'
  have hDT : eraseBlock D = T := honestBlocks_root_inj U.run.clean
    (store_honest_erased hv ⟨hjl, hx⟩ hD).1 hTH (hB'r.trans hTr.symm)
  obtain ⟨i, hi, hs⟩ := Family.envelope_admitted hv _ hP
  have hij : evtTime r i ≤ evtTime r j := evtTime_mono hv (by omega) hjl
  obtain ⟨X, hX, hXT⟩ := hTΦ
  obtain ⟨p, hp, hPt⟩ := U.message_in_time (fun hf => hx (r.2.faultyAt_mono hij hf)) hs (hij.trans hhi)
    (Or.inr ⟨P, rfl, X, hX, by
      change P.Binds (eraseBlock X) id; exact hXT.trans hDT.symm ▸ hPb⟩)
  exact ⟨P, p, T, t, hPt, hp, hTb, hTr, hDT ▸ hPb⟩

/-- **The confirmation of slot `m` meets the shared laws**, when every honest vote of the slot is above
the reader's finalized block. -/
theorem lawful (hF : ∀ a j, EmittedAt r a j → a.slot = m →
      RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ a.target) : U.reading.Lawful := by
  classical
  have hv := U.run.clean.1
  obtain ⟨hT, hR, -, -, -⟩ := Family.frame_wellFormed_atCut r y k
  have pool : ∀ a ∈ U.reading.held, a.slot = m ∧ ∃ t, (a, t) ∈ (Reads.atCut r y k).node.ac.heads :=
    fun a ha => AC.pool_of_held (A := eraseState (Reads.atCut r y k).node.ac) (Φ := U.frame) ha
  have score : ∀ x, (U.reading.supp x).ncard = _ := fun x => Set.ncard_coe_finset _
  have hvoters : U.reading.voters.ncard =
      (AC.regularView (eraseState (Reads.atCut r y k).node.ac) U.frame m).participants.card := by
    refine Eq.trans (congrArg Set.ncard (Set.ext fun v => ?_)) (Set.ncard_coe_finset _)
    exact ⟨fun ⟨a, ha, h⟩ => Finset.mem_coe.2 (Finset.mem_image.mpr ⟨a, ha, h⟩),
      fun h => (Finset.mem_image.mp (Finset.mem_coe.1 h)).imp fun _ h => h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ready committee members that stay honest vote, and they outnumber the faulty ones
    have hbound := committee_bound U.run y m (U.le.trans U.ready.2.1)
    dsimp only at hbound
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset] at hbound
    refine lt_of_le_of_lt (Set.ncard_le_ncard_of_injOn r.2.key ?_ r.2.key.injective.injOn)
      (hbound.trans_le (Set.ncard_le_ncard_of_injOn r.2.key.symm ?_ r.2.key.symm.injective.injOn))
    · rintro v ⟨hs, hh⟩
      exact Finset.mem_coe.2 (Finset.mem_filter.mpr
        ⟨Finset.mem_map_of_mem _ (Finset.mem_coe.1 hs), not_not.1 hh⟩)
    · intro v hv'
      obtain ⟨hK, hrd, hhd⟩ := Finset.mem_filter.mp (Finset.mem_coe.1 hv')
      obtain ⟨v, hs, rfl⟩ := Finset.mem_map.mp hK
      obtain ⟨a, j, hE, hsg, ham⟩ := ready_seat_casts r hv hs hrd
        (le_trans (by unfold updateTime; linarith [r.1.ΔAC_pos]) (U.le.trans U.ready.2.1))
      change r.2.key.symm (r.2.key v) ∈ _
      rw [Equiv.symm_apply_apply]
      exact ⟨hhd, a, ⟨⟨j, hE⟩, ham⟩, hsg⟩
  · rintro a ⟨⟨j, hE⟩, ham⟩ hhd
    exact U.vote_arrives hE ham hhd (hF a j hE ham)
  · exact fun a ha => AC.early_sub_held (Finset.mem_coe.1 ha)
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨hs, t, hp⟩ := pool a ha
    have := (Compat.seated_iff.mp (Compat.seated_atCut hv y k)).2 (a, t) hp
    rwa [hs] at this
  · intro a ha hh
    obtain ⟨hs, t, hp⟩ := pool a ha
    obtain ⟨j, -, hE⟩ := pool_ballot_emitted hv U.lt_length.le hp
      fun hf => hh (r.2.faultyAt_mono U.cut_le hf)
    exact ⟨⟨j, hE⟩, hs⟩
  · rintro a b ⟨⟨j, ha⟩, hs⟩ ⟨⟨j', hb⟩, hs'⟩ hab
    exact honestEmitsOnce_iff.mp (honestEmitsOnce_of_run hv) a b j j' ha hb hab (hs.trans hs'.symm)
  · exact fun c a ha hu hc => Finset.mem_coe.2 (mem_supporters (AC.early_sub_held
      (Finset.mem_coe.1 ha)) (Finset.mem_coe.1 ha) (fun b hb => hu b (Finset.mem_coe.2 hb)) hc)
  · intro c v hv'
    obtain ⟨a, ha, h⟩ := of_mem_supporters (Finset.mem_coe.1 hv')
    exact ⟨a, Finset.mem_coe.2 ha, h⟩
  · exact fun c c' a hc hc' => extends_total hR hc hc'
  · intro b hb hmaj
    rw [Reading.Majority, hvoters, score] at hmaj
    obtain ⟨c, hc, hmaj', hle⟩ := regular_deepest hT hR hb hmaj
    exact ⟨c, hc, by rw [Reading.Majority, hvoters, score]; exact hmaj', hle⟩

end ReadyUpdate

/-- **The reader's update adopts every node all of whose slot's honest HEADs extend it.** The statement
of `update_adopts_of_heads`. -/
theorem update_adopts_of_heads'
    (hsafe : ∀ (r : (epbsSystem ep V).Run), RunSleepy r → ACServiceBefore r r.2.horizon →
      AnchoredFrames r → ∀ i x y, i ≤ r.2.events.length →
      EventWithin r i x → EventWithin r i y → CompatibleNodes r x y)
    (hrun : RunSleepy r) (hsvc : ACServiceBefore r r.2.horizon) (hfr : AnchoredFrames r)
    {y : V} {u : Time} {m : Nat} (hy : ReadyRead ep r y u) (hdu : updateTime r m ≤ u)
    (hud : u < updateTime r m + 4 * r.1.ΔAC) {k : Nat}
    (hk : r.2.events[k]? = some (.tick y (updateTime r m)))
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m)) {b : Node} (hb : b.status = .pending)
    (hFb : RunExtends r ⟨(Reads.atCut r y k).node.fg.F.root, .pending⟩ b)
    (hheads : HeadsAbove r m b) :
    (∃ p c, SlottedConfirmation r y k p m c ∧ RunExtends r b c) ∧
      RunExtends r b (Reads.atCut r y (k + 1)).node.ac.latestConfirmed := by
  have U : ReadyUpdate r y k m u := ⟨hrun, hsvc, hk, hy, hdu, hud, hjoin⟩
  have law := U.lawful fun a j hE ham => hFb.trans (hheads a j hE ham)
  have hhon := frame_honest hrun.clean.1 U.cut
  obtain ⟨-, -, hFm, -, -⟩ := Family.frame_wellFormed_atCut r y k
  -- the frame holds `b`'s block, since it holds an honest target above it
  obtain ⟨B, hB, hBr⟩ : ∃ B ∈ U.frame.tree, B.root = b.root := by
    obtain ⟨v, hv, a, ⟨⟨j, hE⟩, ham⟩, rfl⟩ :=
      Set.nonempty_of_ncard_ne_zero (Nat.zero_lt_of_lt law.margin).ne'
    obtain ⟨_, ⟨Z, hZ, rfl⟩, hZr⟩ := rooted_of_support (U.vote_arrives hE ham hv (hFb.trans
      (hheads a j hE ham)))
    obtain ⟨-, X⟩ := extends_store_of_run hrun.clean U.cut ⟨eraseBlock Z, ⟨Z, hZ.1, rfl⟩, hZr⟩
      (hheads a j hE ham)
    exact (extends_frame_of_store hrun.clean U.cut ⟨_, hFm, rfl⟩
      (extends_store_of_run hrun.clean U.cut X hFb).1).2
  have hBF : U.frame.Anc U.frame.F B := by
    obtain ⟨C, ⟨hC, hFC⟩, rfl⟩ := hB
    exact anc_erase (Φ := (Reads.atCut r y k).node.fg.toFrame) (Goldilocks.Anc.restrict .refl hFC)
  have hext : ∀ a ∈ U.reading.early, U.reading.Cast a → Extends U.frame b a.target := by
    rintro a ha ⟨⟨j, hE⟩, ham⟩
    exact extends_frame_of_run hrun.clean U.cut ⟨B, hB, hBr⟩ (rooted_of_support (Finset.mem_coe.1 ha))
      (hheads a j hE ham)
  obtain ⟨c, hc, hbc⟩ := law.confirms_above ⟨B, hB, hBF, hBr, Or.inl hb⟩ hext
  have hbc' : RunExtends r b c := ⟨B, hhon B hB, extends_mono (Ψ := ⟨HonestBlocks r, B, ∅⟩) hhon hbc⟩
  obtain ⟨⟨p, hp⟩, hrec⟩ := tick_regular r hrun.clean.1 hk hjoin hc
  refine ⟨⟨p, c, hp, hbc'⟩, hbc'.trans (hrec ?_)⟩
  rw [← U.time_eq]
  exact regular_not_vetoed r hsafe hrun hsvc hfr U.honest hp (root_of_extends ⟨B, hB, hBr⟩ hbc)

end Consensus.EpbsGoldilocks

#print axioms Consensus.EpbsGoldilocks.update_adopts_of_heads'
