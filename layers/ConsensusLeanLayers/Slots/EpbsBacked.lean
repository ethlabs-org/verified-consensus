module
public import ConsensusLeanLayers.Slots.EpbsQuorum
public import ConsensusLeanLayers.Slots.EpbsSigns
import ConsensusLeanLayers.Check.EpbsWalk
import ConsensusLeanLayers.Slots.EpbsReady
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLeanLayers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SignedRows
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates

public section

/-! # What enough votes decided in today's ePBS, somebody honest signed

As `Slots/TodayRunBacked` for Goldilocks, from one fact about the run (`NoneAlone`): when an honest
node first accepts a block, those faulty by then are no quorum for it. **Who signed may turn faulty
afterwards**, so nobody who signed has to be honest to the end, and the validator set may change.

* Every quorum that a node counted has a signer who was honest when he signed, before the node had
  his vote (`rows_at`, from the library's `certRows_atCut`).
* So `backed`, `voted` and `finalized` follow from the locks with which nodes sign, as in
  `EpbsSigns`. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs Finality

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-! ## From places to blocks -/

section Places
variable [Ordered r]

omit [Ordered r] in
private theorem onSpot_votes {votes : Set (V × Nat × Name r)} {p : Nat × Name r} : {v | (v, onSpot p) ∈ Prod.map id onSpot '' votes} = {v | (v, p) ∈ votes} := by
  ext v
  constructor
  · rintro ⟨⟨u, j, T⟩, h, e⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain rfl : u = v := e1
    obtain rfl : (j, T) = p := Prod.ext (Prod.mk.inj e2).1 (congrArg Place.block (Prod.mk.inj e2).2)
    exact h
  · exact fun h => ⟨_, h, rfl⟩

/-- Enough votes for a block are enough for its place, and the other way round. -/
private theorem counts_open {T : Name r} {S : Set V} : counts r ⟨T, .open⟩ S ↔ (reading r).record.byChain Reading.tested T S := by
  constructor
  · rintro ⟨h1, a, h2, h3⟩
    exact ⟨fun c hc => h1 ⟨c, .open⟩ (lt_of_le_of_ne (open_le.2 hc.le) fun e => hc.ne (congrArg Place.block e)), a.block, block_le h2, h3⟩
  · rintro ⟨h1, a, h2, h3⟩
    refine ⟨fun c hc => h1 c.block (lt_of_le_of_ne (block_le hc.le) fun e => ?_), ⟨a, .open⟩, open_le.2 h2, h3⟩
    exact absurd (lt_of_lt_of_le hc (open_le.2 e.ge)) (lt_irrefl _)

private theorem passed_open {votes : Set (V × Nat × Name r)} {p : Nat × Name r} : Record.Passed (counts r) (Prod.map id onSpot '' votes) (onSpot p) ↔ Record.Passed ((reading r).record.byChain Reading.tested) votes p := by
  unfold Record.Passed
  rw [onSpot_votes]
  exact counts_open

/-- **The chains of the run follow the rules of finality**, by their own quorum rule. -/
theorem rules (hc : Faithful r) : (record r).Rules (counts r) := by
  have h := Reading.rules (sound hc)
  refine ⟨TodayEpbs.tree h.tree, fun b j h1 h2 => ?_, fun b j T e => ?_⟩
  · obtain ⟨T, hT, e, hp⟩ := h.leave b.block j h1 h2
    exact ⟨⟨T, .open⟩, open_le.2 hT, e, passed_open.2 hp⟩
  · obtain ⟨⟨i, T⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.finalize b.block i T e1
    exact ⟨h1, h2, open_le.2 h3, passed_open.2 h4, passed_open.2 h5⟩

/-- Nothing is decided without a vote. -/
theorem counts_empty (T : Spot r) : ¬ counts r T ∅ := fun ⟨_, _, _, h⟩ => by
  have := quorumOn.meet h h
  rw [Set.empty_inter] at this
  exact this.ne_empty rfl

/-- A chain justifies one of its blocks, with enough votes. -/
theorem justifies (hc : Faithful r) {b J : Spot r} {h : Nat} (e : justified b = some (h, J)) : J ≤ b ∧ (record r).height J = h ∧ Record.Passed (counts r) ((record r).leaving b) (h, J) := by
  obtain ⟨⟨i, T⟩, e1, e2⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  obtain ⟨h1, h2, h3⟩ := Reading.justifies (sound hc) e1
  exact ⟨open_le.2 h1, h2, passed_open.2 h3⟩

/-- **What was decided, was decided on a block**: its payload is open. -/
theorem decided_block {b : Spot r} {p : Nat × Spot r} (h : (record r).Decided justified (counts r) b p) :
    ∃ q : Nat × Name r, p = onSpot q ∧ (reading r).record.Decided Reading.justified ((reading r).record.byChain Reading.tested) b.block q := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨v, ⟨x, -, e⟩⟩ : {v | (v, p) ∈ (record r).leaving b}.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => counts_empty p.2 (by unfold Record.Passed at h2; rwa [e] at h2)
  obtain rfl : onSpot x.2 = p := (Prod.mk.inj e).2
  refine ⟨x.2, rfl, block_le h1, passed_open.1 h2, h3.imp id (Or.imp (fun h => ?_) fun h => ?_)⟩
  all_goals
    obtain ⟨q, e1, e2⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨e3, e4⟩ := Prod.mk.inj e2
    exact e1.trans (congrArg some (Prod.ext e3 (congrArg Place.block e4)))
end Places

/-! ## Who signed was honest -/

variable (r) in
/-- **`a` was signed before time `T`**, by somebody honest then. -/
@[expose] def Signed (T : Nat) (a : Goldilocks.FG.Att (Fintype.card V)) : Prop :=
  ∃ n < T, r.2.key a.val ∈ honestBy r n ∧ ∃ l, r.2.events[l]? = some (.tick (r.2.key a.val) (time r n)) ∧ SignAt r (r.2.key a.val) l a

omit [Nonempty V] in
/-- **A vote with an honest signer was signed before**, also if he is faulty by the time when a node has it. -/
private theorem signed_row (hc : Faithful r) {v : V} {i T m : Nat} (hi : i ≤ r.2.events.length) (hcut : Before (r := r) v i T) {B : Beacon (Fintype.card V)}
    (hB : B ∈ (Reads.atCut r v i).node.fg.tree) {a : Goldilocks.FG.Att (Fintype.card V)} (ha : a ∈ B.fgPayload) (h : HonestRow r m a) : Signed r T a := by
  by_cases hu : ∀ τ ≤ r.2.horizon, τ ≤ time r T → r.2.point.HonestAt (r.2.key a.val) τ
  · obtain ⟨n, hn, l, hev, hs⟩ := signed_before hc hi hcut hB ha hu
    have hz := ((show r.2.ExecutionValid from hc.exec).in_horizon _ (List.mem_of_getElem? hev)).2
    exact ⟨n, hn, hu _ hz (time_mono hn.le), l, hev, hs⟩
  · push Not at hu
    obtain ⟨τ, -, hτ, hf⟩ := hu
    obtain ⟨k, -, hs, hh⟩ := honestRow_iff.1 h
    obtain ⟨t, x, hsend, hx, hm⟩ := signAt_released hs
    obtain ⟨n, hev, hs⟩ := sign_tick hc.exec hsend hx hm
    rw [evtTime_of_getElem hev] at hh
    refine ⟨n, ?_, hh, k, hev, hs⟩
    by_contra hn
    exact hf fun hf' => hh (r.2.point.faultyAt_mono (hτ.trans (time_mono (not_lt.1 hn))) hf')

omit [Nonempty V] in
private theorem clean_run (hc : Faithful r) : CleanRun r := ⟨hc.exec, hc.digests⟩

private theorem short (hF : NoneAlone r) : FaultyShort r := faultyShort_iff.2 fun _ => hF

/-- **Every quorum that a node has counted has an honest signer**, also at a node that has turned faulty. -/
private theorem rows_cut (hc : Faithful r) (hF : NoneAlone r) (ho : (honest r).Nonempty) (v : V) (i : Nat) : (Reads.atCut r v i).node.fg.CertRows (HonestRow r i) := by
  have hv := hc.exec
  induction i with
  | zero =>
    obtain ⟨z, hz⟩ := ho
    exact certRows_atCut (clean_run hc) (short hF) (y := z) (n := 0) ⟨Nat.zero_le _, honest_until hz _ _ hc.valid.horizon_nonneg le_rfl⟩
  | succ i ih =>
    by_cases hy : ∃ ev, r.2.events[i]? = some ev ∧ ev.node = v
    · obtain ⟨ev, he, rfl⟩ := hy
      refine certRows_atCut (clean_run hc) (short hF) ⟨(List.getElem?_eq_some_iff.1 he).1, ?_⟩
      have := hv.honest_only ev (List.mem_of_getElem? he)
      rwa [← evtTime_of_getElem he] at this
    · rw [(event_other (r := r) (y := v) (i := i) fun ev he h => hy ⟨ev, he, h⟩).2]
      exact ih.mono fun _ _ _ _ h => h.mono i.le_succ

section Ordered
variable [Ordered r]

/-- The same at each time, and the signature is older. -/
private theorem rows_at (hc : Faithful r) (hF : NoneAlone r) (ho : (honest r).Nonempty) (v : V) (t : Nat) : (EpbsRun.at r v t).fg.CertRows (Signed r t) := by
  rcases at_before hc v t with e | ⟨k, j, _, _, E, hk, hcut, e, hsub⟩ <;> rw [e]
  · exact (rows_cut hc hF ho v _).mono fun _ hB _ ha h => signed_row hc List.countP_le_length (before_cut_tick v t) hB ha h
  · have := certRows_beforeCall (clean_run hc) (short hF) (y := v) (j := k) ⟨hk, E.honest⟩ j
    rw [← before_fg] at this
    exact this.mono fun _ hB _ ha h => signed_row hc hk hcut (hsub hB) ha h

/-- And in a tick. -/
private theorem rows_tick (hc : Faithful r) (hF : NoneAlone r) {v : V} {k n : Nat} (hev : r.2.events[k]? = some (.tick v (time r n))) (j : Nat) : (before r v k j).fg.CertRows (Signed r n) := by
  have hk := (List.getElem?_eq_some_iff.1 hev).1
  have hh : r.2.point.HonestAt v (evtTime r k) := evtTime_of_getElem hev ▸ (show r.2.ExecutionValid from hc.exec).honest_only _ (List.mem_of_getElem? hev)
  have := certRows_beforeCall (clean_run hc) (short hF) (y := v) (j := k) ⟨hk, hh⟩ j
  rw [← before_fg] at this
  exact this.mono fun _ hB _ ha h => signed_row hc hk (before_tick hc hev) ((before_end hc hk hh j).1 hB) ha h

/-- What was decided on a chain that a node had before time `T`, somebody signed for before. -/
private theorem HadBefore.signed (hc : Faithful r) (hF : NoneAlone r) (ho : (honest r).Nonempty) {T : Nat} {b : Name r} (h : HadBefore r T b) {j : Nat} {X : Name r}
    (hd : (reading r).record.Decided Reading.justified ((reading r).record.byChain Reading.tested) b (j, X)) : ∃ a, (a.h = j ∧ a.T = X.root) ∧ Signed r T a := by
  obtain ⟨w, i, hi, hcut, A, hA, hb⟩ := h
  obtain ⟨_, g, -⟩ := good_cut hc ho w i
  obtain ⟨B, hB, e, -⟩ := (g.isStore.below_iff (sound hc) hA).1 hb
  obtain rfl : (⟨B.root⟩ : Name r) = b := Slots.Name.ext e
  obtain ⟨a, -, h1, h2⟩ := g.isStore.decided_row (sound hc) ((rows_cut hc hF ho w i).mono fun _ hB _ ha h => signed_row hc hi hcut hB ha h) hB hd
  exact ⟨a, h1, h2⟩

variable {c W η : Time}

/-- **What enough votes decided, somebody signed for before**, while he was honest. -/
theorem decided_signed (hc : Faithful r) (hF : NoneAlone r) (ho : (honest r).Nonempty) {v : V} {t : Nat} {b : Spot r} (hb : b ∈ (EpbsRun.at r v t).has) {p : Nat × Spot r}
    (hd : (record r).Decided justified (counts r) b p) : ∃ a, p = (a.h, ⟨⟨a.T⟩, .open⟩) ∧ Signed r t a := by
  obtain ⟨⟨j, T⟩, rfl, hq⟩ := decided_block hd
  clear hd
  obtain ⟨A, hA, eA, -⟩ := hb
  obtain ⟨_, g⟩ := good_any hc ho v t
  rw [← show (⟨A.root⟩ : Name r) = b.block from Slots.Name.ext eA] at hq
  obtain ⟨a, -, ⟨rfl, h2⟩, h⟩ := g.isStore.decided_row (sound hc) (rows_at hc hF ho v t) hA hq
  exact ⟨a, Prod.ext rfl (Place.ext (Slots.Name.ext h2.symm) rfl), h⟩

/-- **What enough votes decided, somebody could sign for before** (`Framed.Backed.backed`). -/
theorem backed (hc : Faithful r) (hF : NoneAlone r) (ho : (honest r).Nonempty) (v : V) (t : Nat) : ∀ b ∈ (run r c W η).has v t, ∀ p, (record r).Decided justified (counts r) b p →
    ∃ t' < t, ∃ w, (quick r).signs (paper r c W η) (run r c W η) w t' p.2 ∨ p.2 ≤ (knows r w t').root := by
  intro b hb p hp
  obtain ⟨a, rfl, n, hn, -, l, hev, hs⟩ := decided_signed hc hF ho hb hp
  obtain ⟨t', ht', -, h⟩ := signs_of (sign_locked hc hs hev)
  exact ⟨t', ht'.trans_lt hn, _, .inl h⟩

/-- What was decided on a chain from before a slot, was locked by its start. -/
private theorem HadBefore.locked (hc : Faithful r) (hF : NoneAlone r) (ho : (honest r).Nonempty) {s : Nat} {b : Name r} (h : HadBefore r (4 * s) b) {j : Nat} {X : Name r}
    (hd : (reading r).record.Decided Reading.justified ((reading r).record.byChain Reading.tested) b (j, X)) :
    ∃ t' ≤ 4 * s, ∃ w, (quick r).locked (paper r c W η) (run r c W η) w t' ⟨X, .open⟩ := by
  obtain ⟨a, ⟨-, h2⟩, n, hn, -, l, hev, hs⟩ := h.signed hc hF ho hd
  obtain rfl : (⟨a.T⟩ : Name r) = X := Slots.Name.ext h2
  rcases sign_locked hc hs hev with ⟨t', h1, -, h2⟩ | ⟨s', rfl, L⟩
  · exact ⟨t', by omega, _, h2⟩
  · exact ⟨_, by omega, _, L.held⟩

/-- **What a voter knows when it votes rests on no early confirmation of its slot** (`Optimistic.BackedTimed.voted`). -/
theorem voted (hc : Faithful r) (hF : NoneAlone r) (ho : (honest r).Nonempty) : ∀ s, ∀ v ∈ (run r c W η).voters s, ∀ b ∈ (run r c W η).has v (4 * s + 1), ∀ p, (record r).Decided justified (counts r) b p →
    ∃ t' ≤ 4 * s, ∃ w, (quick r).locked (paper r c W η) (run r c W η) w t' p.2 ∨ p.2 ≤ (knows r w t').root := by
  intro s v hv b hb p hp
  obtain ⟨a, rfl, n, hn, -, l, hev, hs⟩ := decided_signed hc hF ho hb hp
  rcases sign_locked hc hs hev with ⟨t', h1, -, h2⟩ | ⟨s', rfl, L⟩
  · exact ⟨t', by omega, _, .inl h2⟩
  rcases Nat.lt_or_ge (s' + 1) s with hlt | hge
  · exact ⟨_, by omega, _, .inl L.held⟩
  -- it is this voter, and it votes first
  obtain rfl : s = s' + 1 := by omega
  obtain rfl : v = r.2.key a.val := by have := in_committee c W η _ (.inl hv); rwa [L.all] at this
  obtain ⟨A, hA, eA, -⟩ := hb
  obtain ⟨q, e, hd⟩ := decided_block hp
  have had : HadBefore r (4 * (s' + 1)) b.block := ⟨_, l + 1, (List.getElem?_eq_some_iff.1 hev).1, before_tick hc hev, A, vote_tick hc L hA, le_of_eq (Slots.Name.ext eA.symm)⟩
  obtain ⟨t', h1, w, h2⟩ := had.locked (c := c) (W := W) (η := η) hc hF ho hd
  exact ⟨t', h1, w, .inl (e ▸ h2)⟩

/-- **A finalized block was justified first**, and locked before that (`Optimistic.BackedTimed.finalized`). The lock can be as old as the vote to finalize, if the only member of a committee signed at the start of its slot and is one of the others there. Somebody has its vote, so it is also one of those whose vote counts. -/
theorem finalized_locked (hc : Faithful r) (hF : NoneAlone r) (ho : (honest r).Nonempty) (hW : 4 * r.1.ΔAC ≤ W) (hη : η ≤ 0 ∨ 2 * r.1.ΔAC ≤ η) : ∀ v t, ∀ b ∈ (run r c W η).has v t, ∀ p, (record r).final b = some p →
    ∃ t' < t, ∃ t'', (t'' < t' ∨ t'' = t' ∧ ∃ s, t' = 4 * s + 1 ∧ (committee r c W η s).ncard ≤ 2 * ((heardRun r c W η).others s).ncard) ∧
      ∃ w, (quick r).locked (paper r c W η) (run r c W η) w t'' p.2 ∨ p.2 ≤ (knows r w t'').root := by
  intro v t b hb p hp
  obtain ⟨⟨h, T⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨A, hA, eA, -⟩ := hb
  obtain ⟨_, g⟩ := good_any hc ho v t
  rw [← show (⟨A.root⟩ : Name r) = b.block from Slots.Name.ext eA] at hf
  obtain ⟨y, -, hfin, n, hn, -, l, hev, hs⟩ := g.isStore.final_row (sound hc) (rows_at hc hF ho v t) hA hf
  -- the chain that the signer went by
  obtain ⟨j, e, ℓ, E, he, hl, hcall, hE, ⟨Λ, i, Λ', hat⟩, M, hM, hexp, X, -, eX, hrX, hEX⟩ := sign_reads hc hs
  obtain ⟨-, -, -, -, -, hhon⟩ := call_event hc.exec he
  have hst := isStore_before hc (List.getElem?_eq_some_iff.1 hev).1 hhon j
  obtain ⟨A', hA', hAE, hj⟩ := hst.signs_justified (sound hc) hE hat hfin
  have hd : (reading r).record.Decided Reading.justified ((reading r).record.byChain Reading.tested) ⟨A'.root⟩ (h, T) :=
    let ⟨h1, _, h2⟩ := Reading.justifies (sound hc) hj
    ⟨h1, h2, .inr (.inl hj)⟩
  obtain ⟨y', -, ⟨-, eT⟩, m, hm, hhm, l', hev', hs'⟩ := hst.decided_row (sound hc) (rows_tick hc hF hev j) hA' hd
  obtain rfl : (⟨y'.T⟩ : Name r) = T := Slots.Name.ext eT
  refine ⟨n, hn, ?_⟩
  rcases sign_locked (c := c) (W := W) (η := η) hc hs' hev' with ⟨t', h1, -, h2⟩ | ⟨s, rfl, L⟩
  · exact ⟨t', .inl (h1.trans_lt hm), _, .inl h2⟩
  rcases Nat.lt_or_ge (4 * s + 5) n with hlt | hge
  · exact ⟨_, .inl hlt, _, .inl L.held⟩
  obtain rfl : n = 4 * s + 5 := by omega
  by_cases few : (committee r c W η (s + 1)).ncard ≤ 2 * ((heardRun r c W η).others (s + 1)).ncard
  · exact ⟨_, .inr ⟨rfl, s + 1, rfl, few⟩, _, .inl L.held⟩
  -- it is a voter of its slot, so it stays honest until the slot is counted
  obtain ⟨t', h1, -, h2⟩ := (locks_sign hc c W η he hl hcall (evtTime_of_getElem hev) hM hexp eX hrX).resolve_right fun ⟨_, h, _⟩ => by omega
  have hx : ∀ τ ≤ r.2.horizon, τ ≤ time r (4 * (s + 1) + 2) → r.2.point.HonestAt (r.2.key y'.val) τ := by
    obtain ⟨w, hw, -⟩ := L.wrote
    have h3 : ThreeQuarters (fun _ A => A.ncard) (committee r c W η) (s + 1) w.votes w.block :=
      (List.mem_append.1 hw).elim (allowed_mem _ _ (quick_may hc c W η _ s).1) (allowed_mem _ _ (quick_may hc c W η _ s).2)
    obtain ⟨z, ⟨Y, hY, -⟩, hz⟩ : (backers w.votes w.block ∩ committee r c W η (s + 1)).Nonempty := Set.nonempty_of_ncard_ne_zero (by
      unfold ThreeQuarters at h3
      dsimp only at h3
      rw [L.all, Set.ncard_singleton] at h3
      rw [L.all]
      omega)
    rw [L.all] at hz few
    obtain rfl := Set.mem_singleton_iff.1 hz
    have q := quick_genuine hc c W η hW hη _ (s + 1) w hw
    have hv := ((q.2 _ _ (q.1 hY)).1).resolve_right fun h => by
      have hm : r.2.key y'.val ∈ (heardRun r c W η).others (s + 1) := ⟨h, _, .inr (.inl ⟨_, w, hw, q.1 hY⟩)⟩
      have := (Set.ncard_pos (Set.toFinite _)).2 ⟨_, hm⟩
      rw [Set.ncard_singleton] at few
      omega
    intro τ h1 h2
    refine World.view_honest (World.voter_spec hv).2.1 (h2.trans (?_ : _ ≤ _ + W)) h1
    exact le_add_of_nonneg_right (by linarith [r.1.ΔAC_pos])
  have hAX : (⟨A'.root⟩ : Name r) ≤ X.block := ((hst.le_iff (sound hc) hA' hE).2 hAE).trans (block_le hEX)
  obtain ⟨w, i', h3, h4, D, h5, h6⟩ := locked_old hc hx hev hrX h1 h2 L hev'
  obtain ⟨t'', h7, w', h8⟩ := HadBefore.locked (c := c) (W := W) (η := η) hc hF ho ⟨w, i', h3, h4, D, h5, hAX.trans h6⟩ hd
  exact ⟨t'', .inl (by omega), w', .inl h8⟩

end Ordered

end Consensus.Layers.Slots.EpbsRun
end
