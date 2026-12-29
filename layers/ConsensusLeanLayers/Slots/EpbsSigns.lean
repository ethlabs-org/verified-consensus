module
public import ConsensusLeanLayers.Slots.EpbsBlocks
public import ConsensusLeanLayers.Slots.EpbsLockSign
import ConsensusLeanLayers.Check.EpbsWalk
import ConsensusLeanLayers.Slots.EpbsLocks
import ConsensusLeanLayers.Slots.EpbsProposals
import ConsensusLeanLayers.Slots.EpbsReady
import ConsensusLeanLayers.Slots.NamesProof
import all ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OnCarrier
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TargetSlot
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # What honest validators sign for finality in today's ePBS

An honest validator signs only for a block below one of its locks (`sign_reads`). It signs in a
tick, at a full delay, and its signature is on a chain only later (`signed_before`): a block that a
node takes in a tick has no signature that the node had not seen before this tick.

`signed`, `voter_first` and `finalizes` are the rules of the level that follow, with `locks_sign`. A
validator that is its whole committee can sign with a block that it has just confirmed (`Lone`). The
last two rules hold there too, since it votes before it signs: what it knew at its vote was signed
before the slot (`Old`). -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-! ## When a signature was made -/

open Model Family FGProjection FGProjection.RunCuts FGProjection.Calls in
/-- **Where a signature on a block comes from.** The node got it with an earlier event of its own, and before this the validator had released it, if it was honest at this event. If this is the last event so far, something was delivered in it: in a tick a node takes no signature that it had not seen. -/
theorem att_from (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat} (_ : i ≤ r.2.events.length) {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v i).node.fg.tree) {a : Goldilocks.FG.Att (Fintype.card V)}
    (ha : a ∈ B.fgPayload) (hu : ∀ l < i, ∀ ev, r.2.events[l]? = some ev → ev.node = v → (l + 1 = i → ∃ O τ, ev = .deliver v O τ) → r.2.point.HonestAt (r.2.key a.val) ev.time) :
    ∃ l < i, ∃ ev, r.2.events[l]? = some ev ∧ ev.node = v ∧ (l + 1 = i → ∃ O τ, ev = .deliver v O τ) ∧
      ∃ l' ≤ l, ∃ t x, r.2.SendsAt (r.2.key a.val) l' t ∧ x ∈ r.2.releasesAt l' ∧ x.msg = .data (.fg a) := by
  have hv' : r.2.ExecutionValid := hv
  have hn : 0 < (pubOf r.1).n := card_pos v
  have fin : ∀ {l : Nat} {O : Wire.Object (pubOf r.1).n} {τ : Time}, l < i → ((r.2.SendsAt v l τ ∧ O ∈ r.2.releasesAt l) ∨ r.2.events[l]? = some (.deliver v O τ)) →
      (l + 1 = i → r.2.events[l]? = some (.deliver v O τ)) → ∀ {x : Wire.Object (pubOf r.1).n}, x ∈ O.parts → x.auth = .signed a.val .fg → x.msg = .data (.fg a) →
      ∃ l < i, ∃ ev, r.2.events[l]? = some ev ∧ ev.node = v ∧ (l + 1 = i → ∃ O τ, ev = .deliver v O τ) ∧
        ∃ l' ≤ l, ∃ t x, r.2.SendsAt (r.2.key a.val) l' t ∧ x ∈ r.2.releasesAt l' ∧ x.msg = .data (.fg a) := by
    intro l O τ hl h hlast x hx hxa hxm
    obtain ⟨ev, he, hn, rfl⟩ : ∃ ev, r.2.events[l]? = some ev ∧ ev.node = v ∧ ev.time = τ := by
      rcases h with ⟨h | ⟨o, h⟩, -⟩ | h <;> exact ⟨_, h, rfl, rfl⟩
    have hd : l + 1 = i → ∃ O τ, ev = .deliver v O τ := fun e => ⟨O, _, Option.some.inj (he.symm.trans (hlast e))⟩
    obtain ⟨l', hl', τ', h1, h2⟩ := signed_part_released r.2 hv' h hx hxa (hu l hl ev he hn hd)
    exact ⟨l, hl, ev, he, hn, hd, l', hl', τ', x, h1, h2, hxm⟩
  obtain rfl | ⟨o, ho, j, hm, -, -, hatt, -⟩ := prov_iff.mp ((treeFrom_stateBefore r.2 (hn' := hn) i v).prov hB)
  · cases ha
  obtain ⟨x, hx, hxa, hxm⟩ := hatt a ha
  have hsrc : Src r.2 v i o := ((held_iff.mp (held_stateBefore r.2 i v)).1 o ho).self
  rcases (src_iff r.2).mp hsrc with ⟨l, hl, O, τ, he, hoO⟩ | ⟨l, hl, τ, hs, hor⟩
  · exact fin hl (.inr he) (fun _ => he) (Model.Obj.Contains.trans hoO hx) hxa hxm
  by_cases hlast : l + 1 = i
  swap
  · exact fin hl (.inl ⟨hs, hor⟩) (fun e => absurd e hlast) hx hxa hxm
  rcases hs with he | ⟨O, he⟩
  · -- the node's own new block
    have hxc := allParts_iff.mp (tick_item_fgIn r.2 he hor hm) x hx a hxm
    obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hxc
    rcases (src_iff r.2).mp (allParts_iff.mp ((held_seen_stateBefore r.2 l v).2 y hy) x hxy) with ⟨l1, hl1, O, τ, he, hxO⟩ | ⟨l1, hl1, τ, hs, hxr⟩
    · exact fin (by omega) (.inr he) (fun e => by omega) hxO hxa hxm
    · exact fin (by omega) (.inl ⟨hs, hxr⟩) (fun e => by omega) (Model.Obj.Contains.refl x) hxa hxm
  · exact absurd hm (deliver_no_item r.2 he hor j)

variable [Nonempty V]

omit [Nonempty V] in
open Model Family FGProjection in
/-- **A node signs in a tick**, at a full delay. -/
theorem sign_tick (hv : (epbsSystem ep V).Valid r) {w : V} {l : Nat} {t : Time} {x} {a : Goldilocks.FG.Att (Fintype.card V)} (hs : r.2.SendsAt w l t) (hx : x ∈ r.2.releasesAt l) (hm : x.msg = .data (.fg a)) :
    ∃ n, r.2.events[l]? = some (.tick w (time r n)) ∧ SignAt r w l a := by
  obtain ⟨he, _, hawake, hsel, pre, post, hsplit, hatt⟩ := RunCuts.released_fg_attest r.2 hs hx hm
  obtain ⟨-, -, htime⟩ := nodeStepOn_tickPre r ((nodeLift_true _).on fun _ => True).toStep w he hawake trivial hsplit trivial
  replace htime := (congrArg (fun n => n.1.st.time) (tickPre_eq r w l t pre)).symm.trans htime
  have hp : r.1.ΔAC ∣ t := by
    have h := (Calls.attestsAt_iff.1 hatt).1
    rw [htime] at h
    exact h
  have h0 : 0 ≤ t := ((show r.2.ExecutionValid from hv).in_horizon _ (List.mem_of_getElem? he)).1
  have e : time r (t / r.1.ΔAC).toNat = t := by
    unfold time
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg h0 r.1.ΔAC_pos.le), Int.ediv_mul_cancel hp]
  exact ⟨_, e.symm ▸ he, signAt_of_attestsAt he hawake hsel hsplit hatt⟩

omit [Nonempty V] in
theorem lt_of_time {T T' : Nat} (h : time r T < time r T') : T < T' := by exact_mod_cast lt_of_mul_lt_mul_right h r.1.ΔAC_pos.le

omit [Nonempty V] in
/-- Who is honest to the end is honest at any time before. -/
theorem honest_until {u : V} (hu : u ∈ honest r) (t : Time) : ∀ τ ≤ r.2.horizon, τ ≤ t → r.2.point.HonestAt u τ := fun _ hτ _ hf => hu (r.2.faultyAt_mono hτ hf)

/-- **The first `i` events of node `v` come before the tick of time `T`.** The last of them can also be this tick, since a node takes no signature in a tick. -/
@[expose] def Before (v : V) (i T : Nat) : Prop := ∀ l < i, ∀ ev, r.2.events[l]? = some ev → ev.node = v → (l + 1 = i → ∃ O τ, ev = .deliver v O τ) → l < cut r T ∨ ev.time < time r T

omit [Nonempty V] in
/-- **A signature on a block was made before time `T`**, if the signer is honest until then. -/
theorem signed_before (hc : Faithful r) {v : V} {i T : Nat} (hi : i ≤ r.2.events.length) (hcut : Before (r := r) v i T)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v i).node.fg.tree) {a : Goldilocks.FG.Att (Fintype.card V)} (ha : a ∈ B.fgPayload) (hu : ∀ τ ≤ r.2.horizon, τ ≤ time r T → r.2.point.HonestAt (r.2.key a.val) τ) :
    ∃ n < T, ∃ l, r.2.events[l]? = some (.tick (r.2.key a.val) (time r n)) ∧ SignAt r (r.2.key a.val) l a := by
  obtain ⟨l, hl, ev, he, hn, hd, l', hl', t, x, h1, h2, h3⟩ := att_from hc.exec hi hB ha fun l hl ev he hn hd => by
    refine hu _ ((show r.2.ExecutionValid from hc.exec).in_horizon ev (List.mem_of_getElem? he)).2 ?_
    exact (hcut l hl ev he hn hd).elim (fun h => ((lt_cut hc.exec he).1 h).elim le_of_lt fun h => h.1.le) le_of_lt
  obtain ⟨n, hev, hs⟩ := sign_tick hc.exec h1 h2 h3
  refine ⟨n, lt_of_time (r := r) ?_, l', hev, hs⟩
  rcases hcut l hl ev he hn hd with h | h
  · exact ((lt_cut hc.exec hev).1 (hl'.trans_lt h)).elim id fun h => absurd h.2 one_ne_zero
  · have hle := evtTime_mono hc.exec hl' (List.getElem?_eq_some_iff.1 he).1
    rw [evtTime_of_getElem hev, evtTime_of_getElem he] at hle
    exact lt_of_le_of_lt hle h

omit [Nonempty V] in
/-- So it is right after a tick. -/
theorem before_tick (hc : Faithful r) {v : V} {k n : Nat} (hev : r.2.events[k]? = some (.tick v (time r n))) : Before (r := r) v (k + 1) n := by
  obtain ⟨hk, hek⟩ := List.getElem?_eq_some_iff.1 hev
  intro l hl ev he hn hd
  rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
  swap
  · obtain ⟨O, τ, rfl⟩ := hd rfl
    cases he.symm.trans hev
  obtain ⟨hl', hel⟩ := List.getElem?_eq_some_iff.1 he
  have hs := List.pairwise_iff_getElem.1 hc.valid.sorted l k hl' hk hl
  rw [hel, hek] at hs
  rcases hs with hs | ⟨h1, h2⟩
  · exact .inr hs
  cases ev with
  | restart w t => exact .inl ((lt_cut hc.exec he).2 (.inr ⟨h1, rfl⟩))
  | deliver w O t => exact absurd (show 2 ≤ 1 from h2) (by omega)
  | tick w t =>
    obtain rfl : w = v := hn
    obtain rfl : t = time r n := h1
    have := (hc.valid.nodup.getElem_inj_iff (hi := hl') (hj := hk)).1 (hel.trans hek.symm)
    omega

omit [Nonempty V] in
/-- After a tick a node has no block with a signature from its time. -/
private theorem signed_tick (hc : Faithful r) {v : V} {k n : Nat} (hev : r.2.events[k]? = some (.tick v (time r n))) {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v (k + 1)).node.fg.tree)
    {a : Goldilocks.FG.Att (Fintype.card V)} (ha : a ∈ B.fgPayload) (hu : r.2.key a.val ∈ honest r) :
    ∃ m < n, ∃ l, r.2.events[l]? = some (.tick (r.2.key a.val) (time r m)) ∧ SignAt r (r.2.key a.val) l a :=
  signed_before hc (List.getElem?_eq_some_iff.1 hev).1 (before_tick hc hev) hB ha (honest_until hu _)

section Ordered
variable [Ordered r]

/-- **What a node has at a time, it has after its events before this time.** If it votes early, this is during one of them. -/
theorem at_before (hc : Faithful r) (v : V) (t : Nat) : EpbsRun.at r v t = atTick r v t ∨ ∃ k j e ℓ, Early r v (t / 4) (EpbsRun.at r v t) k j e ℓ ∧ k < r.2.events.length ∧ Before (r := r) v (k + 1) t ∧ (EpbsRun.at r v t).fg = (before r v k j).fg ∧ (before r v k j).fg.tree ⊆ (Reads.atCut r v (k + 1)).node.fg.tree := by
  rcases at_cases (r := r) v t with ⟨h4, h⟩ | ⟨-, e⟩
  · obtain ⟨k, j, e, ℓ, E⟩ := early_of hc.exec h
    obtain ⟨ev, hev, -⟩ := call_event hc.exec E.entry
    have hk := (List.getElem?_eq_some_iff.1 hev).1
    have hlt := E.before
    rw [show 4 * (t / 4) + 1 = t by omega] at hlt
    refine .inr ⟨k, j, e, ℓ, E, hk, fun l hl ev he _ _ => .inr ?_, (congrArg Moment.fg E.is :), (before_end hc hk E.honest j).1⟩
    have hle := evtTime_mono hc.exec (Nat.lt_succ_iff.1 hl) hk
    rw [evtTime_of_getElem he] at hle
    exact lt_of_le_of_lt hle hlt
  · exact .inl e

omit [Ordered r] [Nonempty V] in
theorem before_cut_tick (v : V) (t : Nat) : Before (r := r) v (cut r t) t := fun _ hl _ _ _ _ => .inl hl

/-- A node has no block with a signature from this time or later. -/
private theorem signed_at (hc : Faithful r) {v : V} {t : Nat} {B : Beacon (Fintype.card V)} (hB : B ∈ (EpbsRun.at r v t).fg.tree)
    {a : Goldilocks.FG.Att (Fintype.card V)} (ha : a ∈ B.fgPayload) (hu : ∀ τ ≤ r.2.horizon, τ ≤ time r t → r.2.point.HonestAt (r.2.key a.val) τ) :
    ∃ n < t, ∃ l, r.2.events[l]? = some (.tick (r.2.key a.val) (time r n)) ∧ SignAt r (r.2.key a.val) l a := by
  rcases at_before hc v t with e | ⟨k, j, _, _, -, hk, hcut, e, hsub⟩ <;> rw [e] at hB
  · exact signed_before hc List.countP_le_length (before_cut_tick v t) hB ha hu
  · exact signed_before hc hk hcut (hsub hB) ha hu

omit [Ordered r] in
/-- A vote for finality on a chain is in one of its blocks, which the node has. -/
theorem in_chain (hc : Faithful r) {st} (hs : (reading r).IsStore st) {A : Beacon (Fintype.card V)} (hA : A ∈ st.tree) {y : Goldilocks.FG.Att (Fintype.card V)} (hy : y ∈ Reading.onChain (⟨A.root⟩ : Name r)) :
    ∃ B ∈ st.tree, y ∈ B.fgPayload := by
  obtain ⟨b, B, h1, ⟨h2, h3⟩, h4⟩ := hy
  obtain ⟨B', hB', e, -⟩ := (hs.below_iff (sound hc) hA).1 h1
  obtain rfl : B' = B := (sound hc).coherent.1 (hs.sub hB') h2 (e.trans h3.symm)
  exact ⟨_, hB', h4⟩

/-- **Nobody forges votes for finality**: one on a chain that a node knows was signed at an earlier step, if the signer is honest until then. -/
theorem vote_signed (hc : Faithful r) (ho : (honest r).Nonempty) {v : V} {t : Nat} {b : Spot r} (hb : b ∈ (EpbsRun.at r v t).has) {y : Goldilocks.FG.Att (Fintype.card V)} (hy : y ∈ Reading.onChain b.block) (hu : ∀ τ ≤ r.2.horizon, τ ≤ time r t → r.2.point.HonestAt (r.2.key y.val) τ) :
    ∃ n < t, ∃ l, r.2.events[l]? = some (.tick (r.2.key y.val) (time r n)) ∧ SignAt r (r.2.key y.val) l y := by
  obtain ⟨A, hA, eA, -⟩ := hb
  rw [← show (⟨A.root⟩ : Name r) = b.block from Slots.Name.ext eA] at hy
  obtain ⟨_, g⟩ := good_any hc ho v t
  obtain ⟨B, hB, hyB⟩ := in_chain hc g.isStore hA hy
  exact signed_at hc hB hyB hu

/-! ## What a node signs for -/

/-- **What a node reads when it signs.** Right before, in the same event, it looks for a block to sign for. It finds a block `E` below a lock that has not run out, and its root is below this lock too. What it signs follows from the chain state of `E`. -/
theorem sign_reads (hc : Faithful r) {v : V} {k : Nat} {a : Goldilocks.FG.Att (Fintype.card V)} (hs : SignAt r v k a) :
    ∃ (j : Nat) (e : LogEntry (params r)) (ℓ : _) (E : Beacon (Fintype.card V)), (eventLog r v k)[j]? = some e ∧ e.cut = .ac ℓ ∧ ℓ.call = .toFG ∧ E ∈ (before r v k j).fg.tree ∧
      (∃ Λ i Λ', Goldilocks.FG.Record.createAtt Λ i ((before r v k j).fg.σ ((before r v k j).fg.σ E.root).Th) = some (a, Λ')) ∧
        ∃ L ∈ e.acPre.locks, (params r).slot (evtTime r k) ≤ L.expiry ∧ ∃ X : Spot r, (∃ A ∈ (before r v k j).fg.tree, A.root = X.block.root) ∧
          EpbsRules.node Slots.Name.root X = L.target ∧ (before r v k j).root ≤ X ∧ (⟨⟨E.root⟩, .open⟩ : Spot r) ≤ X := by
  classical
  obtain ⟨j, Φ, E, ⟨e, he, ℓ, hl, hcall, rfl, hE⟩, ⟨e', he', hc'⟩, hfg, -⟩ := signAt_report hs
  obtain ⟨-, -, -, -, -, hy⟩ := call_event hc.exec he
  obtain ⟨g, hf, -, -⟩ := good_call hc he hl hy
  rw [hcall] at g
  have S := g.sees hc
  have hE : ((epbsAC (params r)).toFG e.acPre ℓ.frame (evtTime r k)).2 = some E := hE
  rw [hf] at hE
  have hΦ : eraseFrame (before r v k j).fg.toFrame = (before r v k j).fg.toFrame := g.fine.frame
  unfold epbsAC at hE
  dsimp only at hE
  rw [hΦ] at hE
  split_ifs at hE with hj
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hE
  obtain ⟨⟨⟨B, hB, eB, -⟩, l, hl', -, -, hle⟩, -⟩ := Confirmation.deepest_spec hx
  obtain ⟨hEt, eE⟩ := AC.beacon_spec (params r) (before r v k j).fg.toFrame (x := x) ⟨B, hB.1, eB⟩
  obtain ⟨L, hL, hexp, X, Y, ⟨C, hC, eC⟩, eX, hY, rfl⟩ := (EpbsRules.live_iff S).1 hl'
  have hYin : EpbsRules.In Slots.Name.root (before r v k j).fg.toFrame Y := S.below X.block C hC eC Y.block (block_le hY.1.2) (block_le hY.1.1.1)
  have hxY : spot r x ≤ Y := (S.extends_iff (X := spot r x) ⟨B, hB.1, eB⟩ hYin).1 (by rw [node_spot]; exact hle)
  refine ⟨j, e, ℓ, _, he, hl, hcall, hEt.1, ?_, L, hL, hexp, X, ⟨C, hC.1, eC⟩, eX, hY.1.1.1.trans hY.1.2, open_le.2 ?_⟩
  · have h := attest_entry_answer he' hc'
    rw [hfg, ← before_fg] at h
    obtain ⟨⟨a', Λ'⟩, hat, h⟩ := Option.map_eq_some_iff.1 h.symm
    obtain rfl : a' = a := h
    exact ⟨_, _, Λ', hat⟩
  · rw [eE]
    exact block_le (hxY.trans hY.1.2)

/-! ## The rules of the level -/

variable {c W η : Time}

/-- **An honest validator signs only for a block on which it holds a lock** on paper, or which it has just confirmed alone. -/
theorem sign_locked (hc : Faithful r) {v : V} {k n : Nat} {a : Goldilocks.FG.Att (Fintype.card V)} (hs : SignAt r v k a) (hev : r.2.events[k]? = some (.tick v (time r n))) :
    (∃ t' ≤ n, n ≤ t' + 2 ∧ (quick r).locked (paper r c W η) (run r c W η) v t' ⟨⟨a.T⟩, .open⟩) ∨ ∃ s, n = 4 * (s + 1) ∧ Lone r c W η v s k ⟨⟨a.T⟩, .open⟩ := by
  obtain ⟨j, e, ℓ, E, he, hl, hcall, hE, ⟨Λ, i, Λ', hat⟩, L, hL, hexp, X, -, eX, hrX, hEX⟩ := sign_reads hc hs
  obtain ⟨-, -, -, -, -, hy⟩ := call_event hc.exec he
  have hst := isStore_before hc (List.getElem?_eq_some_iff.1 hev).1 hy j
  have hTX : (⟨⟨a.T⟩, .open⟩ : Spot r) ≤ X := open_le.2 ((hst.signs_lowest (sound hc) hE hat).2.1.trans (block_le hEX))
  exact (locks_sign hc c W η he hl hcall (evtTime_of_getElem hev) hL hexp eX hrX).imp
    (fun ⟨t', h1, h1', h2⟩ => ⟨t', h1, h1', Quick.locked_below h2 hTX⟩) fun ⟨s, h1, h2⟩ => ⟨s, h1, h2.below hTX⟩

/-- **Votes to leave a height come from locks**, and were signed before they are on a chain (`Framed.Tied.signed`). -/
theorem signed (hc : Faithful r) (ho : (honest r).Nonempty) : ∀ v t, ∀ b ∈ (run r c W η).has v t, ∀ h T, ∀ u ∈ honest r, (u, h, T) ∈ (record r).leaving b →
    ∃ t' < t, ∃ w, (quick r).signs (paper r c W η) (run r c W η) w t' T ∨ T ≤ (knows r w t').root := by
  rintro v t b hb h T u hu ⟨p, ⟨y, hy, rfl⟩, e⟩
  obtain ⟨rfl, e1⟩ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  obtain ⟨n, hn, l, hev, hs⟩ := vote_signed hc ho hb hy (honest_until hu _)
  obtain ⟨t', ht', -, h⟩ := signs_of (sign_locked hc hs hev)
  exact ⟨t', ht'.trans_lt hn, _, .inl h⟩

/-! ## What was signed before a slot -/

variable (r) in
/-- All honest votes for finality on the chain of `b` were signed before time `T`. -/
private def Old (T : Nat) (b : Name r) : Prop := ∀ y ∈ Reading.onChain b, r.2.key y.val ∈ honest r →
  ∃ n < T, ∃ l, r.2.events[l]? = some (.tick (r.2.key y.val) (time r n)) ∧ SignAt r (r.2.key y.val) l y

/-- **Some node has a chain that goes up to `b` or higher after its events before time `T`.** -/
@[expose] def HadBefore (r : (epbsSystem ep V).Run) [Ordered r] (T : Nat) (b : Name r) : Prop := ∃ w, ∃ i ≤ r.2.events.length, Before (r := r) w i T ∧ ∃ A ∈ (Reads.atCut r w i).node.fg.tree, b ≤ ⟨A.root⟩

omit [Nonempty V] [Ordered r] in
theorem Before.mono (hc : Faithful r) {w : V} {i T T' : Nat} (h : Before (r := r) w i T) (hT : T ≤ T') : Before (r := r) w i T' := by
  rcases hT.eq_or_lt with rfl | hT
  · exact h
  intro l hl ev he hn hd
  refine .inr ((h l hl ev he hn hd).elim (fun h => ?_) (·.trans (time_lt hT)))
  exact ((lt_cut hc.exec he).1 h).elim (·.trans (time_lt hT)) fun h => h.1.trans_lt (time_lt hT)

/-- Then all honest votes on the chain of `b` were signed before. -/
private theorem HadBefore.old (hc : Faithful r) (ho : (honest r).Nonempty) {T : Nat} {b : Name r} (h : HadBefore r T b) : Old r T b := by
  obtain ⟨w, i, hi, hcut, A, hA, hb⟩ := h
  rintro y ⟨d, D, h1, h2⟩ hu
  obtain ⟨_, g, -⟩ := good_cut hc ho w i
  obtain ⟨B, hB, hy⟩ := in_chain hc g.isStore hA ⟨d, D, le_trans h1 hb, h2⟩
  exact signed_before hc hi hcut hB hy (honest_until hu _)

/-- Who casts a vote has the block that it votes for. -/
theorem cast_known (hc : Faithful r) {v : V} {k : Nat} {y : HeadVote (Fintype.card V)} (h : CastIn (sp := paramsOf r v) (eventLog r v k) (.head y)) : ∃ A ∈ (Reads.atCut r v (k + 1)).node.fg.tree, A.root = y.target.root := by
  have hv := hc.exec
  obtain ⟨hs, ho⟩ := cast_released hv (.inl ⟨y, rfl⟩) h
  have hk : r.2.key y.signer = v := by rw [((event_casts hv v k).own _ h).1]; exact r.2.key.apply_symm_apply v
  obtain ⟨j, hj, hE⟩ := emittedAt_of_release hv (a := y) (by rw [hk]; exact hs) ho rfl
  obtain ⟨T, hT, e, -⟩ := emitted_target_slot_le hv hE
  rw [hk] at hT
  exact ⟨T, (cut_later hc v (Nat.succ_le_succ hj)).1 hT, e⟩

/-- **What a validator has a lock on is older than the slot in which another one confirms a block alone**, when it signs 1 delay into this slot. If the lock is of this slot, it rests on the one vote of the slot, and who cast it knew the block at the start of the slot. -/
theorem locked_old (hc : Faithful r) {v u : V} {s k j : Nat} (hu : ∀ τ ≤ r.2.horizon, τ ≤ time r (4 * (s + 1) + 2) → r.2.point.HonestAt u τ) (hev : r.2.events[k]? = some (.tick v (time r (4 * s + 5)))) {X Z : Spot r} (hr : (before r v k j).root ≤ X)
    {t : Nat} (ht : t ≤ 4 * s + 5) (h : (quick r).locked (paper r c W η) (run r c W η) v t X) {k' : Nat} (L : Lone r c W η u s k' Z) (hev' : r.2.events[k']? = some (.tick u (time r (4 * (s + 1))))) :
    HadBefore r (4 * (s + 1)) X.block := by
  have hx := hc.exec
  have hk := (List.getElem?_eq_some_iff.1 hev).1
  have hhk : r.2.point.HonestAt v (evtTime r k) := evtTime_of_getElem hev ▸ (show r.2.ExecutionValid from hx).honest_only _ (List.mem_of_getElem? hev)
  rcases h with ⟨h2, _, ⟨N, hN, rfl⟩, hXN⟩ | ⟨h1, w, hw, hXw⟩
  · -- a lock with which it began a slot
    have hN : N ∈ (EpbsRun.first r c W η v ((t - 2) / 4)).all := hN
    have hi : 4 * ((t - 2) / 4) + 2 ≤ t := by omega
    generalize (t - 2) / 4 = i at hN hi
    obtain ⟨o, hN⟩ := EpbsRules.part_all.1 hN
    have K := (locks_proposal hc c W η v i).1
    have hcut : cut r (4 * (i + 1)) ≤ k := by
      refine not_lt.1 fun h => ?_
      have h1 := ((lt_cut hx hev).1 h).elim id fun h => absurd h.2 one_ne_zero
      have := lt_of_time (r := r) h1
      omega
    obtain ⟨M, hM, P, -, eP, hNP, -⟩ := K.there o N hN (((cut_later hc v hcut).2.trans (before_later hc hk hhk (Nat.zero_le j)).2).trans (hr.trans hXN))
    obtain ⟨-, P', eP', A, hA, eA⟩ := K.known M hM
    have e : (⟨A.root⟩ : Name r) = P.block := Slots.Name.ext (eA.trans (congrArg EpbsGoldilocks.Node.root (eP'.trans eP.symm)))
    exact ⟨v, cut r (4 * (i + 1)), List.countP_le_length, (before_cut_tick v _).mono hc (by omega), A, hA, e ▸ block_le (hXN.trans hNP)⟩
  · -- an early confirmation, on the votes of three quarters
    have hi : 4 * ((t - 1) / 4) + 1 = t := by omega
    generalize (t - 1) / 4 = i at hw hi
    rcases i with _ | i
    · rw [show (quick r).all v 0 = [] from by unfold Quick.all; rw [quick_start, quick_start]; rfl] at hw
      cases hw
    have h3 : ThreeQuarters (fun _ A => A.ncard) (committee r c W η) (i + 1) w.votes w.block :=
      (List.mem_append.1 hw).elim (allowed_mem _ _ (quick_may hc c W η v i).1) (allowed_mem _ _ (quick_may hc c W η v i).2)
    obtain ⟨z, ⟨Y, hY, hwY⟩, hz⟩ : (backers w.votes w.block ∩ committee r c W η (i + 1)).Nonempty := Set.nonempty_of_ncard_ne_zero (by
      unfold ThreeQuarters at h3
      dsimp only at h3
      rw [committee_card hx] at h3
      have : 0 < (params r).committeeSize := seats_pos
      omega)
    obtain ⟨d, k₀, m, x, -, hk₀, -, hm, -, ht₀, rfl⟩ := quick_facts hw
    have hXY : X.block ≤ Y.block := block_le (hXw.trans hwY)
    obtain ⟨⟨y, τ, hy, -, hys, e⟩, ⟨A, hA, eA, -⟩, -⟩ := hY
    rcases (show i ≤ s by omega).lt_or_eq with his | rfl
    · -- of an earlier slot
      obtain ⟨j₀, e₀, ℓ₀, he₀, -, h₀⟩ := mem_checks.1 hm
      have hA : A ∈ (before r v k₀ j₀).fg.tree := by rcases h₀ with ⟨-, rfl⟩ | ⟨_, -, _, -, rfl⟩ <;> exact hA
      obtain ⟨-, -, -, -, -, hh₀⟩ := call_event hx he₀
      refine ⟨v, k₀ + 1, hk₀, Before.mono (T := 4 * (i + 1) + 2) hc (fun l hl ev he _ _ => .inr ?_) (by omega), A, (before_end hc hk₀ hh₀ j₀).1 hA, hXY.trans (le_of_eq (Slots.Name.ext eA.symm))⟩
      rw [← evtTime_of_getElem he]
      exact (evtTime_mono hx (Nat.lt_succ_iff.1 hl) hk₀).trans_lt ht₀
    · -- of this slot: the vote is that of the one member
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [L.all] at hz
      obtain rfl := Set.mem_singleton_iff.1 hz
      obtain ⟨y', hcast, hs'⟩ := L.casts
      obtain ⟨k₁, -, hcast'⟩ := held_cast hx (x := r.2.key y.signer) hk₀ (m := .head y) (.inl ⟨y, τ, rfl, (check_in hx hm).2.2.1 hy⟩) (congrArg some (r.2.key.symm_apply_apply y.signer).symm)
        (hu _ (Family.cutTime_succ_mem hx hk₀).2 ht₀.le)
      obtain ⟨rfl, rfl⟩ := one_head hx hcast' hcast (hys.trans hs'.symm)
      obtain ⟨T, hT, eT⟩ := cast_known hc hcast
      refine ⟨_, _, (List.getElem?_eq_some_iff.1 hev').1, before_tick hc hev', T, hT, hXY.trans (le_of_eq (Slots.Name.ext ?_))⟩
      have hfit := cast_fits hc hcast
      rw [hs'] at hfit
      rw [target_fits hfit]
      exact eT.symm

/-- A voter that confirms its block alone votes in the same tick. So what the level says it knew at its vote, it has after this tick. -/
theorem vote_tick (hc : Faithful r) {u : V} {s k : Nat} {X : Spot r} (L : Lone r c W η u s k X) : (EpbsRun.at r u (4 * (s + 1) + 1)).fg.tree ⊆ (Reads.atCut r u (k + 1)).node.fg.tree := by
  have hv := hc.exec
  obtain ⟨y, hcast, hs⟩ := L.casts
  obtain ⟨e, hmem, ℓ, hl, z, hz, hzm⟩ := id hcast
  obtain ⟨j, he⟩ := List.mem_iff_getElem?.1 hmem
  obtain ⟨ev, hev, -, -, -, hh⟩ := call_event hv he
  obtain ⟨-, -, hpost, hem⟩ := good_call hc he hl hh
  have hs : (params r).slot (evtTime r k) = s + 1 := ((event_casts hv u k).own _ hcast).2.1.symm.trans hs
  rw [hem] at hz
  have hr : ℓ.call ≠ .restart := fun h => by rw [h] at hz; cases hz
  rcases (step_casts (sp := params r) (r.2.ownKey u) e.acPre ℓ.frame (evtTime r k) ℓ.call).casts z hz with ⟨w, -, C⟩ | ⟨w, e, -⟩
  swap
  · rw [hzm] at e; cases e
  have h1 := C.new
  have h2 := C.noted
  rw [hs] at h1 h2
  obtain ⟨-, -, -, ⟨i, hat⟩, -⟩ := vote_call hc c W η he hl hr h1 (by rw [hpost]; exact h2)
  rw [show 4 * (s + 1) + 1 = 4 * s + 5 by omega, hat]
  exact (before_end hc (List.getElem?_eq_some_iff.1 hev).1 hh j).1

/-- What was signed before a slot was locked by its start. -/
private theorem old_locked (hc : Faithful r) {s : Nat} {b : Name r} (h : Old r (4 * s) b) {y : Goldilocks.FG.Att (Fintype.card V)} (hy : y ∈ Reading.onChain b) (hu : r.2.key y.val ∈ honest r) :
    ∃ t' ≤ 4 * s, (quick r).locked (paper r c W η) (run r c W η) (r.2.key y.val) t' ⟨⟨y.T⟩, .open⟩ := by
  obtain ⟨n, hn, l, hev, hs⟩ := h y hy hu
  rcases sign_locked hc hs hev with ⟨t', h1, -, h2⟩ | ⟨s', rfl, L⟩
  · exact ⟨t', by omega, h2⟩
  · exact ⟨_, by omega, L.held⟩

/-- **What a voter knows when it votes rests on no early confirmation of its slot** (`Optimistic.Timed.first`). Who signs with one is the whole committee, so it is this voter, and it votes first. -/
theorem voter_first (hc : Faithful r) (ho : (honest r).Nonempty) : ∀ s, ∀ v ∈ (run r c W η).voters s, ∀ b ∈ (run r c W η).has v (4 * s + 1), ∀ h T, ∀ u ∈ honest r, (u, h, T) ∈ (record r).leaving b →
    ∃ t' ≤ 4 * s, ∃ w, (quick r).locked (paper r c W η) (run r c W η) w t' T ∨ T ≤ (knows r w t').root := by
  rintro s v hv b hb h T u hu ⟨p, ⟨y, hy, rfl⟩, e⟩
  obtain ⟨rfl, e1⟩ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  obtain ⟨n, hn, l, hev, hs⟩ := vote_signed hc ho hb hy (honest_until hu _)
  rcases sign_locked hc hs hev with ⟨t', h1, -, h2⟩ | ⟨s', rfl, L⟩
  · exact ⟨t', by omega, _, .inl h2⟩
  rcases Nat.lt_or_ge (s' + 1) s with hlt | hge
  · exact ⟨_, by omega, _, .inl L.held⟩
  obtain rfl : s = s' + 1 := by omega
  obtain rfl : v = r.2.key y.val := by have := in_committee c W η _ (.inl hv); rwa [L.all] at this
  obtain ⟨A, hA, eA, -⟩ := hb
  obtain ⟨t', h1, h2⟩ := old_locked (c := c) (W := W) (η := η) hc (HadBefore.old hc ho ⟨_, l + 1, (List.getElem?_eq_some_iff.1 hev).1, before_tick hc hev, A, vote_tick hc L hA, le_of_eq (Slots.Name.ext eA.symm)⟩) hy hu
  exact ⟨t', h1, _, .inl h2⟩

/-- **Votes to finalize come after the block was justified** (`Optimistic.Timed.finalizes`). -/
theorem finalizes (hc : Clean r) (ho : (honest r).Nonempty) {o : Nat → Set V} : ∀ v t, ∀ b ∈ (run r c W η).has v t, ∀ h T, ∀ u ∈ honest r, (u, h, T) ∈ (record r).finalizing b →
    ∃ t' < t, ∃ b', Finality.Record.Passed (Finality.twoThirds V (Spot r)) ((record r).leaving b') (h, T) ∧ ∀ x ∈ honest r, (x, h, T) ∈ (record r).leaving b' →
      ∃ t'', (t'' < t' ∨ t'' = t' ∧ ∃ s, t' = 4 * s + 1 ∧ (committee r c W η s).ncard ≤ 2 * (o s).ncard) ∧ ∃ w, (quick r).locked (paper r c W η) (run r c W η) w t'' T ∨ T ≤ (knows r w t'').root := by
  rintro v t b hb h T u hu ⟨p, ⟨y, hy, q, hq, rfl⟩, e⟩
  obtain ⟨rfl, e1⟩ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  obtain ⟨n, hn, l, hev, hs⟩ := vote_signed hc ho hb hy (honest_until hu _)
  -- the chain that the signer went by
  obtain ⟨j, e, ℓ, E, he, hl, hcall, hE, ⟨Λ, i, Λ', hat⟩, M, hM, hexp, X, -, eX, hrX, hEX⟩ := sign_reads hc hs
  obtain ⟨-, -, -, -, -, hhon⟩ := call_event hc.exec he
  have hl' := (List.getElem?_eq_some_iff.1 hev).1
  have hst := isStore_before hc hl' hhon j
  obtain ⟨A', hA', hAE, hj⟩ := hst.signs_justified (sound hc) hE hat hq
  refine ⟨n, hn, ⟨⟨A'.root⟩, .open⟩, ((tied_of c W η hc ho (signed hc.toFaithful ho)).justifies ⟨⟨A'.root⟩, .open⟩ _ _ (congrArg (Option.map onSpot) hj)).2.2, ?_⟩
  rintro x hx ⟨p', ⟨y', hy', rfl⟩, e'⟩
  obtain ⟨rfl, e1'⟩ := Prod.mk.inj e'
  obtain ⟨-, eT⟩ := Prod.mk.inj e1'
  rw [← eT]
  obtain ⟨B', hB', hyB'⟩ := in_chain hc hst hA' hy'
  obtain ⟨m, hm, l', hev', hs'⟩ := signed_tick hc hev ((before_end hc hl' hhon j).1 hB') hyB' hx
  rcases sign_locked hc hs' hev' with ⟨t', h1, -, h2⟩ | ⟨s, rfl, L⟩
  · exact ⟨t', .inl (h1.trans_lt hm), _, .inl h2⟩
  rcases Nat.lt_or_ge (4 * s + 5) n with hlt | hge
  · exact ⟨_, .inl hlt, _, .inl L.held⟩
  -- it signs 1 delay after the start of the slot, for a chain below one of its locks
  obtain ⟨t', h1, -, h2⟩ := (locks_sign hc c W η he hl hcall (evtTime_of_getElem hev) hM hexp eX hrX).resolve_right fun ⟨_, h, _⟩ => by omega
  obtain rfl : n = 4 * s + 5 := by omega
  have old := (locked_old hc (honest_until hx _) hev hrX h1 h2 L hev').old hc ho
  have hAX : (⟨A'.root⟩ : Name r) ≤ X.block := ((hst.le_iff (sound hc) hA' hE).2 hAE).trans (block_le hEX)
  obtain ⟨t'', h3, h4⟩ := old_locked (c := c) (W := W) (η := η) hc old (show y' ∈ Reading.onChain X.block from let ⟨d, D, h5, h6⟩ := hy'; ⟨d, D, le_trans h5 hAX, h6⟩) hx
  exact ⟨t'', .inl (by omega), _, .inl h4⟩

end Ordered

end Consensus.Layers.Slots.EpbsRun
end
