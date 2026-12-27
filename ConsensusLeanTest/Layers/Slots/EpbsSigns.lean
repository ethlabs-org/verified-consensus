module
public import ConsensusLeanTest.Layers.Slots.EpbsBlocks
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Slots.EpbsLocks
import ConsensusLeanTest.Layers.Slots.EpbsProposals
import ConsensusLeanTest.Layers.Slots.NamesProof
import all ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.AttReleasedBefore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.TreeFrom
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Shares
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Attest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Provenance.Provenance
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Lemmas.Model.Protection
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # What honest validators sign for finality in today's ePBS

An honest validator signs only for a block below one of its locks (`sign_reads`). It signs in a
tick, at a full delay, and its signature is on a chain only later (`signed_before`): a block that a
node takes in a tick has no signature that the node had not seen before this tick.

`signed` and `finalizes` are the two rules of the level that follow. They ask that a lock with
which the node signs is a lock on paper too. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-! ## When a signature was made -/

open Model Family FGProjection FGProjection.RunCuts FGProjection.Calls in
/-- **Where a signature on a block comes from.** The node got it with an earlier event of its own, and before this the validator had released it. If this is the last event so far, something was delivered in it: in a tick a node takes no signature that it had not seen. -/
theorem att_from (hv : (epbsSystem ep V).Valid r) {v : V} {i : Nat} (_ : i ≤ r.2.events.length) {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v i).node.fg.tree) {a : Goldilocks.FG.Att (Fintype.card V)}
    (ha : a ∈ B.fgPayload) (hu : r.2.key a.val ∉ r.2.faultyAt r.2.horizon) :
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
    have hh : r.2.key a.val ∉ r.2.faultyAt ev.time := fun hf => hu (r.2.faultyAt_mono (hv'.in_horizon ev (List.mem_of_getElem? he)).2 hf)
    obtain ⟨l', hl', τ', h1, h2⟩ := signed_part_released r.2 hv' h hx hxa hh
    exact ⟨l, hl, ev, he, hn, fun e => ⟨O, _, Option.some.inj (he.symm.trans (hlast e))⟩, l', hl', τ', x, h1, h2, hxm⟩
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
/-- **A signature on a block was made before time `T`**, if the node's events so far came before the tick of this time, and also right after this tick. -/
private theorem signed_before (hc : Clean r) {v : V} {i T : Nat} (hi : i ≤ r.2.events.length)
    (hcut : ∀ l < i, ∀ ev, r.2.events[l]? = some ev → ev.node = v → (l + 1 = i → ∃ O τ, ev = .deliver v O τ) → l < cut r T ∨ ev.time < time r T)
    {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v i).node.fg.tree) {a : Goldilocks.FG.Att (Fintype.card V)} (ha : a ∈ B.fgPayload) (hu : r.2.key a.val ∈ honest r) :
    ∃ n < T, ∃ l, r.2.events[l]? = some (.tick (r.2.key a.val) (time r n)) ∧ SignAt r (r.2.key a.val) l a := by
  obtain ⟨l, hl, ev, he, hn, hd, l', hl', t, x, h1, h2, h3⟩ := att_from hc.exec hi hB ha hu
  obtain ⟨n, hev, hs⟩ := sign_tick hc.exec h1 h2 h3
  refine ⟨n, lt_of_time (r := r) ?_, l', hev, hs⟩
  rcases hcut l hl ev he hn hd with h | h
  · exact ((lt_cut hc.exec hev).1 (hl'.trans_lt h)).elim id fun h => absurd h.2 one_ne_zero
  · have hle := evtTime_mono hc.exec hl' (List.getElem?_eq_some_iff.1 he).1
    rw [evtTime_of_getElem hev, evtTime_of_getElem he] at hle
    exact lt_of_le_of_lt hle h

omit [Nonempty V] in
/-- After a tick a node has no block with a signature from its time. -/
private theorem signed_tick (hc : Clean r) {v : V} {k n : Nat} (hev : r.2.events[k]? = some (.tick v (time r n))) {B : Beacon (Fintype.card V)} (hB : B ∈ (Reads.atCut r v (k + 1)).node.fg.tree)
    {a : Goldilocks.FG.Att (Fintype.card V)} (ha : a ∈ B.fgPayload) (hu : r.2.key a.val ∈ honest r) :
    ∃ m < n, ∃ l, r.2.events[l]? = some (.tick (r.2.key a.val) (time r m)) ∧ SignAt r (r.2.key a.val) l a := by
  obtain ⟨hk, hek⟩ := List.getElem?_eq_some_iff.1 hev
  refine signed_before hc hk (fun l hl ev he hn hd => ?_) hB ha hu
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

section Ordered
variable [Ordered r]

/-- A node has no block with a signature from this time or later. -/
private theorem signed_at (hc : Clean r) {v : V} {t : Nat} {B : Beacon (Fintype.card V)} (hB : B ∈ (EpbsRun.at r v t).fg.tree)
    {a : Goldilocks.FG.Att (Fintype.card V)} (ha : a ∈ B.fgPayload) (hu : r.2.key a.val ∈ honest r) :
    ∃ n < t, ∃ l, r.2.events[l]? = some (.tick (r.2.key a.val) (time r n)) ∧ SignAt r (r.2.key a.val) l a := by
  rcases at_cases (r := r) v t with ⟨h4, h⟩ | ⟨-, e⟩
  · obtain ⟨k, j, e, ℓ, E⟩ := early_of hc.exec h
    obtain ⟨ev, hev, -⟩ := call_event hc.exec E.entry
    have hk := (List.getElem?_eq_some_iff.1 hev).1
    rw [E.is] at hB
    have hlt := E.before
    rw [show 4 * (t / 4) + 1 = t by omega] at hlt
    refine signed_before hc hk (fun l hl ev he _ _ => .inr ?_) ((before_end hc hk E.honest j).1 hB) ha hu
    have hle := evtTime_mono hc.exec (Nat.lt_succ_iff.1 hl) hk
    rw [evtTime_of_getElem he] at hle
    exact lt_of_le_of_lt hle hlt
  · rw [e] at hB
    exact signed_before hc List.countP_le_length (fun l hl _ _ _ _ => .inl hl) hB ha hu

omit [Ordered r] in
/-- A vote for finality on a chain is in one of its blocks, which the node has. -/
private theorem in_chain (hc : Clean r) {st} (hs : (reading r).IsStore st) {A : Beacon (Fintype.card V)} (hA : A ∈ st.tree) {y : Goldilocks.FG.Att (Fintype.card V)} (hy : y ∈ Reading.onChain (⟨A.root⟩ : Name r)) :
    ∃ B ∈ st.tree, y ∈ B.fgPayload := by
  obtain ⟨b, B, h1, ⟨h2, h3⟩, h4⟩ := hy
  obtain ⟨B', hB', e, -⟩ := (hs.below_iff (sound hc) hA).1 h1
  obtain rfl : B' = B := (sound hc).coherent.1 (hs.sub hB') h2 (e.trans h3.symm)
  exact ⟨_, hB', h4⟩

/-- **Nobody forges votes for finality**: one on a chain that a node knows was signed at an earlier step. -/
theorem vote_signed (hc : Clean r) (ho : (honest r).Nonempty) {v : V} {t : Nat} {b : Spot r} (hb : b ∈ (EpbsRun.at r v t).has) {y : Goldilocks.FG.Att (Fintype.card V)} (hy : y ∈ Reading.onChain b.block) (hu : r.2.key y.val ∈ honest r) :
    ∃ n < t, ∃ l, r.2.events[l]? = some (.tick (r.2.key y.val) (time r n)) ∧ SignAt r (r.2.key y.val) l y := by
  obtain ⟨A, hA, eA, -⟩ := hb
  rw [← show (⟨A.root⟩ : Name r) = b.block from Slots.Name.ext eA] at hy
  obtain ⟨_, g⟩ := good_any hc ho v t
  obtain ⟨B, hB, hyB⟩ := in_chain hc g.isStore hA hy
  exact signed_at hc hB hyB hu

/-! ## What a node signs for -/

/-- **What a node reads when it signs.** Right before, in the same event, it looks for a block to sign for. It finds a block `E` below a lock that has not run out, and its root is below this lock too. What it signs follows from the chain state of `E`. -/
theorem sign_reads (hc : Clean r) {v : V} {k : Nat} {a : Goldilocks.FG.Att (Fintype.card V)} (hs : SignAt r v k a) :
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

variable {c W η : Time} {G : Parts V (Spot r)}

private theorem locked_below {v : V} {t : Nat} {T X : Spot r} (h : T ≤ X) (hX : (quick r).locked G (run r c W η) v t X) : (quick r).locked G (run r c W η) v t T :=
  hX.imp (fun ⟨h1, Y, h2, h3⟩ => ⟨h1, Y, h2, h.trans h3⟩) fun ⟨h1, w, h2, h3⟩ => ⟨h1, w, h2, h.trans h3⟩

variable (lock : ∀ (v : V) (k j : Nat) (e : LogEntry (params r)) (ℓ : _) (n : Nat), (eventLog r v k)[j]? = some e → e.cut = .ac ℓ → ℓ.call = .toFG → evtTime r k = time r n →
  ∀ L ∈ e.acPre.locks, (params r).slot (evtTime r k) ≤ L.expiry → ∀ X : Spot r, (∃ A ∈ (before r v k j).fg.tree, A.root = X.block.root) → EpbsRules.node Slots.Name.root X = L.target →
    (before r v k j).root ≤ X → X = ⊥ ∨ ∃ t' ≤ n, (quick r).locked G (run r c W η) v t' X)
include lock

/-- **An honest validator signs only for a block on which it holds a lock** on paper, or for genesis. -/
private theorem sign_locked (hc : Clean r) {v : V} {k n : Nat} {a : Goldilocks.FG.Att (Fintype.card V)} (hs : SignAt r v k a) (hev : r.2.events[k]? = some (.tick v (time r n))) :
    ∃ t' ≤ n, ∃ w, (quick r).locked G (run r c W η) w t' ⟨⟨a.T⟩, .open⟩ ∨ (⟨⟨a.T⟩, .open⟩ : Spot r) ≤ (knows r w t').root := by
  obtain ⟨j, e, ℓ, E, he, hl, hcall, hE, ⟨Λ, i, Λ', hat⟩, L, hL, hexp, X, hX, eX, hrX, hEX⟩ := sign_reads hc hs
  obtain ⟨-, -, -, -, -, hy⟩ := call_event hc.exec he
  have hst := isStore_before hc (List.getElem?_eq_some_iff.1 hev).1 hy j
  have hT := (hst.signs_lowest (sound hc) hE hat).2.1
  have hTX : (⟨⟨a.T⟩, .open⟩ : Spot r) ≤ X := open_le.2 (hT.trans (block_le hEX))
  rcases lock v k j e ℓ n he hl hcall (evtTime_of_getElem hev) L hL hexp X hX eX hrX with rfl | ⟨t', h1, h2⟩
  · exact ⟨0, Nat.zero_le n, v, .inr (hTX.trans bot_le)⟩
  · exact ⟨t', h1, v, .inl (locked_below hTX h2)⟩

/-- **Votes to leave a height come from locks**, and were signed before they are on a chain (`Framed.Tied.signed`). -/
theorem signed (hc : Clean r) (ho : (honest r).Nonempty) : ∀ v t, ∀ b ∈ (run r c W η).has v t, ∀ h T, ∀ u ∈ honest r, (u, h, T) ∈ (record r).leaving b →
    ∃ t' < t, ∃ w, (quick r).locked G (run r c W η) w t' T ∨ T ≤ (knows r w t').root := by
  rintro v t b hb h T u hu ⟨p, ⟨y, hy, rfl⟩, e⟩
  obtain ⟨rfl, e1⟩ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  obtain ⟨n, hn, l, hev, hs⟩ := vote_signed hc ho hb hy hu
  obtain ⟨t', ht', h⟩ := sign_locked lock hc hs hev
  exact ⟨t', ht'.trans_lt hn, h⟩

/-- **Votes to finalize come after the block was justified** (`Optimistic.Timed.finalizes`). -/
theorem finalizes (hc : Clean r) (ho : (honest r).Nonempty) : ∀ v t, ∀ b ∈ (run r c W η).has v t, ∀ h T, ∀ u ∈ honest r, (u, h, T) ∈ (record r).finalizing b →
    ∃ t' < t, ∃ b', Finality.Record.Passed (Finality.twoThirds V (Spot r)) ((record r).leaving b') (h, T) ∧ ∀ x ∈ honest r, (x, h, T) ∈ (record r).leaving b' →
      ∃ t'' < t', ∃ w, (quick r).locked G (run r c W η) w t'' T ∨ T ≤ (knows r w t'').root := by
  rintro v t b hb h T u hu ⟨p, ⟨y, hy, q, hq, rfl⟩, e⟩
  obtain ⟨rfl, e1⟩ := Prod.mk.inj e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
  obtain ⟨n, hn, l, hev, hs⟩ := vote_signed hc ho hb hy hu
  -- the chain that the signer went by
  obtain ⟨j, e, ℓ, E, he, hl, hcall, hE, ⟨Λ, i, Λ', hat⟩, -⟩ := sign_reads hc hs
  obtain ⟨-, -, -, -, -, hhon⟩ := call_event hc.exec he
  have hl' := (List.getElem?_eq_some_iff.1 hev).1
  have hst := isStore_before hc hl' hhon j
  obtain ⟨A', hA', -, hj⟩ := hst.signs_justified (sound hc) hE hat hq
  refine ⟨n, hn, ⟨⟨A'.root⟩, .open⟩, ((tied_of c W η hc ho (signed lock hc ho)).justifies ⟨⟨A'.root⟩, .open⟩ _ _ (congrArg (Option.map onSpot) hj)).2.2, ?_⟩
  rintro x hx ⟨p', ⟨y', hy', rfl⟩, e'⟩
  obtain ⟨rfl, e1'⟩ := Prod.mk.inj e'
  obtain ⟨-, eT⟩ := Prod.mk.inj e1'
  obtain ⟨B', hB', hyB'⟩ := in_chain hc hst hA' hy'
  obtain ⟨m, hm, l', hev', hs'⟩ := signed_tick hc hev ((before_end hc hl' hhon j).1 hB') hyB' hx
  obtain ⟨t', ht', h⟩ := sign_locked lock hc hs' hev'
  exact ⟨t', ht'.trans_lt hm, eT ▸ h⟩

end Ordered

end Consensus.Layers.Slots.EpbsRun
end
