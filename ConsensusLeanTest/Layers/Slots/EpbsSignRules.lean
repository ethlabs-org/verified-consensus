module
public import ConsensusLeanTest.Layers.Slots.EpbsFinality
public import ConsensusLeanTest.Layers.Slots.EpbsMoments
public import ConsensusLeanTest.Layers.Slots.EpbsRunObligations
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Check.TodayFinalityProof
import ConsensusLeanTest.Layers.Slots.EpbsAdds
import ConsensusLeanTest.Layers.Slots.EpbsBlocks
import ConsensusLeanTest.Layers.Slots.EpbsClock
import ConsensusLeanTest.Layers.Slots.EpbsKeeps
import ConsensusLeanTest.Layers.Slots.EpbsLockChain
import ConsensusLeanTest.Layers.Slots.EpbsLockSign
import ConsensusLeanTest.Layers.Slots.EpbsMoves
import ConsensusLeanTest.Layers.Slots.EpbsPlaces
import ConsensusLeanTest.Layers.Slots.EpbsProposing
import ConsensusLeanTest.Layers.Slots.EpbsProposals
import ConsensusLeanTest.Layers.Slots.EpbsSigns
import ConsensusLeanTest.Layers.Slots.EpbsSound
import ConsensusLeanTest.Layers.Slots.EpbsTickBlocks
import ConsensusLeanTest.Layers.Slots.EpbsTimed
import ConsensusLeanTest.Layers.Slots.EpbsViews
import ConsensusLeanTest.Layers.Slots.NamesProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.Seed
import all ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.ReportPair
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Client
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # The rules by which honest validators of today's ePBS sign for finality

`signedByRules` proves `Today.SignedByRules` for a run of the engine, on any network. A node looks
once in a tick for a block to sign for (`looks_once`). It then signs for the block with which the
chain of this block came to its height, or its record of earlier votes stops it. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Epbs Framed Finality Layers.Today TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-! ## One look at a time -/

omit [Nonempty V] in
/-- A node has one tick at a time. -/
private theorem one_tick (hc : Clean r) {u : V} {t : Time} {k k' : Nat} (h : r.2.events[k]? = some (.tick u t)) (h' : r.2.events[k']? = some (.tick u t)) : k = k' :=
  (hc.valid.nodup.getElem_inj_iff (hi := (List.getElem?_eq_some_iff.1 h).1) (hj := (List.getElem?_eq_some_iff.1 h').1)).1 ((List.getElem?_eq_some_iff.1 h).2.trans (List.getElem?_eq_some_iff.1 h').2.symm)

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private theorem pair_permitted {n : Nat} {Λ : Goldilocks.FG.Record} {σ : Goldilocks.FG.ChainState n} (h : σ.previousHeightJustified) : Λ.finalityPair σ = if Λ.permits σ.hj σ.J then some (σ.hj, σ.J) else none := ite_eq_left h

/-- **A node looks once at a time.** -/
theorem looks_once (hc : Clean r) {u : V} {t k j k' j' : Nat} {e ℓ e' ℓ'} (h : LooksAt r u t k j e ℓ) (h' : LooksAt r u t k' j' e' ℓ') : k = k' ∧ j = j' ∧ e = e' ∧ ℓ = ℓ' := by
  obtain rfl := one_tick hc h.event h'.event
  obtain ⟨-, -, -, -, only⟩ := toFG_call h.entry h.call h.kind
  obtain rfl := only j' e' ℓ' h'.entry h'.call h'.kind
  obtain rfl := Option.some.inj (h.entry.symm.trans h'.entry)
  exact ⟨rfl, rfl, rfl, Goldilocks.Cut.ac.inj (h.call.symm.trans h'.call)⟩

/-- The state in which a node looks is in order. -/
theorem good_look (hc : Clean r) {u : V} {t k j : Nat} {e ℓ} (L : LooksAt r u t k j e ℓ) :
    ∃ m : Moment r, Good (time r t) m ∧ m.fg = (before r u k j).fg ∧ m.has = (before r u k j).has ∧ m.known = (before r u k j).known ∧ ℓ.frame = m.fg.toFrame ∧ m.ac = eraseState e.acPre ∧ eraseState m.ac = m.ac := by
  obtain ⟨-, -, -, -, -, hh⟩ := call_event hc.exec L.entry
  obtain ⟨g, hf, -, -⟩ := good_call hc L.entry L.call hh
  rw [L.kind, show evtTime r k = time r t from evtTime_of_getElem L.event] at g
  have e0 : (before r u k j).ac = e.acPre := by unfold before; dsimp only; rw [L.entry]; rfl
  refine ⟨{ before r u k j with ac := eraseState e.acPre }, g, rfl, ?_, ?_, hf, rfl, g.fine.erased⟩
  · unfold Moment.has; rw [e0]; rfl
  · unfold Moment.known Moment.has; rw [e0]; rfl

/-- What a node knows when it signs. -/
theorem knowing_eq (hc : Clean r) {u : V} {t k j : Nat} {e ℓ} (L : LooksAt r u t k j e ℓ) :
    knowing r u t = { (before r u k j).known with chains := (before r u k j).has ∩ (EpbsRun.at r u (t + 1)).has } := by
  classical
  have hex : ∃ m : Moment r, ∃ k j e ℓ, LooksAt r u t k j e ℓ ∧ m = before r u k j := ⟨_, k, j, e, ℓ, L, rfl⟩
  unfold knowing
  rw [dite_eq_left hex]
  obtain ⟨k', j', e', ℓ', h, h'⟩ := hex.choose_spec
  obtain ⟨rfl, rfl, -, -⟩ := looks_once hc h L
  rw [h']

open Classical in
/-- A place as the paper has it one delay later. -/
@[expose] noncomputable def onPaper (r : (epbsSystem ep V).Run) (u : V) (t : Nat) (X : Spot r) : Spot r := if X ∈ (EpbsRun.at r u (t + 1)).has then X else ⟨X.block, .open⟩

theorem onPaper_block {u : V} {t : Nat} {X : Spot r} : (onPaper r u t X).block = X.block := by
  unfold onPaper; split <;> rfl

/-- What it signs for on paper. -/
theorem source_iff (hc : Clean r) {u : V} {t : Nat} {X : Spot r} : sourceAt r u t = some X ↔ ∃ x, Finds r u t x ∧ X = onPaper r u t (spot r x) := by
  classical
  constructor
  · intro h
    unfold sourceAt at h
    split at h
    · rename_i hex
      exact ⟨_, hex.choose_spec, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨x, hx, rfl⟩
    have hex : ∃ x, Finds r u t x := ⟨x, hx⟩
    unfold sourceAt
    rw [dite_eq_left hex]
    obtain ⟨k, j, e, ℓ, L, h⟩ := hx
    obtain ⟨k', j', e', ℓ', L', h'⟩ := hex.choose_spec
    obtain ⟨rfl, rfl, rfl, rfl⟩ := looks_once hc L L'
    rw [← Option.some.inj (h.symm.trans h')]
    rfl

omit [Nonempty V] in
/-- Today's node signs for the block of the place that it finds. -/
private theorem toFG_found {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n) (t : Time) : ((epbsAC sp).toFG A Φ t).2 = (foundIn A Φ t).map (AC.beacon sp (eraseFrame Φ)) := by
  classical
  by_cases h : AC.joined sp (eraseState A) t
  · exact (ite_eq_left h).trans (congrArg (Option.map _) (ite_eq_left h).symm)
  · have e : foundIn A Φ t = none := ite_eq_right h
    rw [e]
    exact ite_eq_right h

/-- **What a node finds is one of its places**, and it signs for the block of this place. -/
theorem finds_block (hc : Clean r) {u : V} {t k j : Nat} {e ℓ} (L : LooksAt r u t k j e ℓ) {x : Node} (hx : foundIn (sp := params r) e.acPre ℓ.frame (evtTime r k) = some x) :
    ∃ C ∈ (before r u k j).fg.tree, C.root = x.root ∧ spot r x ∈ (before r u k j).has ∧ ((epbsAC (params r)).toFG e.acPre ℓ.frame (evtTime r k)).2 = some C := by
  classical
  obtain ⟨m, g, hfg, hhas, -, hf, hac, -⟩ := good_look hc L
  have hΦ : eraseFrame ℓ.frame = m.fg.toFrame := by rw [hf]; exact g.fine.frame
  have h2 := toFG_found (sp := params r) e.acPre ℓ.frame (evtTime r k)
  rw [hx, hΦ] at h2
  unfold foundIn at hx
  dsimp only at hx
  split at hx
  swap
  · cases hx
  obtain ⟨⟨B, hB, eB, hp⟩, -⟩ := (Confirmation.deepest_spec hx).1
  rw [hΦ] at hB
  obtain ⟨h3, h4⟩ := AC.beacon_spec (params r) m.fg.toFrame (x := x) ⟨B, hB.1, eB⟩
  refine ⟨_, hfg ▸ h3.1, h4, hhas ▸ ⟨B, hB.1.1, eB, fun h => ?_⟩, h2⟩
  have hs : x.status = .full := by
    revert h; unfold spot; cases x.status <;> simp [payload]
  rcases hp with hp | ⟨hp, -⟩
  · rw [hs] at hp; cases hp
  · rw [hac]; exact hp hs

/-! ## What is signed -/

omit [Nonempty V] in
private theorem sign_step (hc : Clean r) {u : V} {k : Nat} {a : Goldilocks.FG.Att (Fintype.card V)} (hs : SignAt r u k a) : ∃ n, r.2.events[k]? = some (.tick u (time r n)) := by
  obtain ⟨t, o, h1, h2, h3, -⟩ := signAt_released_signed hs
  obtain ⟨n, h, -⟩ := sign_tick hc.exec h1 h2 h3
  exact ⟨n, h⟩

/-- An earlier signature is one of an earlier time. -/
private theorem earlier (hc : Clean r) {u : V} {t k k' : Nat} (hev : r.2.events[k]? = some (.tick u (time r t))) (hk : k' ≤ k) {a : Goldilocks.FG.Att (Fintype.card V)} (hs : SignAt r u k' a) :
    ∃ t' ≤ t, (k' < k → t' < t) ∧ readVote (gp := (params r).toParams.fg) (named r) a ∈ (votes r).sends u t' := by
  obtain ⟨n, hn⟩ := sign_step hc hs
  have h := evtTime_mono hc.exec hk (List.getElem?_eq_some_iff.1 hev).1
  rw [evtTime_of_getElem hn, evtTime_of_getElem hev] at h
  have hle : n ≤ t := by
    by_contra h'
    exact absurd h (not_le.2 (mul_lt_mul_of_pos_right (by exact_mod_cast not_le.1 h') r.1.ΔAC_pos))
  exact ⟨n, hle, fun hlt => lt_of_le_of_ne hle fun e => hlt.ne (one_tick hc (e ▸ hn) hev), k', a, hn, hs, rfl⟩

section Ordered
variable [Ordered r]

private theorem lt_open {Z : Spot r} {b : Name r} (h : Z < ⟨b, .open⟩) : Z.block < b := by
  rcases (show Z ≤ _ from h.le) with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact absurd (Place.ext h1 (h2.elim id id)) h.ne
  · exact h1

/-- **The entry of a chain** to its height is in its state. -/
private theorem entry_at (hc : Clean r) (ho : (honest r).Nonempty) {X T : Spot r} (h : (record r).Enters X T) :
    T = named r (Reading.chain X.block).Th ∧ (Reading.chain T.block).h = (record r).height X ∧ (Reading.chain T.block).Th = T.block.root := by
  have S := stepped hc ho
  have h1 := (S.entry readsStates X).1
  have h2 := (S.entry readsStates T).1
  refine ⟨Today.first_one h.first h1.first (h.2.1.trans h1.2.1.symm) (S.tree _ _ _ h.1 h1.1), h.2.1, ?_⟩
  exact congrArg (fun X : Spot r => X.block.root) (Today.first_one h2.first h.first h2.2.1 (.inl h2.1))

omit [Ordered r] in
/-- The state of the entry of a block, in the store of the node. -/
private theorem entry_state (hc : Clean r) {st} (hs : (reading r).IsStore st) {C : Beacon (Fintype.card V)} (hC : C ∈ st.tree) :
    st.σ (st.σ C.root).Th = Reading.chain (⟨(Reading.chain (⟨C.root⟩ : Name r)).Th⟩ : Name r) := by
  obtain ⟨⟨T, hT, hTr, -⟩, -⟩ := Goldilocks.Store.entry_state_of_source _ _ _ _ hs.reachable C hC
  rw [hs.chain_eq (sound hc) hC, ← hTr, hs.chain_eq (sound hc) hT]

omit [Ordered r] in
/-- **Where a signature comes from**: the node has just looked, and signs for the block that it has found, by its record. -/
private theorem sign_names (hc : Clean r) {u : V} {t : Nat} {x} (hx : x ∈ (votes r).sends u t) :
    ∃ k j e ℓ y C a Λ', LooksAt r u t k j e ℓ ∧ foundIn (sp := params r) e.acPre ℓ.frame (evtTime r k) = some y ∧ C ∈ (before r u k j).fg.tree ∧ C.root = y.root ∧ spot r y ∈ (before r u k j).has ∧ SignAt r u k a ∧
      x = readVote (gp := (params r).toParams.fg) (named r) a ∧
        ((Reads.atCut r u k).node.record).createAtt (Reads.atCut r u k).key ((before r u k j).fg.σ ((before r u k j).fg.σ C.root).Th) = some (a, Λ') := by
  obtain ⟨k, a, hev, hs, rfl⟩ := hx
  obtain ⟨q, Φ, E, ⟨e, he, ℓ, hl, hcall, rfl, hE⟩, ⟨e', he', hc'⟩, hfg, -⟩ := signAt_report hs
  have L : LooksAt r u t k q e ℓ := ⟨hev, he, hl, hcall⟩
  have h := attest_entry_answer he' hc'
  rw [hfg, ← before_fg] at h
  obtain ⟨⟨a', Λ'⟩, hat, h⟩ := Option.map_eq_some_iff.1 h.symm
  obtain rfl : a' = a := h
  rcases hy : foundIn (sp := params r) e.acPre ℓ.frame (evtTime r k) with _ | y
  · replace hE := (toFG_found (sp := params r) e.acPre ℓ.frame (evtTime r k)).symm.trans hE
    rw [hy] at hE
    cases hE
  obtain ⟨C, hC, eC, hhas, h3⟩ := finds_block hc L hy
  obtain rfl := Option.some.inj (h3.symm.trans hE)
  exact ⟨k, q, e, ℓ, y, C, a', Λ', L, hy, hC, eC, hhas, hs, rfl, hat⟩

private theorem locked_below {c W η : Time} {v : V} {t : Nat} {T X : Spot r} (h : T ≤ X) (hX : (quick r).locked (paper r c W η) (run r c W η) v t X) : (quick r).locked (paper r c W η) (run r c W η) v t T :=
  hX.imp (fun ⟨h1, Y, h2, h3⟩ => ⟨h1, Y, h2, h.trans h3⟩) fun ⟨h1, w, h2, h3⟩ => ⟨h1, w, h2, h.trans h3⟩

/-- What a node knows when it signs lies between what it knew before its tick and what it knows on paper one delay later. -/
private theorem knows_between (hc : Clean r) (ho : (honest r).Nonempty) (u : V) (t : Nat) :
    (EpbsRun.at r u t).has ⊆ (knowing r u t).chains ∧ (knowing r u t).chains ⊆ (EpbsRun.at r u (t + 1)).has ∧
      (EpbsRun.at r u t).root ≤ (knowing r u t).root ∧ (knowing r u t).root ≤ (EpbsRun.at r u (t + 1)).root := by
  classical
  have h1 := stores hc u (Nat.le_succ t)
  have h2 := climbs hc ho u (Nat.le_succ t)
  by_cases h : ∃ k j e ℓ, LooksAt r u t k j e ℓ
  swap
  · have e : knowing r u t = (EpbsRun.at r u t).known := dite_eq_right fun ⟨_, k, j, e, ℓ, L, _⟩ => h ⟨k, j, e, ℓ, L⟩
    rw [e]
    exact ⟨subset_rfl, h1, le_rfl, h2⟩
  obtain ⟨k, j, e, ℓ, L⟩ := h
  have hv := hc.exec
  have hk := (List.getElem?_eq_some_iff.1 L.event).1
  obtain ⟨-, -, -, -, -, hh⟩ := call_event hv L.entry
  obtain ⟨m, g, hfg, hhas, hkn, -, hac, -⟩ := good_look hc L
  rw [knowing_eq hc L]
  -- from the state before the tick
  have hcut : cut r t ≤ k := not_lt.1 fun h => ((lt_cut hv L.event).1 h).elim (lt_irrefl _) fun h => absurd h.2 one_ne_zero
  have h3 : (atTick r u t).has ⊆ (before r u k j).has ∧ (atTick r u t).root ≤ (before r u k j).root := by
    have b := before_later hc hk hh (Nat.zero_le j)
    have a := cut_later hc u hcut
    have s := (since_call hv hcut L.entry L.call (by rw [L.kind]; exact nofun)).1
    rw [L.kind] at s
    refine ⟨hhas ▸ has_sub (m' := m) (by rw [hfg]; exact a.1.trans b.1) (P := (time r t ≤ ·)) ?_, a.2.trans b.2⟩
    rw [hac]
    exact s
  have h4 : (EpbsRun.at r u t).has ⊆ (before r u k j).has ∧ (EpbsRun.at r u t).root ≤ (before r u k j).root := by
    rcases at_cases (r := r) u t with ⟨h4, hE⟩ | ⟨-, e⟩
    swap
    · rw [e]; exact h3
    obtain ⟨k', j', e', ℓ', E⟩ := early_of hv hE
    have hk' : k' < cut r t := by
      obtain ⟨ev, hev, -⟩ := call_event hv E.entry
      refine (lt_cut hv hev).2 (.inl ?_)
      have := E.before
      rw [show 4 * (t / 4) + 1 = t by omega, evtTime_of_getElem hev] at this
      exact this
    have l := (E.upto hv hk').1
    obtain ⟨_, g1⟩ := good_any hc ho u t
    obtain ⟨_, g2, -⟩ := good_cut hc ho u (cut r t)
    exact ⟨l.has.trans h3.1, (l.root_le g2.honest (Goldilocks.Store.cache_invariants _ _ _ _ g2.fine.reach).1 (Goldilocks.Store.cache_invariants _ _ _ _ g1.fine.reach).1).trans h3.2⟩
  exact ⟨fun X hX => ⟨h4.1 hX, h1 hX⟩, Set.inter_subset_right, h4.2, (tree_kept hc L).2⟩

/-- **The rules by which honest validators sign**, on any network. -/
theorem signedByRules (hc : Clean r) (ho : (honest r).Nonempty) (c W η : Time) :
    SignedByRules (TodayEpbsQuick.signerLocks slot Slots.Name.root ep.k ep.c (committee r c W η) (record r) (knows r) (quick r) (run r c W η) (mail r))
      (run r c W η) (record r) justified (knows r) (honest r) (votes r) := by
  classical
  have hx := sound hc
  have S := stepped hc ho
  have M := moves hc ho
  have grows : ∀ a b : Spot r, a ≤ b → (record r).height a ≤ (record r).height b := fun a b h => Reading.grows hx (block_le h)
  -- the place that is found is on paper
  have paperHas : ∀ {u t k j e ℓ y C}, LooksAt r u t k j e ℓ → C ∈ (before r u k j).fg.tree → C.root = y.root → spot r y ∈ (before r u k j).has →
      onPaper r u t (spot r y) ∈ (knowing r u t).chains ∧ (onPaper r u t (spot r y)).block = (⟨C.root⟩ : Name r) := by
    intro u t k j e ℓ y C L hC eC hy
    refine ⟨?_, onPaper_block.trans (Slots.Name.ext eC.symm)⟩
    rw [knowing_eq hc L]
    unfold onPaper
    split
    · rename_i h; exact ⟨hy, h⟩
    · exact ⟨⟨C, hC, eC, nofun⟩, ⟨C, (tree_kept hc L).1 hC, eC, nofun⟩⟩
  -- what a signature says about its source
  have names : ∀ {u t x}, x ∈ (votes r).sends u t → ∃ k j e ℓ C a Λ' X, LooksAt r u t k j e ℓ ∧ C ∈ (before r u k j).fg.tree ∧ SignAt r u k a ∧ x = readVote (gp := (params r).toParams.fg) (named r) a ∧
      (votes r).source u t = some X ∧ X ∈ (knowing r u t).chains ∧ X.block = (⟨C.root⟩ : Name r) ∧ a.h = (record r).height X ∧ (record r).Enters X (named r a.T) ∧ (reading r).IsStore (before r u k j).fg ∧
        ((Reads.atCut r u k).node.record).createAtt (Reads.atCut r u k).key ((before r u k j).fg.σ ((before r u k j).fg.σ C.root).Th) = some (a, Λ') := by
    intro u t x hx'
    obtain ⟨k, j, e, ℓ, y, C, a, Λ', L, hy, hC, eC, hhas, hs, rfl, hat⟩ := sign_names hc hx'
    obtain ⟨m, g, hfg, -⟩ := good_look hc L
    have hst := g.isStore
    rw [hfg] at hst
    obtain ⟨h1, h2, h3, h4⟩ := hst.signs_lowest hx hC hat
    obtain ⟨p1, p2⟩ := paperHas L hC eC hhas
    have eh : (record r).height (onPaper r u t (spot r y)) = a.h := by
      change (reading r).record.height _ = _
      rw [p2]; exact h1.symm
    refine ⟨k, j, e, ℓ, C, a, Λ', _, L, hC, hs, rfl, (source_iff hc).2 ⟨y, ⟨k, j, e, ℓ, L, hy⟩, rfl⟩, p1, p2, eh.symm, ⟨open_le.2 (p2 ▸ h2), h3.trans eh.symm, fun Z hZ => ?_⟩, hst, hat⟩
    rw [eh]
    exact h4 _ (lt_open hZ)
  -- a proposal is a block of a later slot than its parent
  have direct : ∀ A ∈ HonestBlocks r, 0 < A.slot → (proposal (⟨A.root⟩ : Name r)).parent ⋖ (proposal (⟨A.root⟩ : Name r)).block ∧ slot (proposal (⟨A.root⟩ : Name r)).parent.block < slot (proposal (⟨A.root⟩ : Name r)).block.block := by
    intro A hA h0
    have hcov := proposal_covers hc ho hA h0
    refine ⟨hcov, slot_mono hc ho ?_⟩
    have e : (proposal (⟨A.root⟩ : Name r)).block = ⟨⟨A.root⟩, .open⟩ := by rw [proposal_eq hc hA]
    rw [e] at hcov ⊢
    exact (below_block hcov hc).1
  constructor
  · intro u t
    obtain ⟨h1, h2, h3, h4⟩ := knows_between hc ho u t
    exact ⟨h1, h2, h3, h4⟩
  · intro u t b hb a ha
    change b ∈ (knowing r u t).chains at hb
    change a ∈ (knowing r u t).chains
    by_cases h : ∃ k j e ℓ, LooksAt r u t k j e ℓ
    · obtain ⟨k, j, e, ℓ, L⟩ := h
      obtain ⟨m, g, -, hhas, -⟩ := good_look hc L
      obtain ⟨_, g'⟩ := good_any hc ho u (t + 1)
      rw [knowing_eq hc L] at hb ⊢
      exact ⟨hhas ▸ has_below hc g (hhas ▸ hb.1) ha, has_below hc g' hb.2 ha⟩
    · have e : knowing r u t = (EpbsRun.at r u t).known := dite_eq_right fun ⟨_, k, j, e, ℓ, L, _⟩ => h ⟨k, j, e, ℓ, L⟩
      obtain ⟨_, g'⟩ := good_any hc ho u t
      rw [e] at hb ⊢
      exact has_below hc g' hb ha
  · intro u t p hp
    change (knowing r u t).justified = some p at hp
    change ∃ b ∈ (knowing r u t).chains, _
    by_cases h : ∃ k j e ℓ, LooksAt r u t k j e ℓ
    · obtain ⟨k, j, e, ℓ, L⟩ := h
      obtain ⟨m, g, hfg, -⟩ := good_look hc L
      have hst := g.isStore
      rw [hfg] at hst
      rw [knowing_eq hc L] at hp ⊢
      obtain ⟨q, e1, rfl⟩ := Option.map_eq_some_iff.1 hp
      obtain ⟨A, hA, e⟩ := hst.pair_justified hx e1
      exact ⟨⟨⟨A.root⟩, .open⟩, ⟨⟨A, hA, rfl, nofun⟩, ⟨A, (tree_kept hc L).1 hA, rfl, nofun⟩⟩, congrArg (Option.map onSpot) e⟩
    · have e : knowing r u t = (EpbsRun.at r u t).known := dite_eq_right fun ⟨_, k, j, e, ℓ, L, _⟩ => h ⟨k, j, e, ℓ, L⟩
      obtain ⟨_, g'⟩ := good_any hc ho u t
      rw [e] at hp ⊢
      obtain ⟨q, e1, rfl⟩ := Option.map_eq_some_iff.1 hp
      obtain ⟨A, hA, e⟩ := g'.isStore.pair_justified hx e1
      exact ⟨⟨⟨A.root⟩, .open⟩, ⟨A, hA, rfl, nofun⟩, congrArg (Option.map onSpot) e⟩
  · -- it signs for its source, or its record refuses
    intro u _ t X hX T hT
    obtain ⟨y, ⟨k, j, e, ℓ, L, hy⟩, rfl⟩ := (source_iff hc).1 hX
    obtain ⟨C, hC, eC, hhas, hto⟩ := finds_block hc L hy
    obtain ⟨-, p2⟩ := paperHas L hC eC hhas
    obtain ⟨m, g, hfg, -⟩ := good_look hc L
    have hst := g.isStore
    rw [hfg] at hst
    obtain ⟨e1, e2, e3⟩ := entry_at hc ho hT
    have hσ : (before r u k j).fg.σ ((before r u k j).fg.σ C.root).Th = Reading.chain T.block := by
      rw [entry_state hc hst hC, ← p2, e1]; rfl
    have hrep := report_row_or_higher (r := r) (y := u) (i := k) (p := j) ⟨e, L.entry, ℓ, L.call, L.kind, rfl, hto⟩
    dsimp only at hrep
    rw [← before_fg, hσ, e2, e3] at hrep
    have hTn : named r T.block.root = T := by rw [e1]; rfl
    rcases hrep with ⟨k', hk', a, hs, h1, h2⟩ | ⟨R, hR, k', hk', a, hs, h1, -⟩
    · obtain ⟨t', h3, -, h4⟩ := earlier hc L.event hk' hs
      exact .inl ⟨t', h3, _, h4, h1, by rw [← hTn, ← h2]; rfl⟩
    · obtain ⟨t', -, h3, h4⟩ := earlier hc L.event hk'.le hs
      refine .inr ⟨t', h3 hk', _, h4, named r R, fun e => hR (congrArg (fun X : Spot r => X.block.root) e), ?_⟩
      change a.fin.map _ = _
      rw [h1]; rfl
  · -- it signs for its source only, and under a lock
    intro u _ t x hx'
    obtain ⟨k, j, e, ℓ, C, a, Λ', X, L, hC, hs, rfl, h1, h2, -, h4, h5, -⟩ := names hx'
    refine ⟨X, h2, h1, h4, h5, .inl ?_⟩
    obtain ⟨j', e', ℓ', E, he, hl, hcall, hE, ⟨Λ, i, Λ₁, hat⟩, N, hN, hexp, Z, -, eZ, hrZ, hEZ⟩ := sign_reads hc hs
    obtain ⟨-, -, -, -, -, hy⟩ := call_event hc.exec he
    have hst := isStore_before hc (List.getElem?_eq_some_iff.1 L.event).1 hy j'
    have hT := (hst.signs_lowest hx hE hat).2.1
    obtain ⟨t', h6, h7⟩ := locks_sign hc c W η he hl hcall (evtTime_of_getElem L.event) hN hexp eZ hrZ
    exact ⟨t', h6, locked_below (open_le.2 (hT.trans (block_le hEZ))) h7⟩
  · -- a timeout is a second vote
    intro u _ t x hx' hto
    obtain ⟨k, j, e, ℓ, C, a, Λ', X, L, hC, hs, rfl, -, -, -, -, -, -, hat⟩ := names hx'
    obtain ⟨-, -, -, -, -, -, h4, -, h5⟩ := Goldilocks.FG.Record.createAtt_some hat
    have hto : a.timeout = true := hto
    obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.1 fun h => by simp [h5.2 h] at hto
    obtain ⟨k', hk', b, hb, e1, e2⟩ := (record_provenance u k).1 _ R (.inl hR)
    obtain ⟨t', -, h6, h7⟩ := earlier hc L.event hk'.le hb
    refine ⟨t', h6 hk', _, h7, e1, fun e => h4 (hR.trans (congrArg some ?_))⟩
    exact e2.symm.trans (congrArg (fun X : Spot r => X.block.root) e)
  · -- what it votes to finalize
    intro u _ t X hX x hx' h J hJ hh
    obtain ⟨k, j, e, ℓ, C, a, Λ', X', L, hC, hs, rfl, h1, -, p2, -, h5, hst, hat⟩ := names hx'
    obtain rfl := Option.some.inj (h1.symm.trans hX)
    rw [Today.justified_same M grows _ _ _ le_rfl h5] at hJ
    obtain ⟨-, e2, e3⟩ := entry_at hc ho h5
    have hσ : (before r u k j).fg.σ ((before r u k j).fg.σ C.root).Th = Reading.chain (⟨a.T⟩ : Name r) := by
      have e1 := (entry_at hc ho h5).1
      rw [entry_state hc hst hC, ← p2]
      exact congrArg (fun X : Spot r => Reading.chain X.block) e1.symm
    rw [hσ] at hat
    obtain ⟨q, hq, e4⟩ := Option.map_eq_some_iff.1 (show (Reading.justified (⟨a.T⟩ : Name r)).map onSpot = _ from hJ)
    unfold Reading.justified at hq
    split at hq
    swap
    · cases hq
    rename_i h0
    obtain rfl := Option.some.inj hq
    obtain ⟨e5, e6⟩ := Prod.mk.inj e4
    have e5 : (Reading.chain (⟨a.T⟩ : Name r)).hj = h := e5
    have e6 : (Reading.chain (⟨a.T⟩ : Name r)).J = J.block.root := congrArg (fun X : Spot r => X.block.root) e6
    have hJ' : J = named r J.block.root := by
      rw [← e6]; exact (Prod.mk.inj e4).2.symm
    have e2 : (Reading.chain (⟨a.T⟩ : Name r)).h = (record r).height X' := e2
    have hprev : (Reading.chain (⟨a.T⟩ : Name r)).previousHeightJustified := ⟨h0, by omega⟩
    have hfin := (Goldilocks.FG.Record.createAtt_some hat).2.2.2.2.1
    by_cases hp : (Reads.atCut r u k).node.record.permits h J.block.root
    · left
      have hp' : (Reads.atCut r u k).node.record.permits (Reading.chain (⟨a.T⟩ : Name r)).hj (Reading.chain (⟨a.T⟩ : Name r)).J := e5.symm ▸ e6.symm ▸ hp
      change a.fin.map _ = _
      rw [(hfin.trans (pair_permitted hprev)).trans (ite_eq_left hp')]
      exact congrArg some e4
    right
    have old := record_provenance (r := r) u k
    have other : ∀ {k' b R}, k' < k → SignAt r u k' b → b.h = h → b.T = R → R ≠ J.block.root → ∃ t' < t, ∃ y ∈ (votes r).sends u t', y.height = h ∧ (y.block ≠ J ∨ y.timeout = true) ∨ ∃ F ≠ J, y.final = some (h, F) := by
      intro k' b R hk' hb e1 e2 hne
      obtain ⟨t', -, h6, h7⟩ := earlier hc L.event hk'.le hb
      exact ⟨t', h6 hk', _, h7, .inl ⟨e1, .inl fun e => hne (e2.symm.trans (congrArg (fun X : Spot r => X.block.root) e))⟩⟩
    unfold Goldilocks.FG.Record.permits at hp
    rw [not_and_or, not_and_or, not_or, not_or] at hp
    rcases hp with ⟨h4, h5⟩ | h4 | ⟨h4, h5⟩
    · obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.1 h4
      obtain ⟨k', hk', b, hb, e1, e2⟩ := old.1 h R (.inl hR)
      exact other hk' hb e1 e2 fun e => h5 (e ▸ hR)
    · obtain ⟨R, hR⟩ := Finset.nonempty_iff_ne_empty.2 h4
      obtain ⟨k', hk', b, hb, e1, e2, R', hR', hne⟩ := record_timeout_provenance u k hR
      by_cases e : R = J.block.root
      · obtain ⟨k'', hk'', b', hb', e1', e2'⟩ := (record_provenance u k').1 h R' (.inl hR')
        exact other (hk''.trans hk') hb' e1' e2' (e ▸ hne)
      · exact other hk' hb e1 e2 e
    · obtain ⟨R, hR⟩ := Option.ne_none_iff_exists'.1 h4
      obtain ⟨k', hk', b, hb, e1, -⟩ := old.2 h R hR
      obtain ⟨t', -, h6, h7⟩ := earlier hc L.event hk'.le hb
      refine ⟨t', h6 hk', _, h7, .inr ⟨named r R, fun e => h5 (hR.trans (congrArg some (congrArg (fun X : Spot r => X.block.root) e))), ?_⟩⟩
      change b.fin.map _ = _
      rw [e1]; rfl
  · -- it votes to finalize only what is justified
    intro u _ t x hx' p hp
    obtain ⟨k, j, e, ℓ, C, a, Λ', X, L, hC, hs, rfl, h1, -, p2, -, -, hst, hat⟩ := names hx'
    refine ⟨X, h1, ?_⟩
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 (show a.fin.map _ = some p from hp)
    obtain ⟨A, hA, hAC, hj⟩ := hst.signs_justified hx hC hat hq
    exact ⟨⟨⟨A.root⟩, .open⟩, open_le.2 (p2 ▸ (hst.below_iff hx hC).2 ⟨A, hA, rfl, hAC⟩), congrArg (Option.map onSpot) hj⟩
  · -- nobody forges votes
    rintro v t b hb u hu x ⟨y, hy, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨n, hn, l, hev, hs⟩ := vote_signed hc ho hb hy hu
    exact ⟨n, hn, l, y, hev, hs, rfl⟩
  · -- a block is right above its parent
    intro s p Q hQ
    obtain ⟨_, _, it, _, _, _, hB, hs, _, _, rfl⟩ := leader_block hc c W η hQ
    exact direct _ hB (hs ▸ Nat.succ_pos s)

end Ordered

end Consensus.Layers.Slots.EpbsRun
end
