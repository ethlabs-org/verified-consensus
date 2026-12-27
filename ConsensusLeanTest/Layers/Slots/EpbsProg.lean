module
public import ConsensusLeanTest.Layers.Slots.EpbsKeepLocks
import ConsensusLeanTest.Layers.Slots.EpbsCounts
import ConsensusLeanTest.Layers.Combined.TodayLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLeanTest.Layers.Check.EpbsWalk
import ConsensusLeanTest.Layers.Check.Guide
import ConsensusLeanTest.Layers.Check.Move
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The locks of an ePBS node within a slot

`Prog` says how far a node is with its writes of slot `s + 1`: `w₁` are those before its vote, and
`w₂` those from its vote on. A check (`Prog.optimistic`) and a try to vote (`Prog.try`) carry it on,
with the writes that `quick` lists for them. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Chain Epbs Framed TodayEpbs EpbsRules

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run} [Ordered r]

section Level
variable (r) (c W η : Time)

/-- What the nodes may cross. -/
noncomputable abbrev limits (v : V) (t : Nat) : Framed.Limits (Spot r) := (knows r v t).limits (record r)

/-- What the nodes do with proposals. -/
noncomputable abbrev uses : Chain.Ballot V (Spot r) := TodayEpbsQuick.votes slot Slots.Name.root (limits r) (run r c W η) (mail r)

/-- How the locks of a slot arise. -/
noncomputable abbrev lockRule : Locks V (Spot r) := Today.locks (fun _ A => A.ncard) (committee r c W η) ep.k ep.c

/-- The locks with which node `v` begins slot `s + 1`. -/
noncomputable abbrev first (v : V) (s : Nat) : Stock (Spot r) := (quick r).stock (lockRule r c W η) (limits r) (TodayEpbsQuick.fresh ep.k ep.c) (uses r c W η) (run r c W η) v s

/-- What its vote in slot `s + 1` makes of its locks. -/
noncomputable abbrev voting (v : V) (s : Nat) (S : Stock (Spot r)) : Stock (Spot r) := S.voted (lockRule r c W η) (limits r) v s ((run r c W η).used (uses r c W η) v s)

/-- The locks after these writes of slot `s + 1`. -/
noncomputable abbrev writing (s : Nat) (S : Stock (Spot r)) (ws : List (Write V (Spot r))) : Stock (Spot r) := ws.foldl (Stock.write (TodayEpbsQuick.fresh ep.k ep.c) (s + 1)) S

/-- These writes are allowed when they come. -/
abbrev Allowed (s : Nat) (S : Stock (Spot r)) (ws : List (Write V (Spot r))) : Prop := S.AllowsAll (fun _ A => A.ncard) (committee r c W η) (TodayEpbsQuick.fresh ep.k ep.c) (s + 1) ws

open Classical in
/-- **What a check at this moment writes** in slot `s`, as `quick` lists it. -/
@[expose] noncomputable def gives (s d : Nat) (t : Time) (m : Moment r) : Option (Write V (Spot r)) :=
  if d = 1 ∧ m.ac.voted ≠ (s : Int) ∨ d = 2 ∧ m.ac.voted = (s : Int) then (finds t m).map (write m s d) else none

/-- **After this check** a block that three quarters back is confirmed early, or one above it: if the node takes part, if no lock with which it began the slot is against the block, and if none of its early confirmations `w₁` and `w₂` is. -/
@[expose] def MustAt (v : V) (s : Nat) (w₁ w₂ : List (Write V (Spot r))) (x : Time × Moment r) : Prop :=
  AC.joined (params r) x.2.ac x.1 → x.1 < time r (4 * s + 6) → ∀ C : Spot r, x.2.root ≤ C →
    ThreeQuarters (fun _ A => A.ncard) (committee r c W η) (s + 1) ⟨x.2.heads (s + 1), {y ∈ x.2.heads (s + 1) | y.2 ∈ x.2.has ∧ x.2.root ≤ y.2}, 0⟩ C →
      (∀ M ∈ (first r c W η v s).all, OneChain C M.block) → (∀ w, w ∈ w₁ ∨ w ∈ w₂ → OneChain C w.block) → ∃ w, (w ∈ w₁ ∨ w ∈ w₂) ∧ C ≤ w.block

/-- **How far a node is** with slot `s + 1`, after the checks `ms`. -/
@[expose] def Prog (v : V) (s : Nat) (ms : List (Time × Moment r)) (w₁ w₂ : List (Write V (Spot r))) (m : Moment r) : Prop :=
  ((∀ x ∈ ms, MustAt r c W η v s w₁ w₂ x) ∧ Allowed r c W η s (first r c W η v s) w₁) ∧
    (m.ac.voted ≠ ((s + 1 : Nat) : Int) ∧ w₂ = [] ∧ Tracks m s (writing r s (first r c W η v s) w₁) ∨
      m.ac.voted = ((s + 1 : Nat) : Int) ∧ v ∈ (run r c W η).up s 5 ∧ Allowed r c W η s (voting r c W η v s (writing r s (first r c W η v s) w₁)) w₂ ∧
        Tracks m s (writing r s (voting r c W η v s (writing r s (first r c W η v s) w₁)) w₂))
end Level

omit [DecidableEq V] [Nonempty V] [Fintype V] in
theorem allows_append {B : Type} [PartialOrder B] [OrderBot B] {size : Nat → Set V → Nat} {com : Nat → Set V} {e : Fresh B} {n : Nat} (ws ws' : List (Write V B)) : ∀ S : Stock B,
    S.AllowsAll size com e n (ws ++ ws') ↔ S.AllowsAll size com e n ws ∧ (ws.foldl (Stock.write e n) S).AllowsAll size com e n ws' := by
  induction ws with
  | nil => exact fun S => ⟨fun h => ⟨trivial, h⟩, And.right⟩
  | cons w ws ih => exact fun S => ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, ((ih _).1 h2).1⟩, ((ih _).1 h2).2⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, (ih _).2 ⟨h2, h3⟩⟩⟩

variable {c W η : Time} {t : Time} {m m' : Moment r} {s : Nat} {v : V} {ms : List (Time × Moment r)} {w₁ w₂ : List (Write V (Spot r))}

/-- It is about the locks, the last vote, the blocks and the root. A node learns more blocks, and its root climbs. -/
theorem Prog.mono (P : Prog r c W η v s ms w₁ w₂ m) (h1 : m'.ac.locks = m.ac.locks) (h2 : m'.ac.voted = m.ac.voted) (h3 : m.fg.tree ⊆ m'.fg.tree) (h4 : m.root ≤ m'.root) : Prog r c W η v s ms w₁ w₂ m' := by
  have keep : ∀ {S}, Tracks m s S → Tracks m' s S := fun K => ⟨h1 ▸ K.1.mono (fun a ⟨A, hA, e⟩ => ⟨A, h3 hA, e⟩) h4, K.2⟩
  refine ⟨P.1, ?_⟩
  rw [h2]
  exact P.2.imp (fun h => ⟨h.1, h.2.1, keep h.2.2⟩) fun h => ⟨h.1, h.2.1, h.2.2.1, keep h.2.2.2⟩

theorem MustAt.mono {w₁' w₂' : List (Write V (Spot r))} {x : Time × Moment r} (h : MustAt r c W η v s w₁ w₂ x) (h1 : w₁ ⊆ w₁') (h2 : w₂ ⊆ w₂') : MustAt r c W η v s w₁' w₂' x :=
  fun a b C hr h3 hS hw => let ⟨w, hw', hC⟩ := h a b C hr h3 hS fun w hw' => hw w (hw'.imp (@h1 w) (@h2 w)); ⟨w, hw'.imp (@h1 w) (@h2 w), hC⟩

/-- Each lock after these writes is up to one from before, or up to a block written. -/
theorem writing_below (ws : List (Write V (Spot r))) : ∀ S : Stock (Spot r), ∀ M ∈ (writing r s S ws).all, (∃ N ∈ S.all, M.block ≤ N.block) ∨ ∃ w ∈ ws, M.block ≤ w.block := by
  induction ws with
  | nil => exact fun S M hM => .inl ⟨M, hM, le_rfl⟩
  | cons w ws ih =>
    intro S M hM
    rcases ih _ M hM with ⟨N, hN, h⟩ | ⟨w', hw', h⟩
    · rcases hN with (⟨K, hK, rfl⟩ | ⟨K, hK, rfl⟩) | ⟨K, hK, rfl⟩ | hN
      · exact .inl ⟨K, .inl (.inl hK), h.trans (highestUpTo_le _ _)⟩
      · exact .inl ⟨K, .inl (.inr hK), h.trans (highestUpTo_le _ _)⟩
      · exact .inl ⟨K, .inr hK, h.trans (highestUpTo_le _ _)⟩
      · exact .inr ⟨w, List.mem_cons_self, h.trans (congrArg Chain.Lock.block (hN : N = _)).le⟩
    · exact .inr ⟨w', List.mem_cons_of_mem _ hw', h⟩

theorem voting_below (S : Stock (Spot r)) : ∀ M ∈ (voting r c W η v s S).all, ∃ N ∈ S.all, M.block ≤ N.block := by
  rintro _ ((⟨K, hK, rfl⟩ | ⟨K, hK, rfl⟩) | ⟨K, hK, rfl⟩)
  exacts [⟨K, .inl (.inl hK), highestUpTo_le _ _⟩, ⟨K, .inl (.inr hK), highestUpTo_le _ _⟩, ⟨K, .inr hK, highestUpTo_le _ _⟩]

/-- A check does what it must. -/
theorem Good.must (hc : Clean r) (h : Good t m) (hm : Seated c W η m) (ht : (params r).slot t = s + 1) {S : Stock (Spot r)} (K : Tracks m s S) (hj : AC.joined (params r) m.ac t) (hlt : t < time r (4 * s + 6)) {C : Spot r} (hr : m.root ≤ C)
    (h1 : ThreeQuarters (fun _ A => A.ncard) (committee r c W η) (s + 1) ⟨m.heads (s + 1), {y ∈ m.heads (s + 1) | y.2 ∈ m.has ∧ m.root ≤ y.2}, 0⟩ C) (h2 : ∀ M ∈ S.all, OneChain C M.block) :
    ∃ Z, finds t m = some (node Slots.Name.root Z) ∧ (OneChain C Z → C ≤ Z) := by
  obtain ⟨T, one⟩ := K
  have v : EpbsRules.SameVotes Slots.Name.root r.2.key.symm m.fg.toFrame ⟨m.heads (s + 1), {x ∈ m.heads (s + 1) | x.2 ∈ m.has ∧ m.root ≤ x.2}, 0⟩ (m.ac.headView m.fg.toFrame ((params r).slot t) ⊤) (target r (s + 1)) := by
    rw [ht]; exact h.sameHeads hc (hlt.trans_le (time_mono (by omega))) _
  have hf : Fit m.fg.toFrame (s + 1) (m.ac.headView m.fg.toFrame ((params r).slot t) ⊤) := by
    rw [ht]; exact fit_view (sp := params r) (Φ := m.fg.toFrame) m.ac (s + 1) ⊤ (h.sees hc).ok.coherent.1
  have h0 : 0 < (params r).committeeSize := lt_of_lt_of_le (by decide) hc.many
  have hl : t < (params r).ts (s + 1 : Nat) + 2 * (params r).Δ := by
    refine hlt.trans_eq ?_
    change ((4 * s + 6 : Nat) : Int) * r.1.ΔAC = 4 * r.1.ΔAC * ((s + 1 : Nat) : Int) + 2 * r.1.ΔAC
    push_cast; ring
  have key := Stocked.must (sp := params r) (A := m.ac) (t := t) (committee := committee r c W η) (S := S) (h.sees hc) (h.inFrame hc) (ht.symm ▸ T) one ht v hf (fun x Y hY => hm.heads (s + 1) x Y hY.1) (committee_card hc.exec c W η (s + 1)) h0 hj hl hr h1 h2
  have e : finds t m = found (params r) m.ac m.fg.toFrame t := by
    unfold finds
    rw [show eraseFrame m.fg.toFrame = m.fg.toFrame from h.fine.frame]
    rfl
  rw [e]
  exact key

/-- **A check** carries on. -/
theorem Prog.optimistic (hc : Clean r) (h : Good t m) (hm : Seated c W η m) (ht : (params r).slot t = s + 1) (hlt : t < time r (4 * (s + 1) + 6)) (P : Prog r c W η v s ms w₁ w₂ m) :
    Prog r c W η v s (ms ++ [(t, m)]) (w₁ ++ (gives r (s + 1) 1 t m).toList) (w₂ ++ (gives r (s + 1) 2 t m).toList) { m with ac := AC.optimistic (params r) m.ac m.fg.toFrame t } := by
  obtain ⟨P1, P2⟩ := P
  have hv : (AC.optimistic (params r) m.ac m.fg.toFrame t).voted = m.ac.voted := AC.optimistic_voted ..
  have hl : ∀ d, ((finds t m).map (write m (s + 1) d)).toList = (finds t m).toList.map (write m (s + 1) d) := fun d => by cases finds t m <;> rfl
  obtain ⟨P0, P1⟩ := P1
  have old : ∀ x ∈ ms, MustAt r c W η v s (w₁ ++ (gives r (s + 1) 1 t m).toList) (w₂ ++ (gives r (s + 1) 2 t m).toList) x := fun x hx => (P0 x hx).mono (List.subset_append_left _ _) (List.subset_append_left _ _)
  -- the check itself
  have new : ∀ {S}, Tracks m s S → (∀ M ∈ S.all, (∃ N ∈ (first r c W η v s).all, M.block ≤ N.block) ∨ ∃ w, (w ∈ w₁ ∨ w ∈ w₂) ∧ M.block ≤ w.block) → MustAt r c W η v s (w₁ ++ (gives r (s + 1) 1 t m).toList) (w₂ ++ (gives r (s + 1) 2 t m).toList) (t, m) := by
    intro S K hS hj hlt' C hr h3 hF hw
    have ht' := Reading.tree (sound hc)
    obtain ⟨Z, hZ, hC⟩ := h.must hc hm ht K hj hlt' hr h3 fun M hM => by
      rcases hS M hM with ⟨N, hN, hMN⟩ | ⟨w, hw', hMN⟩
      · exact (hF N hN).elim (fun h4 => tree ht' _ _ _ h4 hMN) fun h4 => .inr (hMN.trans h4)
      · exact (hw w (hw'.imp (List.mem_append_left _) (List.mem_append_left _))).elim (fun h4 => tree ht' _ _ _ h4 hMN) fun h4 => .inr (hMN.trans h4)
    have hin : ∃ d, (d = 1 ∨ d = 2) ∧ gives r (s + 1) d t m = some (write m (s + 1) d (node Slots.Name.root Z)) := by
      by_cases hv : m.ac.voted = ((s + 1 : Nat) : Int)
      · exact ⟨2, .inr rfl, (ite_eq_left (.inr ⟨rfl, hv⟩)).trans (by rw [hZ]; rfl)⟩
      · exact ⟨1, .inl rfl, (ite_eq_left (.inl ⟨rfl, hv⟩)).trans (by rw [hZ]; rfl)⟩
    obtain ⟨d, hd, e⟩ := hin
    have hb : (write m (s + 1) d (node Slots.Name.root Z)).block = Z := spot_node Z
    have hmem : write m (s + 1) d (node Slots.Name.root Z) ∈ w₁ ++ (gives r (s + 1) 1 t m).toList ∨ write m (s + 1) d (node Slots.Name.root Z) ∈ w₂ ++ (gives r (s + 1) 2 t m).toList := by
      rcases hd with rfl | rfl
      · exact .inl (List.mem_append_right _ (by rw [e]; exact List.mem_singleton.2 rfl))
      · exact .inr (List.mem_append_right _ (by rw [e]; exact List.mem_singleton.2 rfl))
    exact ⟨_, hmem, hb.symm ▸ hC (hb ▸ hw _ hmem)⟩
  have all : MustAt r c W η v s (w₁ ++ (gives r (s + 1) 1 t m).toList) (w₂ ++ (gives r (s + 1) 2 t m).toList) (t, m) → ∀ x ∈ ms ++ [(t, m)], MustAt r c W η v s (w₁ ++ (gives r (s + 1) 1 t m).toList) (w₂ ++ (gives r (s + 1) 2 t m).toList) x := fun h x hx =>
    (List.mem_append.1 hx).elim (old x) fun hx => List.mem_singleton.1 hx ▸ h
  rcases P2 with ⟨h1, rfl, K⟩ | ⟨h1, h2, h3, K⟩
  · have hn := all (new K fun M hM => (writing_below _ _ M hM).imp id fun ⟨w, hw, h⟩ => ⟨w, .inl hw, h⟩)
    have e1 : gives r (s + 1) 1 t m = (finds t m).map (write m (s + 1) 1) := ite_eq_left (.inl ⟨rfl, h1⟩)
    have e2 : gives r (s + 1) 2 t m = none := ite_eq_right fun h => h.elim (fun h => absurd h.1 (by decide)) fun h => h1 h.2
    obtain ⟨k1, k2⟩ := h.check hc hm ht hlt K 1
    rw [e1, e2, hl] at hn ⊢
    refine ⟨⟨hn, (allows_append _ _ _).2 ⟨P1, k1⟩⟩, .inl ⟨hv ▸ h1, rfl, ?_⟩⟩
    unfold writing
    rw [List.foldl_append]
    exact k2
  · have hn := all (new K fun M hM => (writing_below _ _ M hM).elim (fun ⟨N, hN, h⟩ => let ⟨N', hN', h'⟩ := voting_below _ N hN; (writing_below _ _ N' hN').imp (fun ⟨K, hK, h''⟩ => ⟨K, hK, h.trans (h'.trans h'')⟩) fun ⟨w, hw, h''⟩ => ⟨w, .inl hw, h.trans (h'.trans h'')⟩) fun ⟨w, hw, h⟩ => .inr ⟨w, .inr hw, h⟩)
    have e1 : gives r (s + 1) 1 t m = none := ite_eq_right fun h => h.elim (fun h => h.2 h1) fun h => absurd h.1 (by decide)
    have e2 : gives r (s + 1) 2 t m = (finds t m).map (write m (s + 1) 2) := ite_eq_left (.inr ⟨rfl, h1⟩)
    obtain ⟨k1, k2⟩ := h.check hc hm ht hlt K 2
    rw [e1, e2, hl, Option.toList_none, List.append_nil] at hn ⊢
    refine ⟨⟨hn, P1⟩, .inr ⟨hv.trans h1, h2, (allows_append _ _ _).2 ⟨h3, k1⟩, ?_⟩⟩
    unfold writing at k2 ⊢
    rw [List.foldl_append]
    exact k2

/-- The moments at which a node checks with a vote that it casts. -/
@[expose] noncomputable def casting (m : Moment r) (t : Time) (E : List (Goldilocks.Emission (Fintype.card V) (List (Goldilocks.FG.Att (Fintype.card V))) (Header (Fintype.card V)) (State (Fintype.card V)) (Message (Fintype.card V)))) : List (Moment r) :=
  E.filterMap fun x => match x.msg with
    | .head _ => some { m with ac := AC.receive (params r) x.readPoint t x.msg }
    | _ => none

/-- A node that is up at its vote uses its view. -/
theorem used_eq (hu : v ∈ (run r c W η).up s 5) (b : Chain.Ballot V (Spot r)) : (run r c W η).used b v s = (run r c W η).view b v s := by
  unfold Chain.Run.used
  have e : ∀ X : Chain.Votes V (Spot r), {x ∈ X | v ∈ (run r c W η).up s 5} = X := fun X => Set.ext fun x => ⟨And.left, fun h => ⟨h, hu⟩⟩
  rw [e, e]
  rfl

/-- **A try to vote** carries on. If the node votes, it does so at the moment of the level, which is the last hypothesis. -/
theorem Prog.try (hc : Clean r) (h : Good t m) (ht : (params r).slot t = s + 1) (hlt : t < time r (4 * (s + 1) + 6)) (P : Prog r c W η v s ms w₁ w₂ m) {k : Fin (Fintype.card V)}
    (hE : ∀ x ∈ casting m t (AC.tryHead (params r) m.ac m.fg.toFrame t k).2, Seated c W η x) (hcom : heard ((run r c W η).view (uses r c W η) v s).all ⊆ committee r c W η s)
    (hV : m.ac.voted ≠ ((s + 1 : Nat) : Int) → (AC.tryHead (params r) m.ac m.fg.toFrame t k).1.voted = ((s + 1 : Nat) : Int) → v ∈ (run r c W η).up s 5 ∧ limits r v (4 * s + 5) = m.known.limits (record r) ∧
      EpbsRules.SameVotes Slots.Name.root r.2.key.symm m.fg.toFrame ((run r c W η).view (uses r c W η) v s) (AC.views (params r) m.ac m.fg.toFrame t false) (target r s)) :
    let R := AC.tryHead (params r) m.ac m.fg.toFrame t k
    Prog r c W η v s (ms ++ (casting m t R.2).map (t, ·)) (w₁ ++ (casting m t R.2).filterMap (gives r (s + 1) 1 t)) (w₂ ++ (casting m t R.2).filterMap (gives r (s + 1) 2 t)) { m with ac := R.1 } := by
  intro R
  rcases tries (sp := params r) (A := m.ac) (Φ := m.fg.toFrame) (t := t) k with h1 | ⟨⟨-, hne, -⟩, U, hU, h1⟩
  · have eR : R = (m.ac, []) := h1
    rw [eR]
    change Prog r c W η v s (ms ++ []) (w₁ ++ []) (w₂ ++ []) m
    rwa [List.append_nil, List.append_nil, List.append_nil]
  rw [ht] at hne
  have hv' : (AC.tryHead (params r) m.ac m.fg.toFrame t k).1.voted = ((s + 1 : Nat) : Int) := by
    obtain ⟨q, rfl⟩ := hU
    rcases h1 with ⟨-, h1⟩ | ⟨-, x, d, h1⟩ <;> rw [h1]
    · exact congrArg Int.ofNat ht
    · exact (AC.optimistic_voted ..).trans ((AC.receive_voted ..).trans (congrArg Int.ofNat ht))
  obtain ⟨hu, hlim, hvw⟩ := hV hne hv'
  obtain ⟨P1, P2⟩ := P
  obtain ⟨-, rfl, K⟩ := P2.resolve_right fun h => hne h.1
  have ev : ∀ S, voting r c W η v s S = given (m.known.limits (record r)) (committee r c W η) s ((run r c W η).view (uses r c W η) v s) S := fun S => by
    unfold voting
    rw [used_eq hu, ← hlim]
    rfl
  have K' := h.settle hc ht K hvw hcom hU
  rw [← ev] at K'
  obtain ⟨q, eU⟩ := hU
  have hUv : U.voted = ((s + 1 : Nat) : Int) := by rw [eU]; exact congrArg Int.ofNat ht
  have PU : Prog r c W η v s ms w₁ [] { m with ac := U } := ⟨P1, .inr ⟨hUv, hu, trivial, K'⟩⟩
  rcases h1 with ⟨-, h1⟩ | ⟨-, x, d, h1⟩
  · have eR : R = (U, []) := h1
    rw [eR]
    change Prog r c W η v s (ms ++ []) (w₁ ++ []) [] { m with ac := U }
    rwa [List.append_nil, List.append_nil]
  · have eR : R = _ := h1
    rw [show (AC.tryHead (params r) m.ac m.fg.toFrame t k) = _ from h1] at hE
    rw [eR]
    set y : HeadVote (Fintype.card V) := ⟨k, (params r).slot t, x⟩ with hy
    have hown : OwnVotes (params r) k t m.ac (AC.receive (params r) U t (.head y)) := by
      refine (OwnVotes.same (A' := U) ?_).trans (.own (.inl ⟨y, rfl, rfl, rfl⟩))
      rw [eU]; rfl
    have g := h.votes hown
    have P3 : Prog r c W η v s ms w₁ [] { m with ac := AC.receive (params r) U t (.head y) } := PU.mono rfl rfl subset_rfl le_rfl
    have key := P3.optimistic hc g (hE _ (List.mem_singleton.2 rfl)) ht hlt
    have one : ∀ d, ([({ m with ac := AC.receive (params r) U t (.head y) } : Moment r)].filterMap (gives r (s + 1) d t)) = (gives r (s + 1) d t { m with ac := AC.receive (params r) U t (.head y) }).toList := fun d => by
      cases h : gives r (s + 1) d t { m with ac := AC.receive (params r) U t (.head y) } <;> simp [h]
    change Prog r c W η v s (ms ++ [(t, ({ m with ac := AC.receive (params r) U t (.head y) } : Moment r))]) (w₁ ++ [({ m with ac := AC.receive (params r) U t (.head y) } : Moment r)].filterMap (gives r (s + 1) 1 t)) ([] ++ [({ m with ac := AC.receive (params r) U t (.head y) } : Moment r)].filterMap (gives r (s + 1) 2 t)) _
    rw [one, one]
    exact key

end Consensus.Layers.Slots.EpbsRun
end
