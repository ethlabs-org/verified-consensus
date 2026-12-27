module
public import ConsensusLeanTest.Layers.Slots.EpbsKeepLocks
import ConsensusLeanTest.Layers.Combined.TodayLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Lemmas.Tactic.Linarith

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

/-- **How far a node is** with slot `s + 1`. -/
@[expose] def Prog (v : V) (s : Nat) (w₁ w₂ : List (Write V (Spot r))) (m : Moment r) : Prop :=
  Allowed r c W η s (first r c W η v s) w₁ ∧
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

variable {c W η : Time} {t : Time} {m m' : Moment r} {s : Nat} {v : V} {w₁ w₂ : List (Write V (Spot r))}

/-- It is about the locks, the last vote, the blocks and the root. A node learns more blocks, and its root climbs. -/
theorem Prog.mono (P : Prog r c W η v s w₁ w₂ m) (h1 : m'.ac.locks = m.ac.locks) (h2 : m'.ac.voted = m.ac.voted) (h3 : m.fg.tree ⊆ m'.fg.tree) (h4 : m.root ≤ m'.root) : Prog r c W η v s w₁ w₂ m' := by
  have keep : ∀ {S}, Tracks m s S → Tracks m' s S := fun K => ⟨h1 ▸ K.1.mono (fun a ⟨A, hA, e⟩ => ⟨A, h3 hA, e⟩) h4, K.2⟩
  refine ⟨P.1, ?_⟩
  rw [h2]
  exact P.2.imp (fun h => ⟨h.1, h.2.1, keep h.2.2⟩) fun h => ⟨h.1, h.2.1, h.2.2.1, keep h.2.2.2⟩

/-- **A check** carries on. -/
theorem Prog.optimistic (hc : Clean r) (h : Good t m) (hm : Seated c W η m) (ht : (params r).slot t = s + 1) (hlt : t < time r (4 * (s + 1) + 6)) (P : Prog r c W η v s w₁ w₂ m) :
    Prog r c W η v s (w₁ ++ (gives r (s + 1) 1 t m).toList) (w₂ ++ (gives r (s + 1) 2 t m).toList) { m with ac := AC.optimistic (params r) m.ac m.fg.toFrame t } := by
  obtain ⟨P1, P2⟩ := P
  have hv : (AC.optimistic (params r) m.ac m.fg.toFrame t).voted = m.ac.voted := AC.optimistic_voted ..
  have hl : ∀ d, ((finds t m).map (write m (s + 1) d)).toList = (finds t m).toList.map (write m (s + 1) d) := fun d => by cases finds t m <;> rfl
  rcases P2 with ⟨h1, rfl, K⟩ | ⟨h1, h2, h3, K⟩
  · have e1 : gives r (s + 1) 1 t m = (finds t m).map (write m (s + 1) 1) := ite_eq_left (.inl ⟨rfl, h1⟩)
    have e2 : gives r (s + 1) 2 t m = none := ite_eq_right fun h => h.elim (fun h => absurd h.1 (by decide)) fun h => h1 h.2
    obtain ⟨k1, k2⟩ := h.check hc hm ht hlt K 1
    rw [e1, e2, hl]
    refine ⟨(allows_append _ _ _).2 ⟨P1, k1⟩, .inl ⟨hv ▸ h1, rfl, ?_⟩⟩
    unfold writing
    rw [List.foldl_append]
    exact k2
  · have e1 : gives r (s + 1) 1 t m = none := ite_eq_right fun h => h.elim (fun h => h.2 h1) fun h => absurd h.1 (by decide)
    have e2 : gives r (s + 1) 2 t m = (finds t m).map (write m (s + 1) 2) := ite_eq_left (.inr ⟨rfl, h1⟩)
    obtain ⟨k1, k2⟩ := h.check hc hm ht hlt K 2
    rw [e1, e2, hl, Option.toList_none, List.append_nil]
    refine ⟨P1, .inr ⟨hv.trans h1, h2, (allows_append _ _ _).2 ⟨h3, k1⟩, ?_⟩⟩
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
theorem Prog.try (hc : Clean r) (h : Good t m) (ht : (params r).slot t = s + 1) (hlt : t < time r (4 * (s + 1) + 6)) (P : Prog r c W η v s w₁ w₂ m) {k : Fin (Fintype.card V)}
    (hE : ∀ x ∈ casting m t (AC.tryHead (params r) m.ac m.fg.toFrame t k).2, Seated c W η x) (hcom : heard ((run r c W η).view (uses r c W η) v s).all ⊆ committee r c W η s)
    (hV : m.ac.voted ≠ ((s + 1 : Nat) : Int) → (AC.tryHead (params r) m.ac m.fg.toFrame t k).1.voted = ((s + 1 : Nat) : Int) → v ∈ (run r c W η).up s 5 ∧ limits r v (4 * s + 5) = m.known.limits (record r) ∧
      EpbsRules.SameVotes Slots.Name.root r.2.key.symm m.fg.toFrame ((run r c W η).view (uses r c W η) v s) (AC.views (params r) m.ac m.fg.toFrame t false) (target r s)) :
    let R := AC.tryHead (params r) m.ac m.fg.toFrame t k
    Prog r c W η v s (w₁ ++ (casting m t R.2).filterMap (gives r (s + 1) 1 t)) (w₂ ++ (casting m t R.2).filterMap (gives r (s + 1) 2 t)) { m with ac := R.1 } := by
  intro R
  rcases tries (sp := params r) (A := m.ac) (Φ := m.fg.toFrame) (t := t) k with h1 | ⟨⟨-, hne, -⟩, U, hU, h1⟩
  · have eR : R = (m.ac, []) := h1
    rw [eR]
    change Prog r c W η v s (w₁ ++ []) (w₂ ++ []) m
    rwa [List.append_nil, List.append_nil]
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
  have PU : Prog r c W η v s w₁ [] { m with ac := U } := ⟨P1, .inr ⟨hUv, hu, trivial, K'⟩⟩
  rcases h1 with ⟨-, h1⟩ | ⟨-, x, d, h1⟩
  · have eR : R = (U, []) := h1
    rw [eR]
    change Prog r c W η v s (w₁ ++ []) [] { m with ac := U }
    rwa [List.append_nil]
  · have eR : R = _ := h1
    rw [show (AC.tryHead (params r) m.ac m.fg.toFrame t k) = _ from h1] at hE
    rw [eR]
    set y : HeadVote (Fintype.card V) := ⟨k, (params r).slot t, x⟩ with hy
    have hown : OwnVotes (params r) k t m.ac (AC.receive (params r) U t (.head y)) := by
      refine (OwnVotes.same (A' := U) ?_).trans (.own (.inl ⟨y, rfl, rfl, rfl⟩))
      rw [eU]; rfl
    have g := h.votes hown
    have P3 : Prog r c W η v s w₁ [] { m with ac := AC.receive (params r) U t (.head y) } := PU.mono rfl rfl subset_rfl le_rfl
    have key := P3.optimistic hc g (hE _ (List.mem_singleton.2 rfl)) ht hlt
    have one : ∀ d, ([({ m with ac := AC.receive (params r) U t (.head y) } : Moment r)].filterMap (gives r (s + 1) d t)) = (gives r (s + 1) d t { m with ac := AC.receive (params r) U t (.head y) }).toList := fun d => by
      cases h : gives r (s + 1) d t { m with ac := AC.receive (params r) U t (.head y) } <;> simp [h]
    change Prog r c W η v s (w₁ ++ [({ m with ac := AC.receive (params r) U t (.head y) } : Moment r)].filterMap (gives r (s + 1) 1 t)) ([] ++ [({ m with ac := AC.receive (params r) U t (.head y) } : Moment r)].filterMap (gives r (s + 1) 2 t)) _
    rw [one, one]
    exact key

end Consensus.Layers.Slots.EpbsRun
end
