module
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.AC.CommitteeRun
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Core.Counting

public section

/-! # Goldilocks AC: committee count steps and the full committee

The count steps of the committee-native AC step lemmas and their reductions at the full committee.

The committee is `K : CommitteeDict sp.n`, bound by (i) `K.BindsSel rho voteRole` at the engine
and (ii) `∀ s, (K.committee s).ncard = sp.committeeSize`. Thresholds are in
`N = sp.committeeSize`; fault premises are over `ncard` of `K.committee s`.

* Count steps over `C = K.committee s` with `hN : C.ncard = N` (binding (ii)), each the
  protocol-generic count of `ProtocolBlocks.AC`: `cs2_of_cs`, `not_update_update`,
  `not_update_optimistic`, `quorums_meet`, `cover_count`, `next_transfer_counts`,
  `inter_nonempty_of_half_quorum`.
* Reductions at `K = CommitteeDict.full n` with `committeeSize = n`: `committee_full`,
  `mem_full`, `ncard_full`, `size_binding_full`, `ncard_inter_full`,
  `mul_ncard_inter_full_lt_iff`, `ncard_inter_full_lt_iff`; P, T and CS at the full committee
  (`CommitteeP.full`, `CommitteeT.full`, `CommitteePAt.full`, `CommitteeTAt.full`,
  `faultBoundK_full_iff`); the half fault bound at the full committee from the population one
  (`cs2_full`). -/

namespace Consensus.Goldilocks.AC

section Counts

variable {V : Type*}

/-! ## The committee half bound -/

/-- The committee sleepy count CS gives the committee half bound CS2. -/
theorem cs2_of_cs [Finite V] (C : Set V) {H J : Set V} (hJ : J ⊆ H)
    (hCS : (C ∩ Hᶜ).ncard < (C ∩ J).ncard) : 2 * (C ∩ Hᶜ).ncard < C.ncard :=
  ProtocolBlocks.AC.cs2_of_cs C hJ hCS

/-! ## `fastLock_same_slotU` -/

/-- **Two updates.** The voters `W` of the slot-`s` pool are committee members. -/
theorem not_update_update [Finite V] (C : Set V) {N : Nat} {S S' W : Set V}
    (hN : C.ncard = N) (hW : W ⊆ C) (hn' : N ≤ 2 * S'.ncard) (hmaj : W.ncard < 2 * S.ncard)
    (hsum : S'.ncard + S.ncard ≤ W.ncard) : False :=
  ProtocolBlocks.AC.not_update_update C hN hW hn' hmaj hsum

/-- **An update and an optimistic confirmation.** Half and three quarters of the committee do not
fit disjointly among committee voters; CS2 excludes the empty committee. -/
theorem not_update_optimistic [Finite V] (C : Set V) {N : Nat} {F S T W : Set V}
    (hN : C.ncard = N) (hW : W ⊆ C) (h2 : 2 * (C ∩ F).ncard < C.ncard)
    (hn : N ≤ 2 * S.ncard) (h34 : 3 * N ≤ 4 * T.ncard) (hsum : T.ncard + S.ncard ≤ W.ncard) :
    False :=
  ProtocolBlocks.AC.not_update_optimistic C hN hW h2 hn h34 hsum

/-- **Two optimistic quorums** of committee members share a non-faulty member. -/
theorem quorums_meet [Finite V] (C : Set V) {N : Nat} {F O₁ O₂ : Set V} (hN : C.ncard = N)
    (h₁ : O₁ ⊆ C) (h₂ : O₂ ⊆ C) (h3₁ : 3 * N ≤ 4 * O₁.ncard) (h3₂ : 3 * N ≤ 4 * O₂.ncard)
    (h2 : 2 * (C ∩ F).ncard < C.ncard) : ∃ u, u ∈ O₁ ∩ O₂ ∧ u ∉ F :=
  ProtocolBlocks.AC.quorums_meet C hN h₁ h₂ h3₁ h3₂ h2

/-! ## `Nodes`, `CarryPrefix` -/

/-- **The optimistic cover count** (`optimistic_transfer_storedU`):
the equivocators and the voters outside a three-quarter quorum `SX` are fewer than `SX`. -/
theorem cover_count [Finite V] (C : Set V) {N : Nat} {F E W SX : Set V} (hN : C.ncard = N)
    (hSX : SX ⊆ C) (hW : W ⊆ C) (hE : E ⊆ C ∩ F) (h34 : 3 * N ≤ 4 * SX.ncard)
    (h2 : 2 * (C ∩ F).ncard < C.ncard) : E.ncard + (W \ SX).ncard < SX.ncard :=
  ProtocolBlocks.AC.cover_count C hN hSX hW hE h34 h2

/-- **`next_transfer_of_carryU`.** CS gives CS2, and with half of the committee size voting
honestly the honest voters `SX` and the faulty members are fewer than twice `SX`. -/
theorem next_transfer_counts [Finite V] (C : Set V) {N : Nat} {H J SX : Set V}
    (hN : C.ncard = N) (hJ : J ⊆ H) (hCS : (C ∩ Hᶜ).ncard < (C ∩ J).ncard)
    (hhalf : N ≤ 2 * SX.ncard) :
    2 * (C ∩ Hᶜ).ncard < C.ncard ∧ (SX ∪ (C ∩ Hᶜ)).ncard < 2 * SX.ncard :=
  ProtocolBlocks.AC.next_transfer_counts C hN hJ hCS hhalf

/-- **`first_transfer_stored_of_poolU` (`hint`).** Half and three quarters of the committee size,
both of committee members, overlap; CS2 excludes the empty committee. -/
theorem inter_nonempty_of_half_quorum [Finite V] (C : Set V) {N : Nat} {F S O : Set V}
    (hN : C.ncard = N) (hS : S ⊆ C) (hO : O ⊆ C) (h2 : 2 * (C ∩ F).ncard < C.ncard)
    (hhalf : N ≤ 2 * S.ncard) (h34 : 3 * N ≤ 4 * O.ncard) : (S ∩ O).Nonempty :=
  ProtocolBlocks.AC.inter_nonempty_of_half_quorum C hN hS hO h2 hhalf h34

end Counts

/-! ## Reductions at the full committee, `committeeSize = n` -/

section Full

/-- Every slot of the full dictionary is the whole validator set. -/
theorem committee_full (n s : Nat) : (CommitteeDict.full n).committee s = Set.univ := rfl

/-- P and T membership at `K = full` holds for every signer. -/
theorem mem_full {n : Nat} (s : Nat) (u : Fin n) : u ∈ (CommitteeDict.full n).committee s :=
  Set.mem_univ u

/-- The full committee has `n` members. -/
theorem ncard_full (n s : Nat) : ((CommitteeDict.full n).committee s).ncard = n := by
  rw [committee_full, Set.ncard_univ, Nat.card_fin]

/-- **Binding (ii) at `K = full`** with `committeeSize = n`. -/
theorem size_binding_full {n N : Nat} (hN : N = n) (s : Nat) :
    ((CommitteeDict.full n).committee s).ncard = N := by
  rw [ncard_full]
  exact hN.symm

/-- A count restricted to the full committee is the population count. -/
theorem ncard_inter_full {n : Nat} (s : Nat) (F : Set (Fin n)) :
    ((CommitteeDict.full n).committee s ∩ F).ncard = F.ncard := by
  rw [committee_full, Set.univ_inter]

/-- **CS2 (`k = 2`) and the third bound (`k = 3`) at `K = full`** are the stock `k f < n`. -/
theorem mul_ncard_inter_full_lt_iff {n : Nat} (k s : Nat) (F : Set (Fin n)) :
    k * ((CommitteeDict.full n).committee s ∩ F).ncard <
      ((CommitteeDict.full n).committee s).ncard ↔ k * F.ncard < n := by
  rw [ncard_inter_full, ncard_full]

/-- **CS at `K = full`** is the stock comparison; with `J` the honest awake joined validators
at `t` it is `FaultBound tr H t`. -/
theorem ncard_inter_full_lt_iff {n : Nat} (s : Nat) (F J : Set (Fin n)) :
    ((CommitteeDict.full n).committee s ∩ F).ncard <
      ((CommitteeDict.full n).committee s ∩ J).ncard ↔ F.ncard < J.ncard := by
  rw [ncard_inter_full, ncard_inter_full]

variable {FGP : Type} {sp : ACParams}

/-- **P at `K = full`.** -/
theorem CommitteeP.full {tr : GTrace sp FGP} {H : Set (Fin sp.n)} :
    CommitteeP (CommitteeDict.full sp.n) tr H :=
  ⟨fun _ _ _ s _ _ => mem_full s _, fun _ _ _ _ _ _ s _ _ => mem_full s _⟩

/-- **T at `K = full`.** -/
theorem CommitteeT.full {tr : GTrace sp FGP} {H : Set (Fin sp.n)} :
    CommitteeT (CommitteeDict.full sp.n) tr H :=
  fun _ _ _ _ _ _ _ v _ => mem_full v.slot _

/-- P under growing faults holds at `K = full`. -/
theorem CommitteePAt.full {tr : GTrace sp FGP} {H : Time → Set (Fin sp.n)} :
    CommitteePAt (CommitteeDict.full sp.n) tr H :=
  ⟨fun _ _ _ _ _ s _ _ => mem_full s _, fun _ _ _ _ _ _ s _ _ => mem_full s _⟩

/-- **CS at `K = full`** is `FaultBound`. -/
theorem faultBoundK_full_iff {tr : GTrace sp FGP} {H : Set (Fin sp.n)} (s : Nat) (t : Time) :
    FaultBoundK (CommitteeDict.full sp.n) s tr H t ↔ FaultBound tr H t :=
  ncard_inter_full_lt_iff s _ _

/-- **CS2 at `K = full`** from the population half bound, with `committeeSize = n`. -/
theorem cs2_full (hc : sp.committeeSize = sp.n) {F : Set (Fin sp.n)} (hf : 2 * F.ncard < sp.n)
    {s : Nat} : 2 * ((CommitteeDict.full sp.n).committee s ∩ F).ncard < sp.committeeSize := by
  rw [ncard_inter_full, hc]
  exact hf

end Full

end Consensus.Goldilocks.AC

end
