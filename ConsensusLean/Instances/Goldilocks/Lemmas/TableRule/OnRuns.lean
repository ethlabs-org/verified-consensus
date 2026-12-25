module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Agree
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Held
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignedRows
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.FinalAgree
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.Honest
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Chain.Transition

public section

/-! # The healthy quorum facts of a policy, from tables charged in use

`TablesBelow`: when a block is first accepted by an honest node, the validators faulty then hold
less than a third of the weight of every table that tests it. A table is charged at no other time:
not when a node that was offline accepts the same block later, and not after its last block. This
gives

* `honestPass_inUse`: the validators honest at that moment are a quorum for the block, and so
  `HonestPass` for proposals;
* `faultyFail_of_tablesShort`: `FaultyFail`, from the sleepy bound at the same moments;
* `certsAgree_inUse`: `CertsAgree`, as the healthy proofs use it;
* `final_agree_inUse`: honest nodes agree on what is final, cut by cut. -/

namespace Consensus.Goldilocks.TableRule
open FG ProtocolBlocks Consensus.Goldilocks.Store

variable {M : Mechanism} {P : Params} {A : NodeAC P} {tr : RunTrace A}
  {H : Time → Set (Fin P.n)} {b : Time}

open Classical in
/-- The tables that test a block charge the faults of its first honest acceptance. -/
def TablesBelow (M : Mechanism) (tr : RunTrace A) (H : Time → Set (Fin P.n)) (b : Time) : Prop :=
  ∀ y k X Y, tr.FirstAcceptAt H y k X → tr.time k ≤ b → Y ∈ (tr.state y k).fg.tree →
    X.parent = some Y.root →
      ∀ T ∈ M.tables P.fg ((tr.state y k).fg.σ Y.root).chain,
        Valset.Below (Valset.weightsOf P.n T)
          (Finset.univ.filter (· ∉ H (tr.time k))) (1 / 3)

open Classical in
/-- `TablesBelow` at the first acceptances of the cuts in `G`. -/
def TablesBelowAt (M : Mechanism) (tr : RunTrace A) (H : Time → Set (Fin P.n)) (G : Nat → Prop) :
    Prop :=
  ∀ y k X Y, tr.FirstAcceptAt H y k X → G k → Y ∈ (tr.state y k).fg.tree →
    X.parent = some Y.root →
      ∀ T ∈ M.tables P.fg ((tr.state y k).fg.σ Y.root).chain,
        Valset.Below (Valset.weightsOf P.n T)
          (Finset.univ.filter (· ∉ H (tr.time k))) (1 / 3)

theorem tablesBelow_iff : TablesBelow M tr H b ↔ TablesBelowAt M tr H (tr.time · ≤ b) := Iff.rfl

open Classical in
theorem tablesBelowAt_iff {G : Nat → Prop} : TablesBelowAt M tr H G ↔
    ∀ y k X Y, tr.FirstAcceptAt H y k X → G k → Y ∈ (tr.state y k).fg.tree →
      X.parent = some Y.root →
      ∀ T ∈ M.tables P.fg ((tr.state y k).fg.σ Y.root).chain,
        Valset.Below (Valset.weightsOf P.n T)
          (Finset.univ.filter (· ∉ H (tr.time k))) (1 / 3) := Iff.rfl

variable {U : Set A.Blk} {G : Nat → Prop}

/-- The FG state of a node honest at `t` is reachable. -/
theorem held_reachable (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG)
    (hst : tr.StoresFG H) {y : Fin P.n} {k : Nat} {u : Time} (hu : 0 ≤ u)
    (hk : ∀ q < k, tr.time q ≤ u) (hy : y ∈ H u) :
    (tr.state y k).fg.Reachable A.genesisPayload := by
  rw [← RunTrace.storesFG_iff.1 hst y k u hu hk hy]
  have h := Store.store_reachable_of_exec (hr.exec_upTo hu) hy k
  rwa [FGTrace.store, Trace.upTo_state tr.projFG y hk] at h

/-- What an honest node holds is in the blocks of the run. -/
theorem held_tree_subset (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG)
    (hst : tr.StoresFG H) {y : Fin P.n} {k : Nat} {u : Time} (hu : 0 ≤ u)
    (hk : ∀ q < k, tr.time q ≤ u) (hy : y ∈ H u) : (tr.state y k).fg.tree ⊆ U := by
  rw [← RunTrace.storesFG_iff.1 hst y k u hu hk hy]
  exact hr.tree_subset y k u hu hk hy

open Classical in
/-- **Healthy**: the validators honest when a block is first accepted are a quorum for it. -/
theorem honestPass_inUse (hM : M.Forward) (hQ : P.fg.quorum = M.quorum P.fg)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    (h : TablesBelow M tr H b) {y : Fin P.n} {k : Nat} {X Y : A.Blk} (hX : tr.FirstAcceptAt H y k X)
    (hk : tr.time k ≤ b) (hY : Y ∈ (tr.state y k).fg.tree) (hp : X.parent = some Y.root) :
    P.quorum.On (((tr.state y k).fg.σ Y.root).chain ++ [X.fgView])
      (Finset.univ.filter (· ∈ H (tr.time k))) := by
  have hle : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => hr.time_mono hq.le
  have sub : (Finset.univ \ Finset.univ.filter (· ∉ H (tr.time k)) : Finset (Fin P.n)) ⊆
      Finset.univ.filter (· ∈ H (tr.time k)) := fun v hv => by simpa using hv
  obtain ⟨p, hrun, -⟩ := held_run hQ (held_reachable hr hst (hr.time_nonneg k) hle
    hX.1) hY
  have := honest_pass X.fgView (tables_ne_nil hM (by rw [hrun]; exact Option.some_ne_none _))
    (h y k X Y hX hk hY hp)
  change P.fg.quorum.On _ _
  rw [hQ]
  exact (M.quorum P.fg).on_mono sub this

/-- **`HonestPass`**: an honest proposer is the first honest node to accept its block. -/
theorem honestPass_of_tablesBelow (hM : M.Forward) (hQ : P.fg.quorum = M.quorum P.fg)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    (own : ∀ y k X, y ∈ H (tr.time k) → tr.ProposesAt y k X → tr.FirstAcceptAt H y k X)
    (h : TablesBelow M tr H b) : HonestPass tr H b := fun y k X _ hy hk hX hY hp =>
  honestPass_inUse hM hQ hr hst h (own y k X hy hX) hk hY hp

open Classical in
/-- **Sleepy and outage**: when a block is first accepted by an honest node, the validators faulty
then are short of two thirds in one of the tables that test it, or that table has no weight. -/
def TablesShort (M : Mechanism) (tr : RunTrace A) (H : Time → Set (Fin P.n)) (b : Time) : Prop :=
  ∀ y k X Y, tr.FirstAcceptAt H y k X → tr.time k ≤ b → Y ∈ (tr.state y k).fg.tree →
    X.parent = some Y.root →
      M.tables P.fg ((tr.state y k).fg.σ Y.root).chain = [] ∨
      ∃ T ∈ M.tables P.fg ((tr.state y k).fg.σ Y.root).chain,
        total (Valset.weightsOf P.n T) = 0 ∨
        3 * mass (Valset.weightsOf P.n T) (Finset.univ.filter (· ∉ H (tr.time k))) <
          2 * total (Valset.weightsOf P.n T)

open Classical in
theorem tablesShort_iff : TablesShort M tr H b ↔
    ∀ y k X Y, tr.FirstAcceptAt H y k X → tr.time k ≤ b → Y ∈ (tr.state y k).fg.tree →
      X.parent = some Y.root →
      M.tables P.fg ((tr.state y k).fg.σ Y.root).chain = [] ∨
      ∃ T ∈ M.tables P.fg ((tr.state y k).fg.σ Y.root).chain,
        total (Valset.weightsOf P.n T) = 0 ∨
          3 * mass (Valset.weightsOf P.n T) (Finset.univ.filter (· ∉ H (tr.time k))) <
            2 * total (Valset.weightsOf P.n T) := Iff.rfl

/-- **`FaultyFail`**: the validators faulty at a first acceptance are no quorum for the block. -/
theorem faultyFail_of_tablesShort (hQ : P.fg.quorum = M.quorum P.fg) (h : TablesShort M tr H b) :
    FaultyFail tr H b := by
  intro y k X Y hX hk hY hp hF
  change P.fg.quorum.On _ _ at hF
  rw [hQ] at hF
  exact faulty_fail _ (h y k X Y hX hk hY hp) hF

/-- Cut `m` is a first honest acceptance of a block with the chain `c`, and shows its rows. -/
private def Acc (tr : RunTrace A) (H : Time → Set (Fin P.n)) (G : Nat → Prop)
    (c : List (FGBlock P.n)) (m : Nat) : Prop :=
  G m ∧ (∃ d D z X Y, c = d ++ [D] ∧ FirstTest tr H d D z m X Y) ∧
    ∀ a ∈ P.fg.chainAtts c, a.val ∈ H (tr.time m) →
      ∃ j < m, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j)

open Classical in
/-- The validators faulty when a block with the chain `c` was first accepted. -/
private noncomputable def faultsAt (tr : RunTrace A) (H : Time → Set (Fin P.n)) (G : Nat → Prop)
    (c : List (FGBlock P.n)) : Finset (Fin P.n) :=
  if h : ∃ m, Acc tr H G c m then Finset.univ.filter (· ∉ H (tr.time h.choose)) else ∅

private theorem faultsAt_eq {c : List (FGBlock P.n)} (h : ∃ m, Acc tr H G c m) :
    ∃ m, Acc tr H G c m ∧ ∀ v, v ∈ faultsAt tr H G c ↔ v ∉ H (tr.time m) := by
  refine ⟨h.choose, h.choose_spec, fun v => ?_⟩
  unfold faultsAt
  rw [dite_eq_left h]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem faultsAt_none {c : List (FGBlock P.n)} (h : ¬ ∃ m, Acc tr H G c m) :
    faultsAt tr H G c = ∅ := by
  unfold faultsAt
  exact dite_eq_right h

private theorem faultsAt_total (anti : Antitone H) (c d : List (FGBlock P.n)) :
    faultsAt tr H G c ⊆ faultsAt tr H G d ∨ faultsAt tr H G d ⊆ faultsAt tr H G c := by
  by_cases h1 : ∃ m, Acc tr H G c m
  · by_cases h2 : ∃ m, Acc tr H G d m
    · obtain ⟨m, -, e1⟩ := faultsAt_eq h1
      obtain ⟨l, -, e2⟩ := faultsAt_eq h2
      rcases le_total (tr.time m) (tr.time l) with hle | hle
      · exact Or.inl fun v hv => (e2 v).2 fun h => (e1 v).1 hv (anti hle h)
      · exact Or.inr fun v hv => (e1 v).2 fun h => (e2 v).1 hv (anti hle h)
    · exact Or.inr (by rw [faultsAt_none h2]; exact Finset.empty_subset _)
  · exact Or.inl (by rw [faultsAt_none h1]; exact Finset.empty_subset _)

private theorem inUse (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG)
    (hst : tr.StoresFG H) (h : TablesBelowAt M tr H G) {y z : Fin P.n} {i k : Nat} {X Z : A.Blk}
    {t u : Time} (ht : 0 ≤ t) (hi : ∀ q < i, tr.time q ≤ t) (gi : ∀ q < i, G q) (hy : y ∈ H t)
    (hu : 0 ≤ u) (hk : ∀ q < k, tr.time q ≤ u) (gk : ∀ q < k, G q) (hz : z ∈ H u)
    (hX : X ∈ (tr.state y i).fg.tree) (hZ : Z ∈ (tr.state z k).fg.tree) :
    InUse M P.fg ((tr.state y i).fg.σ X.root).chain ((tr.state z k).fg.σ Z.root).chain
      (faultsAt tr H G) (faultsAt tr H G) := by
  classical
  have acc : ∀ {y : Fin P.n} {i : Nat} {X : A.Blk} {t : Time}, 0 ≤ t →
      (∀ q < i, tr.time q ≤ t) → (∀ q < i, G q) → y ∈ H t → X ∈ (tr.state y i).fg.tree →
      ∀ {c B}, c ++ [B] <+: ((tr.state y i).fg.σ X.root).chain →
        ∃ m, Acc tr H G (c ++ [B]) m := by
    intro y i X t ht hi gi hy hX c B hc
    obtain ⟨z, m, X', Y, hm, hT, hrow⟩ := first_test hr hst ht hi hy hX hc
    exact ⟨m, gi m hm, ⟨c, B, z, X', Y, rfl, hT⟩, hrow⟩
  have charge : ∀ {y : Fin P.n} {i : Nat} {X : A.Blk} {t : Time}, 0 ≤ t →
      (∀ q < i, tr.time q ≤ t) → (∀ q < i, G q) → y ∈ H t → X ∈ (tr.state y i).fg.tree →
      ∀ c B, c ++ [B] <+: ((tr.state y i).fg.σ X.root).chain →
        ∀ T ∈ M.tables P.fg c,
          Valset.Below (Valset.weightsOf P.n T) (faultsAt tr H G (c ++ [B])) (1 / 3) := by
    intro y i X t ht hi gi hy hX c B hc T hT
    obtain ⟨m, ⟨hm, ⟨d, D, z, X', Y, hcd, hF⟩, -⟩, hf⟩ := faultsAt_eq (acc ht hi gi hy hX hc)
    obtain ⟨rfl, hD⟩ := List.append_inj' hcd rfl
    have := h z m X' Y hF.first hm hF.parent_mem hF.parent T
      (hF.chain.symm ▸ hT)
    have he : faultsAt tr H G (c ++ [B]) = Finset.univ.filter (· ∉ H (tr.time m)) := by
      ext v
      exact (hf v).trans ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩,
        fun h => (Finset.mem_filter.1 h).2⟩
    exact he ▸ this
  refine ⟨charge ht hi gi hy hX, charge hu hk gk hz hZ, fun c d _ _ =>
    faultsAt_total hr.antitone c d, fun c d hc hd a ha e he hs => ?_⟩
  have acc' : ∀ {y : Fin P.n} {i : Nat} {X : A.Blk} {t : Time}, 0 ≤ t →
      (∀ q < i, tr.time q ≤ t) → (∀ q < i, G q) → y ∈ H t → X ∈ (tr.state y i).fg.tree →
      ∀ {c a}, c <+: ((tr.state y i).fg.σ X.root).chain → a ∈ c.flatMap (·.atts) →
        ∃ m, Acc tr H G c m := by
    intro y i X t ht hi gi hy hX c a hc ha
    obtain ⟨c, B, rfl⟩ := List.eq_nil_or_concat c |>.resolve_left (by rintro rfl; simp at ha)
    rw [List.concat_eq_append] at hc ⊢
    exact acc ht hi gi hy hX hc
  obtain ⟨m, hm, e1⟩ := faultsAt_eq (acc' ht hi gi hy hX hc ha)
  obtain ⟨l, hl, e2⟩ := faultsAt_eq (acc' hu hk gk hz hZ hd he)
  by_contra hn
  have n1 : a.val ∈ H (tr.time m) := by
    by_contra h; exact hn (Finset.mem_union_left _ ((e1 _).2 h))
  have n2 : a.val ∈ H (tr.time l) := by
    by_contra h; exact hn (Finset.mem_union_right _ ((e2 _).2 h))
  obtain ⟨p, hp, ⟨s, sp⟩, -⟩ := hm.2.2 a ha n1
  obtain ⟨q, hq, ⟨s', sq⟩, -⟩ := hl.2.2 e he (hs.1 ▸ n2)
  rw [← hs.1] at sq
  refine hr.non_framing ⟨s, Compose.projFG_callAt.2 sp⟩ ⟨s', Compose.projFG_callAt.2 sq⟩ ?_ hs
  have hp' := hr.time_mono hp.le
  have hq' := hr.time_mono hq.le
  rcases le_total (tr.time m) (tr.time l) with hle | hle
  · exact hr.antitone (max_le (hp'.trans hle) hq') n2
  · exact hr.antitone (max_le hp' (hq'.trans hle)) n1

/-- **Two held chains agree**, if the tables were below the bound at every cut before both. -/
theorem held_agree (hM : M.HandsOver) (hQ : P.fg.quorum = M.quorum P.fg)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    (h : TablesBelowAt M tr H G) {y z : Fin P.n} {i k : Nat} {X Z : A.Blk}
    {t u : Time} (ht : 0 ≤ t) (hi : ∀ q < i, tr.time q ≤ t) (gi : ∀ q < i, G q) (hy : y ∈ H t)
    (hu : 0 ≤ u) (hk : ∀ q < k, tr.time q ≤ u) (gk : ∀ q < k, G q) (hz : z ∈ H u)
    (hX : X ∈ (tr.state y i).fg.tree) (hZ : Z ∈ (tr.state z k).fg.tree)
    {c d : List (FGBlock P.n)} {B D : FGBlock P.n} {j x x' : Nat} {S T : Finset (Fin P.n)}
    (hc : c ++ [B] <+: ((tr.state y i).fg.σ X.root).chain)
    (hd : d ++ [D] <+: ((tr.state z k).fg.σ Z.root).chain) :
    (P.fg.FinalizesBy c B j x S → P.fg.LeavesBy d D j x' T → x = x') ∧
      (P.fg.JustifiesBy c B j x S → P.fg.JustifiesBy d D j x' T → x = x') := by
  have h1 := held_unforked (held_reachable hr hst ht hi hy) (held_reachable hr hst hu hk hz)
    hr.coherent.1 (held_tree_subset hr hst ht hi hy) (held_tree_subset hr hst hu hk hz) hX hZ
  have h2 := inUse (M := M) hr hst h ht hi gi hy hu hk gk hz hX hZ
  -- the node counts with the rule of the policy
  have key : ∀ Q, Q = M.quorum P.fg →
      (({ P.fg with quorum := Q } : FGParams).FinalizesBy c B j x S →
        ({ P.fg with quorum := Q } : FGParams).LeavesBy d D j x' T → x = x') ∧
      (({ P.fg with quorum := Q } : FGParams).JustifiesBy c B j x S →
        ({ P.fg with quorum := Q } : FGParams).JustifiesBy d D j x' T → x = x') := by
    rintro _ rfl
    exact ⟨final_agrees_inUse hM P.fg h1 h2 hc hd, justified_agrees_inUse hM P.fg h1 h2 hc hd⟩
  exact key _ hQ

/-- **Healthy**: the certificates of one height that honest nodes hold name one block. -/
theorem certsAgree_inUse (hM : M.HandsOver) (hQ : P.fg.quorum = M.quorum P.fg)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    (h : TablesBelow M tr H b) : CertsAgree tr H b := by
  have h' : TablesBelowAt M tr H (tr.time · ≤ b) := h
  constructor
  · rintro y i X z k Z c B d D j x x' S T ⟨t, ht, htb, hi, hy, hX⟩ ⟨u, hu, hub, hk, hz, hZ⟩ hc hd
    exact (held_agree hM hQ hr hst h' ht hi (fun q hq => (hi q hq).trans htb) hy hu hk
      (fun q hq => (hk q hq).trans hub) hz hX hZ hc hd).1
  · rintro y i X z k Z c B d D j x x' S T ⟨t, ht, htb, hi, hy, hX⟩ ⟨u, hu, hub, hk, hz, hZ⟩ hc hd
    exact (held_agree hM hQ hr hst h' ht hi (fun q hq => (hi q hq).trans htb) hy hu hk
      (fun q hq => (hk q hq).trans hub) hz hX hZ hc hd).2

/-- **Honest nodes agree on what is final** at the cuts up to `n`, if the tables were below the
bound at every cut before `n`. -/
theorem final_agree_inUse (hM : M.HandsOver) (hQ : P.fg.quorum = M.quorum P.fg)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H) {n : Nat}
    (h : TablesBelowAt M tr H (· < n)) {y z : Fin P.n} {i k : Nat} (hin : i ≤ n) (hkn : k ≤ n)
    {t u : Time} (ht : 0 ≤ t) (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    (hu : 0 ≤ u) (hk : ∀ q < k, tr.time q ≤ u) (hz : z ∈ H u) :
    Consensus.Compatible ((tr.state y i).fg.σ (tr.state y i).fg.F.root).chain
      ((tr.state z k).fg.σ (tr.state z k).fg.F.root).chain := by
  have gi : ∀ q < i, q < n := fun q hq => hq.trans_le hin
  have gk : ∀ q < k, q < n := fun q hq => hq.trans_le hkn
  exact final_compatible_of hr.coherent (held_reachable hr hst ht hi hy)
    (held_reachable hr hst hu hk hz)
    (held_tree_subset hr hst ht hi hy) (held_tree_subset hr hst hu hk hz)
    (finalCross_iff.2 fun hX hW _ _ _ _ _ _ _ _ _ hc hd =>
      (held_agree hM hQ hr hst h ht hi gi hy hu hk gk hz hX hW hc hd).1)
    (finalCross_iff.2 fun hX hW _ _ _ _ _ _ _ _ _ hc hd =>
      (held_agree hM hQ hr hst h hu hk gk hz ht hi gi hy hX hW hc hd).1)

end Consensus.Goldilocks.TableRule
end
