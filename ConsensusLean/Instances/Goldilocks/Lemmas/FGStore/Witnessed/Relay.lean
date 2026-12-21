module
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree

public section

/-! # Witnessed timeout: relay of dependency envelopes

A node forwards a block when it enters `K`, as a dependency envelope (`DepEnv`): the block with
the envelopes of its parent and of its witnesses nested inside, except genesis, which every
receiver keeps. A receiver hands the blocks of a received envelope to `KStore.onBlock` in
dependency-first order (`DepEnv.visit`, `KStore.process`; a refused block changes nothing).
`onBlock` succeeding means `K` admission, followed by `Σ.T` acceptance when the block extends
`Σ.F`; the delivery of the envelope (the network, AC delivery) is not modelled here.

`depEnv_kept`: when every node of the envelope is sound for the receiver (`NodeSound`: some store
with the same states as the receiver's on their shared roots kept it, and each of its parent and
gated roots is kept by the receiver before the visit or carried by a dependency), visiting the
envelope keeps its block at the receiver. There is no `Σ.F` premise: `K` admission reads only `K`
and `Σ.σ` (`keep_transfer`). The traversal is the parent-first one of `forward_receipt_held_at`,
with the witnesses as further children, anchored at the receiver's `K` (genesis for the leaves).
`depEnv_accepted_of_anc_F`: the block also enters `Σ.T` when it extends the receiver's `Σ.F`.

The `SameRootσ` premise against the receiver's store after the visit is discharged from
authenticated occurrence (`sameRootσ_of_sub_coherent` with `reachable_process` and
`process_keptSet_sub`): every `K` involved lies in one set of blocks without root collisions.
`HonestNode` is the shape of an honest release (each nested node `K`-admitted by its reachable
source, dependencies for every non-genesis parent and witness), and `depEnv_kept_of_honest`
relays such an envelope. `Witnessed/Inhabited` shows the premises inhabited. -/

namespace Consensus.Goldilocks

/-- A dependency envelope: a block with the envelopes of its dependencies. -/
inductive DepEnv (β : Type) where
  | mk (deps : List (DepEnv β)) (B : β)

namespace DepEnv

variable {β : Type}

/-- The block of an envelope. -/
def block : DepEnv β → β
  | mk _ B => B

/-- The dependency envelopes nested at the top of an envelope. -/
def deps : DepEnv β → List (DepEnv β)
  | mk ds _ => ds

theorem block_mk (ds : List (DepEnv β)) (B : β) : (mk ds B).block = B := by rfl

theorem deps_mk (ds : List (DepEnv β)) (B : β) : (mk ds B).deps = ds := by rfl

/-- The blocks of an envelope in dependency-first order: the blocks of each dependency in turn,
then the envelope's own block. -/
def visit : DepEnv β → List β
  | mk ds B => ds.flatMap visit ++ [B]

theorem visit_mk (ds : List (DepEnv β)) (B : β) :
    (mk ds B).visit = ds.flatMap visit ++ [B] := by
  rw [visit]

/-- Containment of envelopes: an envelope contains itself and whatever its dependencies
contain. -/
inductive Contains : DepEnv β → DepEnv β → Prop
  | refl (e : DepEnv β) : Contains e e
  | dep {ds : List (DepEnv β)} {B : β} {d e : DepEnv β} :
      d ∈ ds → Contains d e → Contains (mk ds B) e

/-- Induction over envelopes, with every dependency as a hypothesis. -/
theorem ind {motive : DepEnv β → Prop}
    (h : ∀ ds B, (∀ d ∈ ds, motive d) → motive (mk ds B)) : ∀ e, motive e
  | mk ds B => h ds B fun d _ => ind h d

end DepEnv

namespace KStore

variable {P : Params} {ACP : Type}
  (δ : FG.ChainState P.n → FG.FGBlock P.n → Option (FG.ChainState P.n))
  (gate : FG.ChainState P.n → FG.FGBlock P.n → List Nat)

/-- A receiver handles the blocks of a list in order with `onBlock`; a refused block changes
nothing. -/
noncomputable def process (st : KStore P ACP) (l : List (NodeBlock P ACP)) : KStore P ACP :=
  l.foldl (fun s B => (onBlock δ gate s B).getD s) st

theorem process_nil (st : KStore P ACP) : process δ gate st [] = st := by rfl

theorem process_cons (st : KStore P ACP) (B : NodeBlock P ACP) (l : List (NodeBlock P ACP)) :
    process δ gate st (B :: l) = process δ gate ((onBlock δ gate st B).getD st) l := by
  unfold process
  rw [List.foldl_cons]

theorem process_append (st : KStore P ACP) (l₁ l₂ : List (NodeBlock P ACP)) :
    process δ gate st (l₁ ++ l₂) = process δ gate (process δ gate st l₁) l₂ := by
  unfold process
  rw [List.foldl_append]

/-- `b` extends `a`: every block that `a` keeps, `b` keeps under the same root with the same
state. -/
def Extends (a b : KStore P ACP) : Prop :=
  ∀ r X, a.kept r = some X → b.kept r = some X ∧ a.σ r = b.σ r

theorem extends_iff {a b : KStore P ACP} :
    Extends a b ↔ ∀ r X, a.kept r = some X → b.kept r = some X ∧ a.σ r = b.σ r := Iff.rfl

theorem Extends.refl (a : KStore P ACP) : Extends a a := fun _ _ h => ⟨h, rfl⟩

theorem Extends.trans {a b c : KStore P ACP} (hab : Extends a b) (hbc : Extends b c) :
    Extends a c := fun r X h =>
  ⟨(hbc r X (hab r X h).1).1, (hab r X h).2.trans (hbc r X (hab r X h).1).2⟩

/-- A handled block only adds to `K`. -/
theorem extends_onBlock {st st' : KStore P ACP} {B : NodeBlock P ACP}
    (h : onBlock δ gate st B = some st') : Extends st st' := by
  obtain ⟨st₁, hkeep, rfl⟩ := (onBlock_eq_some_iff δ gate).1 h
  obtain ⟨-, σ', -, hnew, -, -, -, hk, hσ, -, -⟩ := keep_spec δ gate hkeep
  intro r X hX
  have hr : r ≠ B.root := by
    rintro rfl
    rw [hnew] at hX
    cases hX
  rw [acceptT_kept, acceptT_σ, hk, hσ, Function.update_of_ne hr, Function.update_of_ne hr]
  exact ⟨hX, rfl⟩

theorem extends_process (st : KStore P ACP) (l : List (NodeBlock P ACP)) :
    Extends st (process δ gate st l) := by
  induction l generalizing st with
  | nil => rw [process_nil]; exact Extends.refl st
  | cons B l ih =>
    rw [process_cons]
    refine Extends.trans ?_ (ih _)
    cases h : onBlock δ gate st B with
    | none => exact Extends.refl st
    | some st' => exact extends_onBlock δ gate h

/-- Every block added by handling a list is a block of the list, under its own root. -/
theorem process_kept_cases (st : KStore P ACP) (l : List (NodeBlock P ACP)) {r : Nat}
    {X : NodeBlock P ACP} (h : (process δ gate st l).kept r = some X) :
    st.kept r = some X ∨ (X ∈ l ∧ X.root = r) := by
  induction l generalizing st with
  | nil => rw [process_nil] at h; exact Or.inl h
  | cons B l ih =>
    rw [process_cons] at h
    rcases ih _ h with h' | ⟨hX, hr⟩
    · cases hB : onBlock δ gate st B with
      | none => rw [hB, Option.getD_none] at h'; exact Or.inl h'
      | some st' =>
        rw [hB, Option.getD_some] at h'
        obtain ⟨st₁, hkeep, rfl⟩ := (onBlock_eq_some_iff δ gate).1 hB
        obtain ⟨-, -, -, -, -, -, -, hk, -⟩ := keep_spec δ gate hkeep
        rw [acceptT_kept, hk, Function.update_apply] at h'
        split_ifs at h' with hr
        · exact Or.inr ⟨Option.some.inj h' ▸ List.mem_cons_self, Option.some.inj h' ▸ hr.symm⟩
        · exact Or.inl h'
    · exact Or.inr ⟨List.mem_cons_of_mem _ hX, hr⟩

/-- A store with the same states on the roots of a store it extends. -/
theorem sameRootσ_of_extends {a b : KStore P ACP} (h : Extends a b) : SameRootσ a b := by
  rw [sameRootσ_iff]
  intro r ha _
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 ha
  exact (h r X hX).2

/-- **Same states from authenticated occurrence.** Two reachable stores (one transition, one
gate, one genesis) whose `K`s lie in one set of blocks without root collisions have the same
state at every root both keep. With `reachable_process`, this discharges the `SameRootσ src R`
premise of `NodeSound` against the receiver's store `R = process dst l` after a visit: `R` is
reachable when `dst` is, and its `K` lies in any root-injective set that holds the blocks of
`dst`'s `K` and of `l` (`process_kept_cases`). -/
theorem sameRootσ_of_sub_coherent {acp₀ : ACP} {a b : KStore P ACP}
    (ha : Reachable δ gate acp₀ a) (hb : Reachable δ gate acp₀ b) {U : Set (NodeBlock P ACP)}
    (hU : ∀ X ∈ U, ∀ Y ∈ U, X.root = Y.root → X = Y) (haU : a.keptSet ⊆ U)
    (hbU : b.keptSet ⊆ U) : SameRootσ a b := by
  refine sameRootσ_of_coherent ha hb fun r X Y hX hY => ?_
  have hXr := kept_keyed ha hX
  have hYr := kept_keyed hb hY
  exact hU X (haU (mem_keptSet.2 (hXr ▸ hX))) Y (hbU (mem_keptSet.2 (hYr ▸ hY)))
    (hXr.trans hYr.symm)

/-- A node of an envelope is *sound* for a receiver whose store is `D` before the visit and `R`
after it: some store `src` with the same states as `R` on their shared roots kept the node's
block, and the block's parent root, and every root that the gate names for it (read against
`src`'s state at the parent), is kept by `D` already or is the root of a dependency's block.
For a reachable `D` this holds for genesis, so a node whose parent is genesis needs no
dependency for it: the envelope's leaves are anchored in `D`. -/
def NodeSound (D R : KStore P ACP) (e : DepEnv (NodeBlock P ACP)) : Prop :=
  ∃ src src' : KStore P ACP, ∃ pr, e.block.parent = some pr ∧ keep δ gate src e.block = some src' ∧
    SameRootσ src R ∧ ((D.kept pr).isSome ∨ ∃ d ∈ e.deps, d.block.root = pr) ∧
    ∀ w ∈ gate (src.σ pr) e.block.fgView, (D.kept w).isSome ∨ ∃ d ∈ e.deps, d.block.root = w

theorem nodeSound_iff {D R : KStore P ACP} {e : DepEnv (NodeBlock P ACP)} :
    NodeSound δ gate D R e ↔
      ∃ src src' : KStore P ACP, ∃ pr, e.block.parent = some pr ∧
        keep δ gate src e.block = some src' ∧ SameRootσ src R ∧
        ((D.kept pr).isSome ∨ ∃ d ∈ e.deps, d.block.root = pr) ∧
        ∀ w ∈ gate (src.σ pr) e.block.fgView,
          (D.kept w).isSome ∨ ∃ d ∈ e.deps, d.block.root = w := Iff.rfl

/-- After the blocks of a dependency list are handled, the root of each dependency's block is
kept, given that it is kept after that dependency's own blocks. -/
private theorem deps_kept_root {D R : KStore P ACP} {ds : List (DepEnv (NodeBlock P ACP))}
    {st : KStore P ACP} (hD : Extends D st)
    (ih : ∀ d ∈ ds, ∀ st', Extends D st' → Extends (process δ gate st' d.visit) R →
      (process δ gate st' d.visit |>.kept d.block.root).isSome)
    (hR : Extends (process δ gate st (ds.flatMap DepEnv.visit)) R) :
    ∀ d ∈ ds, (process δ gate st (ds.flatMap DepEnv.visit) |>.kept d.block.root).isSome := by
  intro d hd
  obtain ⟨ds₁, ds₂, rfl⟩ := List.append_of_mem hd
  rw [List.flatMap_append, List.flatMap_cons, process_append, process_append] at hR ⊢
  set s₁ := process δ gate st (ds₁.flatMap DepEnv.visit)
  have hext := extends_process δ gate (process δ gate s₁ d.visit) (ds₂.flatMap DepEnv.visit)
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1
    (ih d hd s₁ (hD.trans (extends_process δ gate st _)) (hext.trans hR))
  exact Option.isSome_iff_exists.2 ⟨X, (hext _ _ hX).1⟩

/-- **Visiting an envelope occupies its block's root in `K`.** -/
theorem visit_kept_root (D R : KStore P ACP) :
    ∀ (e : DepEnv (NodeBlock P ACP)) (st : KStore P ACP), Extends D st →
      (∀ d, e.Contains d → NodeSound δ gate D R d) → Extends (process δ gate st e.visit) R →
      (process δ gate st e.visit |>.kept e.block.root).isSome := by
  intro e
  induction e using DepEnv.ind with
  | h ds B ih =>
    intro st hD hs hR
    rw [DepEnv.visit_mk, process_append] at hR ⊢
    rw [DepEnv.block_mk]
    set s₀ := process δ gate st (ds.flatMap DepEnv.visit)
    have hD₀ : Extends D s₀ := hD.trans (extends_process δ gate st _)
    have hR₀ : Extends s₀ R := (extends_process δ gate s₀ [B]).trans hR
    have hdeps := deps_kept_root δ gate hD (fun d hd st' hD' hR' => ih d hd st' hD'
      (fun d' hd' => hs d' (DepEnv.Contains.dep hd hd')) hR') hR₀
    -- A root kept by `D` or carried by a dependency is kept before the block is handled.
    have hcarried : ∀ q, ((D.kept q).isSome ∨ ∃ d ∈ ds, d.block.root = q) → (s₀.kept q).isSome := by
      rintro q (hq | ⟨d, hd, rfl⟩)
      · obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 hq
        exact Option.isSome_iff_exists.2 ⟨X, (hD₀ _ _ hX).1⟩
      · exact hdeps d hd
    cases hB : s₀.kept B.root with
    | some X =>
      exact Option.isSome_iff_exists.2 ⟨X, (extends_process δ gate s₀ [B] _ _ hB).1⟩
    | none =>
      obtain ⟨src, src', pr, hpr, hkeep, hsame, hpc, hwit⟩ := hs _ (DepEnv.Contains.refl _)
      rw [DepEnv.block_mk] at hpr hkeep hwit
      rw [DepEnv.deps_mk] at hpc hwit
      have hpar : (s₀.kept pr).isSome := hcarried pr hpc
      have hstate : s₀.σ pr = src.σ pr := by
        obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 hpar
        obtain ⟨hRX, hσ⟩ := hR₀ _ _ hX
        obtain ⟨pr', -, hp', -, hsrc, -⟩ := keep_spec δ gate hkeep
        obtain rfl : pr' = pr := Option.some.inj (hp'.symm.trans hpr)
        exact hσ.trans (sameRootσ_iff.1 hsame _ hsrc (Option.isSome_iff_exists.2 ⟨X, hRX⟩)).symm
      have hw : ∀ w ∈ gate (src.σ pr) B.fgView, (s₀.kept w).isSome := fun w hw' =>
        hcarried w (hwit w hw')
      obtain ⟨s₁, hs₁⟩ := keep_transfer δ gate hkeep hpr hB hpar hstate hw
      have hon : onBlock δ gate s₀ B = some (acceptT s₁ B) :=
        (onBlock_eq_some_iff δ gate).2 ⟨s₁, hs₁, rfl⟩
      rw [process_cons, hon, Option.getD_some, process_nil, acceptT_kept]
      obtain ⟨-, -, -, -, -, -, -, hk, -⟩ := keep_spec δ gate hs₁
      rw [hk, Function.update_self]
      rfl

/-- **Relay of a dependency envelope into `K`.** A receiver with store `dst` that hands the
blocks of an envelope to `onBlock` keeps the envelope's block, when every node of the envelope is
sound for it (`NodeSound dst R`, with `R` its store after the visit), it holds no other block
under that root before the visit, and no other visited block has that root. No `Σ.F` premise.
(This is `K` admission by the FG handler; delivery of the envelope is not modelled.) -/
theorem depEnv_kept {dst : KStore P ACP} {e : DepEnv (NodeBlock P ACP)}
    (hs : ∀ d, e.Contains d → NodeSound δ gate dst (process δ gate dst e.visit) d)
    (hnew : ∀ X, dst.kept e.block.root = some X → X = e.block)
    (hnc : ∀ X ∈ e.visit, X.root = e.block.root → X = e.block) :
    e.block ∈ (process δ gate dst e.visit).keptSet := by
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1
    (visit_kept_root δ gate dst _ e dst (Extends.refl _) hs (Extends.refl _))
  rw [mem_keptSet, hX]
  rcases process_kept_cases δ gate dst e.visit hX with h | ⟨hm, hr⟩
  · rw [hnew X h]
  · rw [hnc X hm hr]

end KStore

end Consensus.Goldilocks

end
