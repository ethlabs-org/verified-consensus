module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.SignedRows
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.State
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries

public section

/-! # Quorum facts charged at the first honest acceptance of a block -/

namespace Consensus.Goldilocks

variable {P : Params} {A : NodeAC P} {H : Time → Set (Fin P.n)} {tr : RunTrace A}

/-- `y` is honest at cut `k` and accepts `X` there, and no honest node accepted `X` before. -/
def RunTrace.FirstAcceptAt (tr : RunTrace A) (H : Time → Set (Fin P.n)) (y : Fin P.n) (k : Nat)
    (X : A.Blk) : Prop :=
  y ∈ H (tr.time k) ∧ tr.AcceptAt y k X ∧ ∀ m < k, ∀ z ∈ H (tr.time m), ¬ tr.AcceptAt z m X

theorem RunTrace.firstAcceptAt_iff {y : Fin P.n} {k : Nat} {X : A.Blk} :
    tr.FirstAcceptAt H y k X ↔ y ∈ H (tr.time k) ∧ tr.AcceptAt y k X ∧
      ∀ m < k, ∀ z ∈ H (tr.time m), ¬ tr.AcceptAt z m X := Iff.rfl

/-- What the first honest acceptance of the last block of `d ++ [D]` gives. -/
structure FirstTest (tr : RunTrace A) (H : Time → Set (Fin P.n)) (d : List (FG.FGBlock P.n))
    (D : FG.FGBlock P.n) (y : Fin P.n) (k : Nat) (X Y : A.Blk) : Prop where
  first : tr.FirstAcceptAt H y k X
  parent_mem : Y ∈ (tr.state y k).fg.tree
  parent : X.parent = some Y.root
  view : X.fgView = D
  chain : ((tr.state y k).fg.σ Y.root).chain = d

/-- **Every block of a held chain has a first honest acceptance**, on the same parent chain; an
attestation up to it, whose signer is honest then, was signed before, while its signer was honest. -/
theorem first_test {U : Set A.Blk}
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    {y : Fin P.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (hi : ∀ q < i, tr.time q ≤ t)
    (hy : y ∈ H t) {W : A.Blk} (hW : W ∈ (tr.state y i).fg.tree)
    {d : List (FG.FGBlock P.n)} {D : FG.FGBlock P.n}
    (hd : d ++ [D] <+: ((tr.state y i).fg.σ W.root).chain) :
    ∃ z k X Y, k < i ∧ FirstTest tr H d D z k X Y ∧
      ∀ a ∈ P.fg.chainAtts (d ++ [D]), a.val ∈ H (tr.time k) →
        ∃ j < k, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j) := by
  classical
  have st := RunTrace.storesFG_iff.1 hst
  rw [← st y i t ht hi hy] at hW hd
  have reach : ∀ {z : Fin P.n} {k : Nat} {u : Time}, 0 ≤ u → (∀ q < k, tr.time q ≤ u) → z ∈ H u →
      (tr.projFG.store z k).Reachable A.genesisPayload := fun {z k u} hu hk hz => by
    have h := Store.store_reachable_of_exec (hr.exec_upTo hu) hz k
    rwa [FGTrace.store, Trace.upTo_state tr.projFG z hk] at h
  have cases_ : ∀ {z : Fin P.n} {k : Nat} {u : Time} {X : A.Blk}, 0 ≤ u → (∀ q < k, tr.time q ≤ u) →
      z ∈ H u → X ∈ (tr.projFG.store z k).tree →
      X = P.genesisBlock A.genesisPayload ∨ ∃ m < k, tr.projFG.AcceptAt z m X := by
    intro z k u X hu hk hz hX
    refine (Store.tree_accepted (hr.upTo hu) hz (i := k) ?_).imp_right
      fun ⟨m, hm, hX⟩ => ⟨m, hm, ((Trace.upTo_callAt tr.projFG).mp hX).2⟩
    rwa [FGTrace.store, Trace.upTo_state tr.projFG z hk]
  have hR := reach ht hi hy
  obtain ⟨Y, hY, C, hC, hp, hCD, -, hYd⟩ := ProtocolBlocks.held_prefix hR hW hd
  rcases cases_ ht hi hy hC with rfl | ⟨k', hk', hacc'⟩
  · cases hp
  -- the first honest acceptance of `C`
  have hex : ∃ k, ∃ z ∈ H (tr.time k), tr.AcceptAt z k C :=
    ⟨k', y, hr.antitone (hi k' hk') hy, Compose.projFG_callAt.1 hacc'⟩
  obtain ⟨z, hz, hacc⟩ := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, ∀ w ∈ H (tr.time m), ¬ tr.AcceptAt w m C :=
    fun m hm w hw h => Nat.find_min hex hm ⟨w, hw, h⟩
  have hki : Nat.find hex < i := (Nat.find_min' hex
    ⟨y, hr.antitone (hi k' hk') hy, Compose.projFG_callAt.1 hacc'⟩).trans_lt hk'
  generalize Nat.find hex = k at hz hacc hmin hki
  have hk0 := hr.time_nonneg k
  have hle : ∀ q < k, tr.time q ≤ tr.time k := fun q hq => hr.time_mono hq.le
  have hle1 : ∀ q < k + 1, tr.time q ≤ tr.time k := fun q hq =>
    hr.time_mono (Nat.lt_succ_iff.1 hq)
  have hacc₁ := Compose.projFG_callAt.2 hacc
  have hstep : (tr.projFG.store z k).onBlock C = some (tr.projFG.store z (k + 1)) := by
    obtain ⟨rfl, hl⟩ := hacc₁
    rcases hr.exec k _ hl hz with ⟨-, h, -⟩ | ⟨h, -⟩
    · change _ = some (tr.projFG.state _ (k + 1)).1
      rw [tr.projFG.state_succ_of_call ⟨rfl, hl⟩]
      exact h
    · cases h
  obtain ⟨pr, σ', -, hs, hp', -, hb, -⟩ := Store.onBlock_fields hstep
  obtain rfl : Y.root = pr := Option.some.inj (hp.symm.trans hp')
  obtain ⟨Y', hY'⟩ := Option.isSome_iff_exists.1 hs
  have hRk := reach hk0 hle hz
  have hY'r := hRk.blocks_root hY'
  have hY't : Y' ∈ (tr.projFG.store z k).tree := by change _ = _; rw [hY'r, hY']
  obtain rfl : Y' = Y := hr.coherent.1 (hr.tree_subset z k _ hk0 hle hz hY't)
    (hr.tree_subset y i t ht hi hy hY) hY'r
  have hσ := Store.Growing.σ_eq_of_held hr hk0 ht hz hy hle hi hY't hY
  have hC1 : C ∈ (tr.projFG.store z (k + 1)).tree := by
    change _ = _
    rw [hb, Function.update_self]
  have hσC := Store.Growing.σ_eq_of_held hr hk0 ht hz hy hle1 hi hC1 hC
  subst hCD
  refine ⟨z, k, C, Y', hki, ⟨⟨hz, hacc, hmin⟩, ?_, hp, rfl, ?_⟩, fun a ha hav => ?_⟩
  · rw [← st z k _ hk0 hle hz]; exact hY't
  · rw [← st z k _ hk0 hle hz, hσ]; exact hYd
  rw [← hYd, ← ProtocolBlocks.held_chain_step hR hY hC hp, ← hσC] at ha
  obtain ⟨Z, hZ, -, haZ⟩ := ProtocolBlocks.held_chainAtts (reach hk0 hle1 hz) hC1 ha
  rcases cases_ hk0 hle1 hz hZ with rfl | ⟨m, hm, hZm⟩
  · cases haZ
  have hmk := hr.time_mono (Nat.lt_succ_iff.1 hm)
  obtain ⟨j, hj, src, hs⟩ := hr.unforgeable z m a (hr.antitone hmk hz) ⟨_, hZm, haZ⟩
    (hr.antitone hmk hav)
  exact ⟨j, by omega, ⟨src, Compose.projFG_callAt.1 hs⟩,
    hr.antitone ((hr.time_mono hj.le).trans hmk) hav⟩

open Classical in
/-- `FaultyFail`, charged only when a block is first accepted by an honest node. -/
def FaultyFailFirst (tr : RunTrace A) (H : Time → Set (Fin P.n)) (b : Time) : Prop :=
  ∀ y k X Y, tr.FirstAcceptAt H y k X → tr.time k ≤ b → Y ∈ (tr.state y k).fg.tree →
    X.parent = some Y.root →
    ¬ P.quorum.On ((tr.state y k).fg.σ Y.root).chain (Finset.univ.filter (· ∉ H (tr.time k)))

/-- The first-acceptance form gives the same row as `FaultyFail.signedRow`: signed while honest. -/
theorem FaultyFailFirst.signed_row {U : Set A.Blk} {b : Time} (h : FaultyFailFirst tr H b)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    {y : Fin P.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b) (hi : ∀ q < i, tr.time q ≤ t)
    (hy : y ∈ H t) {W : A.Blk} (hW : W ∈ (tr.state y i).fg.tree)
    {d : List (FG.FGBlock P.n)} {D : FG.FGBlock P.n} {S : Finset (Fin P.n)}
    (hd : d ++ [D] <+: ((tr.state y i).fg.σ W.root).chain) (hQ : P.quorum.On d S)
    {R : FG.Att P.n → Prop}
    (hS : ∀ v ∈ S, ∃ a ∈ P.fg.chainAtts (d ++ [D]), a.val = v ∧ R a) :
    ∃ a ∈ P.fg.chainAtts (d ++ [D]), R a ∧ ∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j) := by
  classical
  obtain ⟨z, k, X, Y, hk, hT, hrow⟩ := first_test hr hst ht hi hy hW hd
  have hF := h z k X Y hT.first ((hi k hk).trans htb) hT.parent_mem hT.parent
  rw [hT.chain] at hF
  obtain ⟨v, hvS, hv⟩ := exists_honest_of_not_on hF hQ
  obtain ⟨a, ha, rfl, hRa⟩ := hS v hvS
  obtain ⟨j, hj, hs⟩ := hrow a ha (by
    by_contra hn; exact hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩))
  exact ⟨a, ha, hRa, j, hj.trans hk, hs⟩

/-- **The in-use bound for two certificates.** Two sets that pass the tests of two blocks, for one
height, share a signer honest at the first honest acceptance of each block. -/
def ShareHonest (tr : RunTrace A) (H : Time → Set (Fin P.n)) (b : Time)
    (C₁ C₂ : List (FG.FGBlock P.n) → FG.FGBlock P.n → Nat → Nat → Finset (Fin P.n) → Prop) : Prop :=
  ∀ {c B d D y z k m X Y X' Y' j x x' S T}, tr.time k ≤ b → tr.time m ≤ b →
    FirstTest tr H c B y k X Y → FirstTest tr H d D z m X' Y' →
    C₁ c B j x S → C₂ d D j x' T → ∃ v ∈ S ∩ T, v ∈ H (max (tr.time k) (tr.time m))

/-- **`CertsAgree` needs honesty only at the later of the two first acceptances.** -/
theorem certsAgree_of_share {U : Set A.Blk} {b : Time}
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    (hf : ShareHonest tr H b P.fg.FinalizesBy P.fg.LeavesBy)
    (hj : ShareHonest tr H b P.fg.JustifiesBy P.fg.JustifiesBy)
    (rows_fin : ∀ {c B j x S}, P.fg.FinalizesBy c B j x S →
      ∀ v ∈ S, ∃ a ∈ P.fg.chainAtts (c ++ [B]), a.val = v ∧ a.fin = some (j, x))
    (rows_left : ∀ {c B j x S}, P.fg.LeavesBy c B j x S →
      ∀ v ∈ S, ∃ a ∈ P.fg.chainAtts (c ++ [B]), a.val = v ∧ a.h = j ∧ a.T = x)
    (rows_just : ∀ {c B j x S}, P.fg.JustifiesBy c B j x S →
      ∀ v ∈ S, ∃ a ∈ P.fg.chainAtts (c ++ [B]), a.val = v ∧ a.h = j ∧ a.T = x ∧ a.timeout = false) :
    CertsAgree tr H b := by
  have safe : ∀ {k m : Nat} {a a' : FG.Att P.n}, a.val = a'.val →
      a.val ∈ H (max (tr.time k) (tr.time m)) →
      (a.val ∈ H (tr.time k) → ∃ j < k, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j)) →
      (a'.val ∈ H (tr.time m) → ∃ j < m, tr.SignAt a'.val j a' ∧ a'.val ∈ H (tr.time j)) →
      ¬ FG.slashable a a' := by
    intro k m a a' he hv h₁ h₂
    obtain ⟨j₁, hj₁, hs₁, -⟩ := h₁ (hr.antitone (le_max_left _ _) hv)
    obtain ⟨j₂, hj₂, hs₂, -⟩ := h₂ (he ▸ hr.antitone (le_max_right _ _) hv)
    rw [← he] at hs₂
    obtain ⟨s₁, hs₁⟩ := hs₁
    obtain ⟨s₂, hs₂⟩ := hs₂
    exact hr.non_framing ⟨s₁, Compose.projFG_callAt.2 hs₁⟩ ⟨s₂, Compose.projFG_callAt.2 hs₂⟩
      (hr.antitone (max_le_max (hr.time_mono hj₁.le) (hr.time_mono hj₂.le)) hv)
  constructor
  · rintro y i X z k W c B d D j x x' S T ⟨t, ht, htb, hi, hy, hX⟩ ⟨u, hu, hub, hk, hz, hW⟩
      hc hd hS hT
    obtain ⟨y₁, k₁, X₁, Y₁, hk₁, h₁, hs₁⟩ := first_test hr hst ht hi hy hX hc
    obtain ⟨y₂, k₂, X₂, Y₂, hk₂, h₂, hs₂⟩ := first_test hr hst hu hk hz hW hd
    obtain ⟨v, hv, hvH⟩ := hf ((hi k₁ hk₁).trans htb) ((hk k₂ hk₂).trans hub) h₁ h₂ hS hT
    obtain ⟨a, ha, rfl, haf⟩ := rows_fin hS v (Finset.mem_inter.1 hv).1
    obtain ⟨a', ha', he, hah, haT⟩ := rows_left hT _ (Finset.mem_inter.1 hv).2
    by_contra hne
    refine safe he.symm hvH (hs₁ a ha) (hs₂ a' ha') ?_
    exact ⟨he.symm, Or.inl ⟨(j, x), by simp [haf], hah, fun h => hne (h.symm.trans haT)⟩⟩
  · rintro y i X z k W c B d D j x x' S T ⟨t, ht, htb, hi, hy, hX⟩ ⟨u, hu, hub, hk, hz, hW⟩
      hc hd hS hT
    obtain ⟨y₁, k₁, X₁, Y₁, hk₁, h₁, hs₁⟩ := first_test hr hst ht hi hy hX hc
    obtain ⟨y₂, k₂, X₂, Y₂, hk₂, h₂, hs₂⟩ := first_test hr hst hu hk hz hW hd
    obtain ⟨v, hv, hvH⟩ := hj ((hi k₁ hk₁).trans htb) ((hk k₂ hk₂).trans hub) h₁ h₂ hS hT
    obtain ⟨a, ha, rfl, hah, haT, hat⟩ := rows_just hS v (Finset.mem_inter.1 hv).1
    obtain ⟨a', ha', he, hah', haT', hat'⟩ := rows_just hT _ (Finset.mem_inter.1 hv).2
    by_contra hne
    refine safe he.symm hvH (hs₁ a ha) (hs₂ a' ha') ?_
    exact ⟨he.symm, Or.inr (Or.inr ⟨hah.trans hah'.symm, hat, hat', fun h => hne (haT ▸ haT' ▸ h)⟩)⟩

end Consensus.Goldilocks
end
