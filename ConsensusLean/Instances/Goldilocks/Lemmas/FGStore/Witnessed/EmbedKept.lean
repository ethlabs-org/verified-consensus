module
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Geometry
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers

public section

/-! # Witnessed timeout: the Spec's stores with `K` are witnessed stores

This branch's Spec store carries `K` (`Store.kept`) with its own chain states (`Store.keptσ`),
under the witnessed rule. `KStore.ofKept` reads it as a store of the witnessed model: `K` is the
Spec's `K`, `Σ.σ` is the Spec's `keptσ` (so the model's states of kept blocks are the Spec's), and
the unused `keptσ` field of the model is fixed to the initial state. A store reachable under the
Spec's handlers is then reachable under the witnessed rules (`wReachable_ofKept`): an accepting
`fg_on_block` is the model's `keep` then `acceptT` (`Σ.σ` and `keptσ` agree on held blocks,
`Reachable.keptσ_eq`), a `K`-only admission is the model's `keep` with nothing written to `Σ.T`,
and an attestation is the model's.

This replaces main's `Witnessed/Embed` (`ofStore`, with `K = Σ.T`), which is false here: a block
of `K` need not be held. The read premise's `occurrence` for blocks of `K` outside every tree is
the run's authenticated occurrence of kept blocks (no digest collision over honest `K`s). -/

namespace Consensus.Goldilocks

namespace KStore

variable {P : Params} {ACP : Type}

/-- A Spec store with `K` as a store of the witnessed model: `Σ.σ` is the Spec's `keptσ`. -/
def ofKept (st : Store P ACP) : KStore P ACP :=
  { toStore := { st with σ := st.keptσ, keptσ := fun _ => FG.ChainState.init P.fg } }

theorem ofKept_kept (st : Store P ACP) : (ofKept st).kept = st.kept := by rfl

theorem ofKept_keptSet (st : Store P ACP) : (ofKept st).keptSet = st.keptSet :=
  Set.ext fun _ => by rw [mem_keptSet]; rfl

theorem ofKept_tree (st : Store P ACP) : (ofKept st).tree = st.tree := by rfl

theorem ofKept_σ (st : Store P ACP) : (ofKept st).σ = st.keptσ := by rfl

theorem ofKept_F (st : Store P ACP) : (ofKept st).F = st.F := by rfl

theorem ofKept_J (st : Store P ACP) : (ofKept st).J = st.J := by rfl

theorem ofKept_hj (st : Store P ACP) : (ofKept st).hj = st.hj := by rfl

theorem ofKept_hmax (st : Store P ACP) : (ofKept st).hmax = st.hmax := by rfl

/-- On a reachable store, `ofKept` has the Spec's frame: `keptσ` and `Σ.σ` agree on held blocks. -/
theorem ofKept_toFrame {acp₀ : ACP} {st : Store P ACP} (h : st.Reachable acp₀) :
    (ofKept st).toFrame = st.toFrame := by
  have hσ : ∀ B ∈ st.tree, st.keptσ B.root = st.σ B.root := fun B hB => h.keptσ_eq hB
  have hv : ∀ B ∈ st.tree, (ofKept st).IsViable B ↔ st.IsViable B := fun B hB => by
    unfold Store.IsViable
    change st.hmax ≤ (st.keptσ B.root).h ∨ ((st.keptσ B.root).h + 1 = st.hmax ∧
      (st.hj + 1 < st.hmax ∨ st.Anc st.J B)) ↔ _
    rw [hσ B hB]
  unfold Store.toFrame
  congr 1
  ext B
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (hv B h1).1 h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (hv B h1).2 h3⟩⟩

/-- The model's gate names the roots the Spec's gate names. -/
private theorem gated_mem {n : Nat} {σ : FG.ChainState n} {B : FG.FGBlock n} {w : Nat}
    (h : w ∈ FG.gated σ B) : w ∈ Store.gated σ B := by
  obtain ⟨a, ha, ht, hh, rfl⟩ := FG.mem_gated.1 h
  unfold Store.gated
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨a, ⟨ha, ht, hh⟩, rfl⟩

/-- A store of the witnessed model is its FG part. -/
private theorem toStore_inj {a b : KStore P ACP} (h : a.toStore = b.toStore) : a = b := by
  cases a; cases b; cases h; rfl

/-- `update_finality` reads `Σ.σ` only at held blocks. -/
private theorem updateFinality_congr (s : Store P ACP) (σ₂ c : Nat → FG.ChainState P.n)
    (h : ∀ r X, s.blocks r = some X → σ₂ r = s.σ r) (σ' : FG.ChainState P.n) :
    Store.updateFinality { s with σ := σ₂, keptσ := c } σ' =
      { Store.updateFinality s σ' with σ := σ₂, keptσ := c } := by
  classical
  have hv : ∀ (t : Store P ACP), t.blocks = s.blocks → t.σ = s.σ → ∀ X,
      ({ t with σ := σ₂, keptσ := c } : Store P ACP).HasViableDescendant X ↔
        t.HasViableDescendant X := by
    intro t hb hσ X
    unfold Store.HasViableDescendant Store.IsViable
    refine exists_congr fun B' => ?_
    have e : B' ∈ t.tree → σ₂ B'.root = t.σ B'.root := fun hB' => by
      have hB's : t.blocks B'.root = some B' := hB'
      rw [hb] at hB's
      rw [hσ]; exact h _ _ hB's
    constructor
    · rintro ⟨hB', hXB', hv⟩
      refine ⟨hB', hXB', ?_⟩
      dsimp only at hv
      rw [e hB'] at hv
      exact hv
    · rintro ⟨hB', hXB', hv⟩
      refine ⟨hB', hXB', ?_⟩
      dsimp only
      rw [e hB']
      exact hv
  unfold Store.updateFinality
  dsimp only
  have fin : ∀ (t : Store P ACP), t.blocks = s.blocks → t.σ = s.σ → ∀ Y,
      (if t.Anc t.F Y ∧ t.F ≠ Y ∧ t.Anc Y t.J ∧
          ({ t with σ := σ₂, keptσ := c } : Store P ACP).HasViableDescendant Y then
        ({ t with σ := σ₂, keptσ := c, F := Y } : Store P ACP)
      else { t with σ := σ₂, keptσ := c }) =
      { (if t.Anc t.F Y ∧ t.F ≠ Y ∧ t.Anc Y t.J ∧ t.HasViableDescendant Y then
          ({ t with F := Y } : Store P ACP) else t) with σ := σ₂, keptσ := c } := by
    intro t hb hσ Y
    by_cases hc : t.Anc t.F Y ∧ t.F ≠ Y ∧ t.Anc Y t.J ∧ t.HasViableDescendant Y
    · have hc' : t.Anc t.F Y ∧ t.F ≠ Y ∧ t.Anc Y t.J ∧
          ({ t with σ := σ₂, keptσ := c } : Store P ACP).HasViableDescendant Y :=
        ⟨hc.1, hc.2.1, hc.2.2.1, (hv t hb hσ Y).2 hc.2.2.2⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc'), ite_eq_left_of_eq_true _ _ (eq_true hc)]
    · have hc' : ¬ (t.Anc t.F Y ∧ t.F ≠ Y ∧ t.Anc Y t.J ∧
          ({ t with σ := σ₂, keptσ := c } : Store P ACP).HasViableDescendant Y) :=
        fun h' => hc ⟨h'.1, h'.2.1, h'.2.2.1, (hv t hb hσ Y).1 h'.2.2.2⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc'), ite_eq_right_of_eq_false _ _ (eq_false hc)]
  rcases hJ : s.blocks σ'.J with _ | X
  · simp only
    rcases hF : s.blocks σ'.F with _ | Y
    · simp only
    · simp only
      exact fin { s with hmax := max s.hmax σ'.h } rfl rfl Y
  · simp only
    split_ifs with h1 h2 h2
    · rcases hF : s.blocks σ'.F with _ | Y
      · simp only
      · simp only
        exact fin { s with hmax := max s.hmax σ'.h, J := X, hj := σ'.hj } rfl rfl Y
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rcases hF : s.blocks σ'.F with _ | Y
      · simp only
      · simp only
        exact fin { s with hmax := max s.hmax σ'.h } rfl rfl Y

/-- Adding attestations does not read `Σ.σ` or `keptσ`. -/
private theorem addAtts_congr (σ₂ c : Nat → FG.ChainState P.n) :
    ∀ (l : List (FG.Att P.n)) (s : Store P ACP),
      Store.addAtts { s with σ := σ₂, keptσ := c } l =
        { Store.addAtts s l with σ := σ₂, keptσ := c }
  | [], _ => rfl
  | a :: l, s => by
    unfold Store.addAtts
    rw [List.foldl_cons, List.foldl_cons]
    have : Store.onAttestation { s with σ := σ₂, keptσ := c } a =
        { Store.onAttestation s a with σ := σ₂, keptσ := c } := by
      unfold Store.onAttestation
      split_ifs <;> rfl
    rw [this]
    exact addAtts_congr σ₂ c l _

/-- **The Spec's stores with `K` are witnessed stores.** A store reachable under the Spec's
handlers is, read through `ofKept`, reachable under the witnessed rules. -/
theorem wReachable_ofKept {acp₀ : ACP} {st : Store P ACP} (h : st.Reachable acp₀) :
    WReachable acp₀ (ofKept st) := by
  induction h with
  | refl =>
    have : ofKept (Store.init acp₀ : Store P ACP) = init acp₀ :=
      toStore_inj (by rw [init_toStore]; rfl)
    rw [this]
    exact Reachable.init
  | @tail st st' hr hs ih =>
    have hR : st.Reachable acp₀ := hr
    rcases hs with ⟨B, hB⟩ | ⟨B, hB0, hk⟩ | ⟨a, rfl⟩
    · -- An accepting `fg_on_block`: `keep`, then `acceptT` into `Σ.T`.
      obtain ⟨pr, σ', hpr, hnew, hpar, hA, hσ', rfl⟩ := Store.onBlock_eq_some hB
      obtain ⟨hkn, hkp, hgate⟩ := Store.onBlock_kept_guards hB hpr
      obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.1 hpar
      have hkσ : st.keptσ pr = st.σ pr := hR.keptσ_eq (r := pr) hQ
      set st₁ : KStore P ACP := { ofKept st with
        kept := Function.update st.kept B.root (some B),
        σ := Function.update st.keptσ B.root σ' } with hst₁
      have hkeep : keep (P.fg.stateTransitionW) FG.gated (ofKept st) B = some st₁ := by
        refine (keep_eq_some_iff _ _).2 ⟨pr, σ', hpr, hkn, hkp, ?_, ?_, rfl⟩
        · change ∀ w ∈ FG.gated (st.keptσ pr) B.fgView, (st.kept w).isSome
          rw [hkσ]; exact fun w hw => hgate w (gated_mem hw)
        · change P.fg.stateTransitionW (st.keptσ pr) B.fgView = some σ'
          exact (FG.FGParams.stateTransitionW_eq_stateTransition _ _ _).trans (hkσ ▸ hσ')
      refine Reachable.block B ih ((onBlock_eq_some_iff _ _).2 ⟨_, hkeep, ?_⟩)
      have hA' : Goldilocks.Anc (insert B st₁.tree) st₁.F B := hA
      have h1 : st₁.σ B.root = σ' := by rw [hst₁]; exact Function.update_self ..
      have hto := acceptT_of_anc hA'
      rw [h1] at hto
      refine toStore_inj ?_
      rw [hto]
      obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Store P ACP, s₀ = { st with
          blocks := Function.update st.blocks B.root (some B),
          σ := Function.update st.σ B.root σ', kept := Function.update st.kept B.root (some B),
          keptσ := Function.update st.keptσ B.root σ' } := ⟨_, rfl⟩
      have hc := updateFinality_congr s₀ (Function.update st.keptσ B.root σ')
        (fun _ => FG.ChainState.init P.fg) (by
          intro r X hX
          subst hs₀
          by_cases hr : r = B.root
          · subst hr
            change Function.update st.keptσ B.root σ' B.root = Function.update st.σ B.root σ' B.root
            rw [Function.update_self, Function.update_self]
          · change Function.update st.blocks B.root (some B) r = some X at hX
            rw [Function.update_of_ne hr] at hX
            change Function.update st.keptσ B.root σ' r = Function.update st.σ B.root σ' r
            rw [Function.update_of_ne hr, Function.update_of_ne hr]
            exact hR.keptσ_eq hX) σ'
      subst hs₀
      have hk : ∀ s : Store P ACP,
          (Store.addAtts (Store.updateFinality s σ') B.fgPayload).keptσ = s.keptσ := by
        intro s
        obtain ⟨atts, he⟩ := Store.addAtts_eq (Store.updateFinality s σ') B.fgPayload
        rw [he]
        exact (Store.updateFinality_kept _ _).2
      have hfin : ∀ (X : Store P ACP) (u : Nat → FG.ChainState P.n), X.keptσ = u →
          (ofKept X).toStore = { X with σ := u, keptσ := fun _ => FG.ChainState.init P.fg } := by
        intro X u hX; subst hX; rfl
      exact (hfin _ _ (hk _)).trans ((addAtts_congr _ _ _ _).symm.trans
        (congrArg (fun x => Store.addAtts x B.fgPayload) hc.symm))
    · -- A `K`-only admission: `keep`, and nothing enters `Σ.T`.
      obtain ⟨pr, σ', hpr, hkn, hkp, hgate, hσ', rfl⟩ := Store.keep_eq_some hk
      set st₁ : KStore P ACP := { ofKept st with
        kept := Function.update st.kept B.root (some B),
        σ := Function.update st.keptσ B.root σ' } with hst₁
      have hkeep : keep (P.fg.stateTransitionW) FG.gated (ofKept st) B = some st₁ := by
        refine (keep_eq_some_iff _ _).2 ⟨pr, σ', hpr, hkn, hkp,
          fun w hw => hgate w (gated_mem hw), ?_, rfl⟩
        change P.fg.stateTransitionW (st.keptσ pr) B.fgView = some σ'
        exact (FG.FGParams.stateTransitionW_eq_stateTransition _ _ _).trans hσ'
      refine Reachable.block B ih ((onBlock_eq_some_iff _ _).2 ⟨_, hkeep, ?_⟩)
      -- `fg_on_block` refused a block that `keep` admits: it does not extend `Σ.F` in `Σ.T`.
      have hnA : ¬ Goldilocks.Anc (insert B st₁.tree) st₁.F B := by
        intro hA
        change Goldilocks.Anc (insert B st.tree) st.F B at hA
        have hBt : st.blocks B.root = none := by
          cases hb : st.blocks B.root with
          | none => rfl
          | some X =>
            have := hR.tree_kept (r := B.root) hb
            rw [hkn] at this; cases this
        have hFt : st.F ∈ st.tree := (Store.cache_invariants _ _ _ _ hR).1
        rcases Relation.ReflTransGen.cases_tail hA with e | ⟨Z, -, hZ, -, hp⟩
        · have : st.blocks st.F.root = some st.F := hFt
          rw [← e, hBt] at this; cases this
        obtain rfl : pr = Z.root := Option.some.inj (hpr.symm.trans hp)
        rcases Set.mem_insert_iff.1 hZ with rfl | hZt
        · rw [hkn] at hkp; cases hkp
        have hZb : st.blocks Z.root = some Z := hZt
        have hkσ : st.keptσ Z.root = st.σ Z.root := hR.keptσ_eq (r := Z.root) hZb
        rw [hkσ] at hgate hσ'
        have hon := Store.onBlock_isSome_of_guards hpr hBt (by rw [hZb]; rfl) hA hkn hkp hgate hσ'
        rw [hB0] at hon; cases hon
      rw [acceptT_of_not_anc hnA]
      rfl
    · -- An attestation.
      refine Reachable.attestation a ih |> fun h' => ?_
      have : onAttestation (ofKept st) a = ofKept (st.onAttestation a) := by
        refine toStore_inj ?_
        rw [onAttestation_toStore]
        unfold ofKept Store.onAttestation
        split_ifs <;> rfl
      rw [← this]
      exact h'

end KStore

end Consensus.Goldilocks

end
