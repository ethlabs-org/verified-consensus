module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Generic.QuorumFacts
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Growing
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Projection
import ConsensusLean.ProtocolBlocks.Lemmas.Compose.Run.Components
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.Run
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.FG.State
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
import ConsensusLean.Lemmas.Model.Accepted

public section

/-! # A passed quorum has a row that its signer released while honest

The one use of `FaultyFail`. Every block of a held chain has a first honest acceptance, on the same
parent chain (`first_test`). There the faulty were not a quorum for the block that completed a
certificate, so one signer was honest then, and so was honest when it signed. The signer may have
turned faulty since. The theorems assume only the FG projection of a run (`Growing.FGLocalRun`), so
every family that has one can use them. -/

namespace Consensus.Goldilocks

variable {P : Params} {A : NodeAC P} {proposer : Nat → Fin P.n}
  {dg : Digest (List (FG.Att P.n)) A.Payload} {H : Time → Set (Fin P.n)}
  {sg : A.Msg → Fin P.n} {tr : RunTrace A} {ini : Fin P.n → A.State}

/-- An attestation with `R`, in a block below `W` in the tree of `y` at cut `i`, that its signer
signed while honest. -/
def RunTrace.SignedRow (tr : RunTrace A) (H : Time → Set (Fin P.n)) (y : Fin P.n) (i : Nat)
    (W : A.Blk) (R : FG.Att P.n → Prop) : Prop :=
  ∃ Z ∈ (tr.state y i).fg.tree, (tr.state y i).fg.Anc Z W ∧ ∃ a ∈ Z.fgPayload, R a ∧
    ∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j)

theorem RunTrace.signedRow_iff {y : Fin P.n} {i : Nat} {W : A.Blk} {R : FG.Att P.n → Prop} :
    tr.SignedRow H y i W R ↔
      ∃ Z ∈ (tr.state y i).fg.tree, (tr.state y i).fg.Anc Z W ∧ ∃ a ∈ Z.fgPayload, R a ∧
        ∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j) := by rfl

/-- The FG projection of a run holds the FG states of its nodes while they are honest. -/
def RunTrace.StoresFG (tr : RunTrace A) (H : Time → Set (Fin P.n)) : Prop :=
  ∀ y i t, 0 ≤ t → (∀ q < i, tr.time q ≤ t) → y ∈ H t → tr.projFG.store y i = (tr.state y i).fg

theorem RunTrace.storesFG_iff : tr.StoresFG H ↔
    ∀ y i t, 0 ≤ t → (∀ q < i, tr.time q ≤ t) → y ∈ H t →
      tr.projFG.store y i = (tr.state y i).fg := by rfl

/-- A local run's projection holds the FG states: an AC cut leaves them. -/
theorem Growing.LocalRun.storesFG (h : Growing.LocalRun proposer dg H sg tr ini) :
    tr.StoresFG H := by
  intro y i t ht hi hy
  have h := Compose.projFG_state (h.upTo ht) hy i
  rw [RunTrace.upTo_projFG, Trace.upTo_state tr.projFG y hi, Trace.upTo_state tr y hi] at h
  exact congrArg Prod.fst h

/-- What the first honest acceptance of the last block of `d ++ [D]` gives. -/
structure FirstTest (tr : RunTrace A) (H : Time → Set (Fin P.n)) (d : List (FG.FGBlock P.n))
    (D : FG.FGBlock P.n) (y : Fin P.n) (k : Nat) (X Y : A.Blk) : Prop where
  first : tr.FirstAcceptAt H y k X
  parent_mem : Y ∈ (tr.state y k).fg.tree
  parent : X.parent = some Y.root
  view : X.fgView = D
  chain : ((tr.state y k).fg.σ Y.root).chain = d

/-- **Every block of a held chain has a first honest acceptance**, on the same parent chain; an
attestation up to it, whose signer is honest then, was signed before, while its signer was
honest. -/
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

namespace FaultyFail

variable {b : Time} {U : Set A.Blk}

/-- The stored FG state of a node honest at `t` is reachable. -/
private theorem reachable (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) {y : Fin P.n}
    {k : Nat} {u : Time} (hu : 0 ≤ u) (hk : ∀ q < k, tr.time q ≤ u) (hy : y ∈ H u) :
    (tr.projFG.store y k).Reachable A.genesisPayload := by
  have h := Store.store_reachable_of_exec (hr.exec_upTo hu) hy k
  rwa [FGTrace.store, Trace.upTo_state tr.projFG y hk] at h

/-- **A certificate on a held chain has a row signed while honest.** -/
theorem signedRow (h : FaultyFail tr H b)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    {y : Fin P.n} {i : Nat} {t : Time} (ht : 0 ≤ t) (htb : t ≤ b) (hi : ∀ q < i, tr.time q ≤ t)
    (hy : y ∈ H t) {W : A.Blk} (hW : W ∈ (tr.state y i).fg.tree)
    {d : List (FG.FGBlock P.n)} {D : FG.FGBlock P.n} {S : Finset (Fin P.n)}
    (hd : d ++ [D] <+: ((tr.state y i).fg.σ W.root).chain) (hQ : P.quorum.On d S)
    {R : FG.Att P.n → Prop}
    (hS : ∀ v ∈ S, ∃ a ∈ P.fg.chainAtts (d ++ [D]), a.val = v ∧ R a) :
    tr.SignedRow H y i W R := by
  classical
  obtain ⟨z, k, X, Y, hk, hT, hrow⟩ := first_test hr hst ht hi hy hW hd
  have hF := h z k X Y hT.first ((hi k hk).trans htb) hT.parent_mem hT.parent
  rw [hT.chain] at hF
  obtain ⟨v, hvS, hv⟩ := exists_honest_of_not_on hF hQ
  obtain ⟨a, ha, rfl, hRa⟩ := hS v hvS
  obtain ⟨j, hj, hs⟩ := hrow a ha
    (by by_contra hn; exact hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩))
  have hR := reachable hr ht hi hy
  rw [RunTrace.storesFG_iff.1 hst y i t ht hi hy] at hR
  obtain ⟨Z, hZ, hZW, haZ⟩ := ProtocolBlocks.held_chainAtts hR hW ((hd.sublist.flatMap _).subset ha)
  exact ⟨Z, hZ, hZW, a, haZ, hRa, j, hj.trans hk, hs⟩

variable {y : Fin P.n} {i : Nat} {t : Time}

/-- The FG state of a node honest at `t` is reachable, and each certificate on a chain that it holds
has a row signed while its signer was honest. So the store proofs over `Store.CertRows` apply. -/
theorem certRows (h : FaultyFail tr H b)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    (ht : 0 ≤ t) (htb : t ≤ b) (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t) :
    (tr.state y i).fg.Reachable A.genesisPayload ∧
      (tr.state y i).fg.CertRows fun a => ∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j) :=
  ⟨RunTrace.storesFG_iff.1 hst y i t ht hi hy ▸ reachable hr ht hi hy,
    fun _ hW _ _ _ _ hd hQ hv => h.signedRow hr hst ht htb hi hy hW hd hQ hv⟩

/-- A held chain has left each height below its own with a row of that height. -/
theorem height_row (h : FaultyFail tr H b)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    (ht : 0 ≤ t) (htb : t ≤ b) (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    {X : A.Blk} (hX : X ∈ (tr.state y i).fg.tree) {k : Nat} (h1 : 1 ≤ k)
    (hlt : k < ((tr.state y i).fg.σ X.root).h) : tr.SignedRow H y i X fun a => a.h = k := by
  obtain ⟨hR, hG⟩ := h.certRows hr hst ht htb hi hy
  obtain ⟨-, -, -, -, Y, hY, hYX, a, ha, hGa, hah, -⟩ := hG.left hR hX h1 hlt
  exact ⟨Y, hY, hYX, a, ha, hah, hGa⟩

/-- A held chain has left the height of `E` with a row on the entry of `E`. -/
theorem left_row (h : FaultyFail tr H b)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    (ht : 0 ≤ t) (htb : t ≤ b) (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    {E W : A.Blk} (hE : E ∈ (tr.state y i).fg.tree) (hW : W ∈ (tr.state y i).fg.tree)
    (hEW : (tr.state y i).fg.Anc E W)
    (hlt : ((tr.state y i).fg.σ E.root).h < ((tr.state y i).fg.σ W.root).h) :
    tr.SignedRow H y i W fun a =>
      a.h = ((tr.state y i).fg.σ E.root).h ∧ a.T = ((tr.state y i).fg.σ E.root).Th :=
  have hG := h.certRows hr hst ht htb hi hy
  hG.2.left_row hG.1 hE hW hEW hlt

/-- The cached justified and finalized blocks are genesis or have a target vote. -/
theorem cache_row (h : FaultyFail tr H b)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    (ht : 0 ≤ t) (htb : t ≤ b) (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t) :
    ∀ X ∈ ({(tr.state y i).fg.J, (tr.state y i).fg.F} : Set A.Blk), X.root = P.genesisRoot ∨
      ∃ W ∈ (tr.state y i).fg.tree,
        tr.SignedRow H y i W fun a => a.T = X.root ∧ a.timeout = false :=
  have hG := h.certRows hr hst ht htb hi hy
  hG.2.cache_row hG.1

/-- **A high `Σ.J` is compatible with `B`** when no row signed while its signer was honest names a
high entry that conflicts with `B`. -/
theorem J_compatible_of_rows (h : FaultyFail tr H b)
    (hr : Growing.FGLocalRun A.genesisPayload H U tr.projFG) (hst : tr.StoresFG H)
    (ht : 0 ≤ t) (htb : t ≤ b) (hi : ∀ q < i, tr.time q ≤ t) (hy : y ∈ H t)
    {U' : Set A.Blk} (hU : Coherent U') (hsub : (tr.state y i).fg.tree ⊆ U') {B : A.Blk}
    (hgB : Anc U' (P.genesisBlock A.genesisPayload) B) {Hz : Nat}
    (hrow : ∀ E ∈ (tr.state y i).fg.tree, Hz + 1 ≤ ((tr.state y i).fg.σ E.root).h →
      ((tr.state y i).fg.σ E.root).Th = E.root → ¬ Compatible U' E B →
      ∀ W ∈ (tr.state y i).fg.tree, ∀ a ∈ W.fgPayload, a.T = E.root →
        ¬ ∃ j < i, tr.SignAt a.val j a ∧ a.val ∈ H (tr.time j))
    (hj : Hz + 1 ≤ (tr.state y i).fg.hj) : Compatible U' (tr.state y i).fg.J B :=
  have hG := h.certRows hr hst ht htb hi hy
  ProtocolBlocks.J_compatible_of_rows hG.1 hG.2 hU hsub hgB hrow hj

end FaultyFail

end Consensus.Goldilocks

end
