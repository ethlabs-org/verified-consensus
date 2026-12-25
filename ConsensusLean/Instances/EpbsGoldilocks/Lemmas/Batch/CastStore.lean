module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.TallyFrames
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.WriteRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelay
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The store behind a cast

A HEAD cast reads the erased frame of the voter's store at the call, inside a node event. This
file names that store: a reachable store with bound parent edges whose erased frame is the
cast's frame, between the voter's stores at the cuts before and after the event
(`castStore_of_cast`). Store obligations of the next-slot vote step (the FG reset obligations
H1/H2) are stated for such a store. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks Model Wire

section Store

variable {P : Goldilocks.Params} {ACP : Type} {acp₀ : ACP} {st st' : Goldilocks.Store P ACP}

/-- **Ancestry in a larger store between blocks of a reachable smaller store is ancestry in the
smaller store.** -/
theorem Store.anc_of_sub (hr : st.Reachable acp₀) (hr' : st'.Reachable acp₀)
    (hsub : st.tree ⊆ st'.tree) {X Y : NodeBlock P ACP} (hY : Y ∈ st.tree)
    (h : st'.Anc X Y) : st.Anc X Y := by
  have hcoh := (Store.accepted_tree P ACP acp₀ st' hr').2.1.1
  induction h with
  | refl => exact .refl
  | @tail W Z _ he ih =>
    obtain ⟨hW, -, hp⟩ := he
    obtain ⟨Q, hQ, hQr⟩ := Store.parent_held hr hY hp
    obtain rfl : Q = W := hcoh (hsub hQ) hW hQr
    exact (ih hQ).tail ⟨hQ, hY, hp⟩

/-- **A block's FG state agrees between a reachable store and a larger one.** -/
theorem Store.σ_of_sub (hr : st.Reachable acp₀) (hr' : st'.Reachable acp₀)
    (hsub : st.tree ⊆ st'.tree) {B : NodeBlock P ACP} (hB : B ∈ st.tree) :
    st.σ B.root = st'.σ B.root := by
  have hchain := (Store.accepted_tree P ACP acp₀ st hr).2.2.2 B hB
  clear hB
  induction hchain with
  | refl =>
    rw [show (P.genesisBlock acp₀).root = P.genesisRoot from rfl, Store.Reachable.σ_genesis hr,
      Store.Reachable.σ_genesis hr']
  | @tail W C _ he ih =>
    obtain ⟨hW, hC, hp⟩ := he
    obtain ⟨-, -, -, hs⟩ := Store.Reachable.step_σ hr hC hp
    obtain ⟨-, -, -, hs'⟩ := Store.Reachable.step_σ hr' (hsub hC) hp
    rw [ih] at hs
    exact Option.some.inj (hs.symm.trans hs')

end Store

namespace Family

variable {ep : EpbsParams} {p : Public}

/-- A store explains the frame of a tally, between `P0`'s and `L`'s stores. -/
def CastStoreOK (P0 L : Local ep p) (q : Tally p.n) : Prop :=
  ∃ st : Goldilocks.Store (params L).toParams (Header p.n),
    st.Reachable (epbsAC (params L)).genesisPayload ∧ BoundTree st.tree ∧
    q.frame = eraseFrame st.toFrame ∧ P0.node.fg.tree ⊆ st.tree ∧ st.tree ⊆ L.node.fg.tree ∧
    L.node.fg.Anc st.F L.node.fg.F

/-- **The cast stores of the tallies appended since `P0`**: each emitting one is explained by a
store between `P0`'s and `L`'s, and the store grew. -/
def CastStores (P0 L : Local ep p) : Prop :=
  P0.node.fg.tree ⊆ L.node.fg.tree ∧ L.node.fg.Anc P0.node.fg.F L.node.fg.F ∧
    ∃ qs, L.node.ac.tallies = qs ++ P0.node.ac.tallies ∧
      ∀ q ∈ qs, q.emittedHead ≠ none → CastStoreOK P0 L q

private theorem CastStores.trans {P0 L U : Local ep p} (h₁ : CastStores P0 L)
    (h₂ : CastStores L U) : CastStores P0 U := by
  obtain ⟨hT, hF, qs, hqs, hq⟩ := h₁
  obtain ⟨hT', hF', qs', hqs', hq'⟩ := h₂
  refine ⟨hT.trans hT', (Goldilocks.Anc.mono hT' hF).trans hF', qs' ++ qs,
    by rw [hqs', hqs, List.append_assoc], fun q hm he => ?_⟩
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨st, h1, h2, h3, h4, h5, h6⟩ := hq' q hm he
    exact ⟨st, h1, h2, h3, hT.trans h4, h5, h6⟩
  · obtain ⟨st, h1, h2, h3, h4, h5, h6⟩ := hq q hm he
    exact ⟨st, h1, h2, h3, h4, h5.trans hT', (Goldilocks.Anc.mono hT' h6).trans hF'⟩

/-- A change that grows the store and prepends no emitting tally. -/
private theorem castStores_keep {L U : Local ep p} (hT : L.node.fg.tree ⊆ U.node.fg.tree)
    (hF : U.node.fg.Anc L.node.fg.F U.node.fg.F) {qs : List (Tally (params L).n)}
    (ht : U.node.ac.tallies = qs ++ L.node.ac.tallies) (hq : ∀ q ∈ qs, q.emittedHead = none) :
    CastStores L U :=
  ⟨hT, hF, qs, ht, fun q hm he => absurd (hq q hm) he⟩

/-- An AC call appends tallies explained by the node's store. -/
private theorem castStores_acCall {L U : Local ep p} (hn : AC.NodeChain L.node) (t : Time)
    (c : (epbsAC (params L)).Call) (hU : U.node = (Goldilocks.Node.acCall L.key L.node t c).1) :
    CastStores L U := by
  obtain ⟨hr, hb, -, -⟩ := AC.nodeChain_iff.mp hn
  obtain ⟨qs, hqs, hf⟩ := AC.tallyFrames_iff.mp <|
    AC.tallyFrames_step (t := t) L.node.ac (Goldilocks.Node.frame L.node) L.key c
  have hfg : U.node.fg = L.node.fg := by rw [hU]; rfl
  have hT : L.node.fg.tree ⊆ U.node.fg.tree := by rw [hfg]
  have hF : U.node.fg.Anc L.node.fg.F U.node.fg.F := by rw [hfg]; exact .refl
  exact ⟨hT, hF, qs, by rw [hU]; exact hqs,
    fun q hm _ => ⟨L.node.fg, hr, hb, hf q hm, subset_rfl, hT, hF⟩⟩

/-- **`CastStores` lifts through node events.** -/
private theorem castStores_step (P0 : Local ep p) (ok : Object p.n → Prop) (G : Time → Prop) :
    NodeStepOn (ep := ep) ok G (CastStores P0) := by
  refine ⟨fun L U _ _ hq _ hn => ?_, fun L U _ _ hq _ hf ⟨tal, dec, rcp, inp, blk, ha⟩ => ?_,
    fun L m hn _ hq _ _ => ?_, fun L B hn _ hq _ hbind => ?_, fun L a hn _ hq _ => ?_,
    fun L t hn _ hq _ => ?_⟩
  · exact hq.trans (castStores_keep (qs := []) (by rw [hn]) (by rw [hn]; exact .refl)
      (by rw [hn]; rfl) (List.forall_mem_nil _))
  · refine hq.trans (castStores_keep (by rw [hf]) (by rw [hf]; exact .refl) (by rw [ha])
      fun q hm => ?_)
    obtain ⟨q₀, -, rfl⟩ := List.mem_map.mp hm
    rfl
  · exact hq.trans (castStores_acCall hn L.time (.message m) rfl)
  · show CastStores P0 {L with node := (Goldilocks.Node.onBlock L.key L.node L.time B).1}
    unfold Goldilocks.Node.onBlock
    split
    · exact hq
    split
    · exact hq
    · rename_i fg' hfg
      have hr := (AC.nodeChain_iff.mp hn).1
      have hT : fg'.tree = insert B L.node.fg.tree :=
        (Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).1 B fg' hfg
      have hs := (Goldilocks.Store.accept_is_frame_step _ _ _ L.node.fg hr).1 B fg' hfg
      have hL : CastStores L {L with node := {L.node with fg := fg'}} :=
        castStores_keep (qs := []) (hT.symm ▸ Set.subset_insert _ _)
          (Goldilocks.Anc.mono (fun X hX => hT.symm ▸ hX.imp_right And.left) hs.F_anc_F') rfl
          (List.forall_mem_nil _)
      exact (hq.trans hL).trans
        (castStores_acCall (AC.nodeChain_fgBlock hn hfg hbind) L.time (.block B) rfl)
  · have hr := (AC.nodeChain_iff.mp hn).1
    have hF : (L.node.fg.onAttestation a).F = L.node.fg.F := congrArg (·.F)
      ((Goldilocks.Store.accept_is_frame_step _ _ _ L.node.fg hr).2 a)
    exact hq.trans (castStores_keep (qs := [])
      ((Goldilocks.Store.tree_grows _ _ _ L.node.fg hr).2 a).ge (hF ▸ .refl) rfl
      (List.forall_mem_nil _))
  · exact hq.trans (castStores_acCall hn t .tick rfl)

variable {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **The store behind a cast.** A HEAD that `v` emits at event `j` reads the erased frame of a
reachable store with bound parent edges, between `v`'s stores at the cuts around the event. -/
theorem castStore_of_cast {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    ∃ st : Goldilocks.Store (params (Reads.atCut r v (j + 1))).toParams
        (Header (Fintype.card V)),
      st.Reachable (epbsAC (params (Reads.atCut r v (j + 1)))).genesisPayload ∧
      BoundTree st.tree ∧ q.frame = eraseFrame st.toFrame ∧
      (Reads.atCut r v j).node.fg.tree ⊆ st.tree ∧
      st.tree ⊆ (Reads.atCut r v (j + 1)).node.fg.tree ∧
      (Reads.atCut r v (j + 1)).node.fg.Anc st.F (Reads.atCut r v (j + 1)).node.fg.F := by
  have hnr : ∀ t, r.2.events[j]? ≠ some (.restart v t) := by
    intro t he
    obtain ⟨-, hn⟩ := Compat.atCut_succ_restart he
    have htal : (Reads.atCut r v (j + 1)).node.ac.tallies =
        [] ++ (Reads.atCut r v j).node.ac.tallies := by rw [hn]; rfl
    exact absurd ((mem_talliesAt_of_append htal).mp hq) (List.not_mem_nil)
  have hS := nodeStepOn_succ r (castStores_step (Reads.atCut r v j) _ fun _ => True) v j
    (fun _ _ _ _ => ⟨trivial, trivial⟩) hnr
    ⟨fun _ h => h, .refl, [], rfl, List.forall_mem_nil _⟩
  obtain ⟨-, -, qs, hqs, hc⟩ := hS
  exact hc q ((mem_talliesAt_of_append hqs).mp hq) (by rw [hh]; nofun)

/-- **The cast store inside the next cut's store**, in the form of the FG reset obligations at a
bounded store: ancestry and FG states agree with the cut store on the cast store's blocks. -/
theorem castStore_in_cut {v : V} {j : Nat} {q : Tally (Fintype.card V)}
    (hq : q ∈ Reads.talliesAt r v j) {h : HeadVote (Fintype.card V)}
    (hh : q.emittedHead = some h) :
    let L := Reads.atCut r v (j + 1)
    ∃ st : Goldilocks.Store (params L).toParams (Header (Fintype.card V)),
      st.Reachable (epbsAC (params L)).genesisPayload ∧ BoundTree st.tree ∧
      q.frame = eraseFrame st.toFrame ∧ (Reads.atCut r v j).node.fg.tree ⊆ st.tree ∧
      st.tree ⊆ L.node.fg.tree ∧ L.node.fg.Anc st.F L.node.fg.F ∧
      (∀ X ∈ st.tree, ∀ Y ∈ st.tree, L.node.fg.Anc X Y → st.Anc X Y) ∧
      ∀ B ∈ st.tree, st.σ B.root = L.node.fg.σ B.root := by
  intro L
  obtain ⟨st, hr, hb, hf, hlo, hhi, hFF⟩ := castStore_of_cast hq hh
  have hr' := (AC.nodeChain_iff.mp (nodeChain_atCut r v (j + 1))).1
  exact ⟨st, hr, hb, hf, hlo, hhi, hFF, fun _ _ _ hY h => Store.anc_of_sub hr hr' hhi hY h,
    fun _ hB => Store.σ_of_sub hr hr' hhi hB⟩

end Family

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- The voter's store after an honest HEAD cast holds no block of a later slot than the HEAD:
the cast is before the next slot, and so are all of the voter's earlier ticks and deliveries. -/
theorem castCut_slot_le (hv : (epbsSystem ep V).Valid r) {y : V} {j : Nat}
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r y j)
    {h : HeadVote (Fintype.card V)} (hh : q.emittedHead = some h) :
    ∀ B ∈ (Reads.atCut r y (j + 1)).node.fg.tree, B.slot ≤ h.slot := by
  obtain ⟨⟨-, hjl, -⟩, -, -, hhi⟩ := head_cast_sends hv hq hh
  refine (AC.lockSlot_iff.mp (Family.lockSlot_atCut r hv y hjl h.slot fun k hk e he _ _ => ?_)).1
  have hle := evtTime_mono hv (Nat.le_of_lt_succ hk) hjl
  rw [evtTime_of_getElem he] at hle
  have := r.1.ΔAC_pos
  push_cast
  linarith

end Consensus.EpbsGoldilocks

end
