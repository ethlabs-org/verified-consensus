module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.LocalRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Reset.CallStore
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.NetService
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.FG.Store.Certificates
public import ConsensusLean.Instances.Goldilocks.Milestones.Spec.Run.Growing.QuorumFacts
public import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Certificates
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Chains
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.LineViability
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

public section

/-! # The certificates and entries of the stores that honest nodes read agree

`CertsAgree` and `SameEntry` speak of the blocks that honest nodes hold on the FG projection of a
run. Here they are facts about the stores of the ePBS run itself: at a cut, before a call, and in
any smaller store that a node reads inside an event. They hold for every quorum rule. -/

namespace Consensus.EpbsGoldilocks

open Goldilocks Model Family FGProjection FGProjection.RunCuts

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- **A store that `y` reads while honest**: a reachable part of its store at a cut `n`, read at a
time `t ≤ b` that is not before the events up to `n`. -/
def HonestStore (r : (epbsSystem ep V).Run) (b : Time) {hn : 0 < (pubOf r.1).n}
    (st : Goldilocks.Store (sp ep r.1 hn).toParams (Header (Fintype.card V))) : Prop :=
  st.Reachable (epbsAC (sp ep r.1 hn)).genesisPayload ∧
    ∃ y n t, n ≤ r.2.events.length ∧ 0 ≤ t ∧ t ≤ b ∧ (∀ k < n, evtTime r k ≤ t) ∧
      r.2.point.HonestAt y t ∧ st.tree ⊆ (Reads.atCut r y n).node.fg.tree

theorem honestStore_iff {b : Time} {hn : 0 < (pubOf r.1).n}
    {st : Goldilocks.Store (sp ep r.1 hn).toParams (Header (Fintype.card V))} :
    HonestStore r b st ↔ st.Reachable (epbsAC (sp ep r.1 hn)).genesisPayload ∧
      ∃ y n t, n ≤ r.2.events.length ∧ 0 ≤ t ∧ t ≤ b ∧ (∀ k < n, evtTime r k ≤ t) ∧
        r.2.point.HonestAt y t ∧ st.tree ⊆ (Reads.atCut r y n).node.fg.tree := Iff.rfl

/-- **The certificates on the chains that honest nodes hold in the run agree.** `hn` says that there
is a validator; without one there is no trace. -/
def HeldCertsAgree (r : (epbsSystem ep V).Run) : Prop :=
  ∀ hn, CertsAgree (runTrace r.2 hn) (honestAt r.2) r.2.horizon

theorem heldCertsAgree_iff : HeldCertsAgree r ↔
    ∀ hn, CertsAgree (runTrace r.2 hn) (honestAt r.2) r.2.horizon := Iff.rfl

theorem HealthyFor.certsAgree {g : Time} (h : HealthyFor r g) : HeldCertsAgree r :=
  fun hn => (h.quorum hn).agree

/-- The FG state of the trace before event `n` is the node's store at cut `n`. -/
theorem trace_state (hn : 0 < (pubOf r.1).n) {y : V} {n : Nat}
    (hnl : n ≤ r.2.events.length) :
    ((runTrace r.2 hn).state (r.2.ownKey y) (offs r.2 hn n)).fg = (Reads.atCut r y n).node.fg := by
  have h1 := congrArg Prod.fst (projFG_state r.2 hn (r.2.ownKey y) (offs r.2 hn n))
  have h2 := congrArg Prod.fst (state_offs r.2 hn hnl (r.2.ownKey y))
  rw [show r.2.key (r.2.ownKey y) = y from r.2.key.apply_symm_apply y] at h2
  exact h1.symm.trans h2

/-- A block that `y` holds at cut `n`, while honest, is held on the trace before event `n`. -/
private theorem holdsBy_atCut (hn : 0 < (pubOf r.1).n) {b : Time} {y : V} {n : Nat} {t : Time}
    (hnl : n ≤ r.2.events.length) (h0 : 0 ≤ t) (htb : t ≤ b) (hle : ∀ k < n, evtTime r k ≤ t)
    (hy : r.2.point.HonestAt y t) {X : Beacon (Fintype.card V)}
    (hX : X ∈ (Reads.atCut r y n).node.fg.tree) :
    (runTrace r.2 hn).HoldsBy (honestAt r.2) b (r.2.ownKey y) (offs r.2 hn n) X := by
  refine ⟨t, h0, htb, fun q hq => ?_, (mem_honestAt r.2).2 ?_, (trace_state hn hnl).symm ▸ hX⟩
  · have hql : q < (cuts r.2 hn).length := by
      rw [cuts_length]; exact hq.trans_le (offs_mono r.2 hn hnl)
    have hc := List.getElem?_eq_getElem hql
    obtain ⟨-, hj, hqe, -⟩ := cuts_inv r.2 hn hc
    have he : (cuts r.2 hn)[q].1 < n := by
      by_contra! hge
      have := offs_mono r.2 hn hge
      omega
    have ht := hle _ he
    have hev := List.getElem?_eq_getElem (he.trans_le hnl)
    rw [time_of hc, evTime_of hev]
    simpa only [evtTime, Model.Run.cutTime, hev] using ht
  · rwa [show r.2.key (r.2.ownKey y) = y from r.2.key.apply_symm_apply y]

/-- **The certificates of two stores that honest nodes read agree.** -/
theorem HonestStore.agree {hn : 0 < (pubOf r.1).n} {b : Time}
    (h : CertsAgree (runTrace r.2 hn) (honestAt r.2) b)
    {st st' : Goldilocks.Store (sp ep r.1 hn).toParams (Header (Fintype.card V))}
    (hs : HonestStore r b st) (hs' : HonestStore r b st') : st.CertsAgreeWith st' := by
  obtain ⟨hR, y, n, t, hnl, h0, htb, hle, hy, hsub⟩ := hs
  obtain ⟨hR', z, m, u, hml, h0', hub, hle', hz, hsub'⟩ := hs'
  have hA : (Reads.atCut r y n).node.fg.CertsAgreeWith (Reads.atCut r z m).node.fg := by
    rw [← trace_state hn hnl, ← trace_state hn hml]
    exact ⟨fun hX hW => h.final
        (holdsBy_atCut hn hnl h0 htb hle hy (trace_state hn hnl ▸ hX))
        (holdsBy_atCut hn hml h0' hub hle' hz (trace_state hn hml ▸ hW)),
      fun hX hW => h.justified
        (holdsBy_atCut hn hnl h0 htb hle hy (trace_state hn hnl ▸ hX))
        (holdsBy_atCut hn hml h0' hub hle' hz (trace_state hn hml ▸ hW))⟩
  exact hA.of_subset hR hR' (reachable_atCut y n) (reachable_atCut z m) hsub hsub'

/-- **At a store that an honest node reads, held blocks on one entry have one rule.** -/
theorem HonestStore.sameEntryAs {hn : 0 < (pubOf r.1).n} {b : Time}
    (h : SameEntry (runTrace r.2 hn) (honestAt r.2) b)
    {st : Goldilocks.Store (sp ep r.1 hn).toParams (Header (Fintype.card V))}
    (hs : HonestStore r b st) {W : Beacon (Fintype.card V)} (hW : W ∈ st.tree) :
    st.SameEntryAs W := by
  obtain ⟨hR, y, n, t, hnl, h0, htb, hle, hy, hsub⟩ := hs
  have hR' := reachable_atCut (r := r) y n
  have hcoh := (Store.accepted_tree _ _ _ _ hR').2.1
  have hσ {X : Beacon (Fintype.card V)} (hX : X ∈ st.tree) :
      st.σ X.root = (Reads.atCut r y n).node.fg.σ X.root :=
    ProtocolBlocks.σ_eq_of_mem hR hR' hcoh.1 hsub (fun _ h => h) hX (hsub hX)
  refine Store.sameEntryAs_iff.2 fun X hX he hT S D E hS => ?_
  rw [hσ hX, hσ hW] at he hT
  rw [hσ hX] at hS
  rw [hσ hW]
  have key := h (holdsBy_atCut hn hnl h0 htb hle hy (hsub hX))
    (holdsBy_atCut hn hnl h0 htb hle hy (hsub hW))
  rw [trace_state hn hnl] at key
  exact key he hT S D E hS

/-- The store at a cut. -/
theorem honestStore_atCut {b : Time} {hn : 0 < (pubOf r.1).n} {y : V} {n : Nat} {t : Time}
    (hnl : n ≤ r.2.events.length) (h0 : 0 ≤ t) (htb : t ≤ b) (hle : ∀ k < n, evtTime r k ≤ t)
    (hy : r.2.point.HonestAt y t) : HonestStore r b (hn := hn) (Reads.atCut r y n).node.fg :=
  ⟨reachable_atCut y n, y, n, t, hnl, h0, htb, hle, hy, fun _ h => h⟩

/-- **The replayed store before a call**, of a node honest at the event. -/
theorem honestStore_beforeCall (hv : (epbsSystem ep V).Valid r) {b : Time}
    {hn : 0 < (pubOf r.1).n} {y : V} {i : Nat} (hi : i < r.2.events.length)
    (hib : evtTime r i ≤ b) (hy : r.2.point.HonestAt y (evtTime r i)) (p : Nat) :
    HonestStore r b (hn := hn) (fgBeforeCall r y i p) := by
  have laws := (sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  refine ⟨reachable_fgBeforeCall y i p, y, i + 1, evtTime r i, hi, ?_, hib, fun k hk => ?_, hy,
    (fgBeforeCall_tree_bounds y i p).2⟩
  · exact laws.cutTime_zero ▸ laws.cutTime_mono 0 (i + 1) (Nat.zero_le _) hi
  · exact laws.cutTime_mono (k + 1) (i + 1) (by omega) hi

/-- **The certificates of two call stores agree**, for readers honest at their events. -/
theorem HeldCertsAgree.beforeCall (h : HeldCertsAgree r) (hv : (epbsSystem ep V).Valid r)
    {x y : V} {i j : Nat} (hi : i < r.2.events.length) (hx : r.2.point.HonestAt x (evtTime r i))
    (hj : j < r.2.events.length) (hy : r.2.point.HonestAt y (evtTime r j)) (p q : Nat) :
    (fgBeforeCall r x i p).CertsAgreeWith (fgBeforeCall r y j q) :=
  have laws := (sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hn : 0 < (pubOf r.1).n := Fintype.card_pos_iff.mpr ⟨x⟩
  (honestStore_beforeCall hv (hn := hn) hi (laws.cutTime_le_horizon (i + 1) hi) hx p).agree (h hn)
    (honestStore_beforeCall hv hj (laws.cutTime_le_horizon (j + 1) hj) hy q)

end Consensus.EpbsGoldilocks

end
