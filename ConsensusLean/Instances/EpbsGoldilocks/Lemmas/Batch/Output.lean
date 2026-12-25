module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Inclusion
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.FrameHeaders
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import Mathlib.Data.Finset.Max

/-! # The recorded prefix at a refined output read -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

/-- Unlike presentation, the raw output keeps the refined path from its anchor,
including a status already fixed at that anchor. -/
theorem outputHead_extends_anchor {sp : Goldilocks.AC.ACParams} {A : State sp.n}
    {Φ : Frame sp.n} {t : Time} (hF : Φ.F ∈ Φ.tree) :
    Extends Φ (AC.anchor sp A Φ t) (AC.outputHead sp A Φ t) := by
  obtain ⟨hB, hr⟩ := AC.beacon_spec (sp := sp) (AC.anchor_root (A := A) (t := t) hF)
  have he : (⟨(AC.beacon sp Φ (AC.anchor sp A Φ t)).root, (AC.anchor sp A Φ t).status⟩ : Node) =
      AC.anchor sp A Φ t := by rw [hr]
  nth_rw 1 [← he]
  exact headWalk_extends _ _ _ _ _ _ _ _ _ _ hB

/-- A candidate under the finalized root that is in both the record and the raw
head cannot be lost when the confirmed tip takes their deepest common prefix. -/
theorem extends_refinedTip_of_record_and_anchor {sp : Goldilocks.AC.ACParams}
    {A : State sp.n} {Φ : Frame sp.n} {t : Time} {x : Node}
    (hTree : Φ.tree.Finite) (hRoot : Set.InjOn (fun B : Beacon sp.n => B.root) Φ.tree)
    (hF : Φ.F ∈ Φ.tree) (hFx : Extends Φ ⟨Φ.F.root, .pending⟩ x)
    (hRec : Extends Φ x A.latestConfirmed) (hAnchor : Extends Φ x (AC.anchor sp A Φ t)) :
    Extends Φ x (AC.refinedTip sp A Φ t) := by
  let good := fun y => Extends Φ ⟨Φ.F.root, .pending⟩ y ∧
    Extends Φ y A.latestConfirmed ∧ Extends Φ y (AC.outputHead sp A Φ t)
  have hx : good x := ⟨hFx, hRec, hAnchor.trans (outputHead_extends_anchor hF)⟩
  obtain ⟨m, hm⟩ := Confirmation.deepest_exists hTree hx
    fun y hy => root_of_extends ⟨Φ.F, hF, rfl⟩ hy.1
  change Extends Φ x ((Confirmation.deepest Φ good).getD ⟨Φ.F.root, .pending⟩)
  rw [hm]
  exact Confirmation.extends_deepest hTree hRoot hm hx
    (extends_total hRoot hx.2.2 (Confirmation.deepest_spec hm).1.2.2)

/-- The first header that a test finds is the only one the test accepts. -/
private theorem find_header {n : Nat} {blocks : List (Beacon n)} {B : Beacon n}
    (unique : ∀ D ∈ blocks, ∀ C ∈ blocks, D.root = C.root → D = C) (hB : B ∈ blocks)
    {test : Beacon n → Bool} (ht : test B = true)
    (hr : ∀ C, test C = true → C.root = B.root) : blocks.find? test = some B := by
  cases he : blocks.find? test with
  | none => exact ((List.find?_eq_none.mp he B hB) ht).elim
  | some C =>
    rw [unique C (List.mem_of_find?_eq_some he) B hB (hr C (List.find?_some he))]

/-- Path collection keeps the beacon of a PENDING ancestor and the exact status
of a resolved ancestor. The frame supplies the edges; the retained headers supply
the lookup results, including the parent binding used to decode each status. -/
theorem mem_refinedPath_of_extends {n : Nat} {Φ : Frame n} {blocks : List (Beacon n)}
    (held : ∀ B ∈ Φ.tree, B ∈ blocks)
    (unique : ∀ B ∈ blocks, ∀ C ∈ blocks, B.root = C.root → B = C)
    {B : Beacon n} (hB : B ∈ Φ.tree) {status : Status} {tip : Node}
    (h : Extends Φ ⟨B.root, status⟩ tip) :
    ∃ observed, (status = .pending ∨ status = observed) ∧
      (B, observed) ∈ refinedPath blocks tip := by
  classical
  let count (C : Beacon n) := (blocks.filter fun D => decide (D.slot ≤ C.slot)).length
  have root_unique : Set.InjOn (fun C : Beacon n => C.root) Φ.tree :=
    fun _ hC _ hD he => unique _ (held _ hC) _ (held _ hD) he
  have step {C D : Beacon n} (hD : D ∈ blocks) (hCD : C.slot < D.slot) : count C < count D := by
    have hsub : (blocks.filter fun E => decide (E.slot ≤ C.slot)).Sublist
        (blocks.filter fun E => decide (E.slot ≤ D.slot)) :=
      List.monotone_filter_right _ fun E h => decide_eq_true ((of_decide_eq_true h).trans hCD.le)
    refine lt_of_le_of_ne hsub.length_le fun he => ?_
    have hmem : D ∈ blocks.filter (fun E => decide (E.slot ≤ C.slot)) :=
      hsub.eq_of_length he ▸ List.mem_filter.mpr ⟨hD, by simp⟩
    exact hCD.not_ge (of_decide_eq_true (List.mem_filter.mp hmem).2)
  have go (k : Nat) (C : Beacon n) (hC : C ∈ Φ.tree) (i : Status)
      (hk : count C ≤ k) (hc : Extends Φ ⟨B.root, status⟩ ⟨C.root, i⟩) :
      ∃ observed, (status = .pending ∨ status = observed) ∧
        (B, observed) ∈ refinedPath.collect blocks k ⟨C.root, i⟩ := by
    induction k generalizing C i with
    | zero =>
      have hm : C ∈ blocks.filter (fun D => decide (D.slot ≤ C.slot)) := by simp [held C hC]
      have hpos : 0 < count C := List.length_pos_of_mem hm
      omega
    | succ k ih =>
      have hfind : blocks.find? (fun D => D.root == C.root) = some C :=
        find_header unique (held C hC) (by simp) (fun _ hd => beq_iff_eq.mp hd)
      simp only [refinedPath.collect, hfind]
      let before := match C.parent.bind (fun p => blocks.find? (fun D =>
          D.root == p && D.slot < C.slot)) with
        | none => []
        | some D => refinedPath.collect blocks k ⟨D.root,
            if C.acPayload.parentPayload = some D.acPayload.bid.digest then .full else .empty⟩
      change ∃ observed, (status = .pending ∨ status = observed) ∧
        (B, observed) ∈ before ++ [(C, i)]
      have top (hr : B.root = C.root) (hs : status = .pending ∨ status = i) :
          ∃ observed, (status = .pending ∨ status = observed) ∧
            (B, observed) ∈ before ++ [(C, i)] := by
        obtain rfl := root_unique hB hC hr
        exact ⟨i, hs, List.mem_append_right _ (List.mem_singleton_self _)⟩
      have descend {D : Beacon n} {j : Status} (hD : D ∈ Φ.tree) (hbind : ChildBinds D C j)
          (hp : Extends Φ ⟨B.root, status⟩ ⟨D.root, j⟩) :
          ∃ observed, (status = .pending ∨ status = observed) ∧
            (B, observed) ∈ before ++ [(C, i)] := by
        have hf : blocks.find? (fun E => E.root == D.root && decide (E.slot < C.slot)) = some D :=
          find_header unique (held D hD) (by simp [hbind.2.1])
            (fun _ he => by simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using
              (show _ ∧ _ from Bool.and_eq_true_iff.mp he).1)
        have hd := step (held C hC) hbind.2.1
        obtain ⟨observed, hs, hm⟩ := ih D hD j (by omega) hp
        have hs' : (if C.acPayload.parentPayload = some D.acPayload.bid.digest then
            Status.full else Status.empty) = j := by
          cases j <;> simp_all [ChildBinds]
        simp only [before, hbind.1, Option.bind_some, hf, hs']
        exact ⟨observed, hs, List.mem_append_left _ hm⟩
      rcases hc.cases_tail with he | ⟨a, pre, edge⟩
      · exact top (congrArg Node.root he.symm) (Or.inr (congrArg Node.status he.symm))
      · obtain ⟨D, hD, hd, he | ⟨_, E, hE, hEr, hbind⟩⟩ := edge
        · have har : a.root = C.root := hd.symm.trans he.2.1.symm
          have has : a.status = .pending := he.1
          have hNode : a = ⟨C.root, .pending⟩ := by
            cases a; exact (Node.mk.injEq ..).mpr ⟨har, has⟩
          rw [hNode] at pre
          rcases pre.cases_tail with he' | ⟨a', pre', edge'⟩
          · exact top (congrArg Node.root he'.symm) (Or.inl (congrArg Node.status he'.symm))
          · obtain ⟨D', hD', hr, he' | ⟨_, E, hE, he', hbind⟩⟩ := edge'
            · exact (he'.2.2 rfl).elim
            · obtain rfl := root_unique hE hC he'
              have e : (⟨D'.root, a'.status⟩ : Node) = a' := by rw [hr]
              exact descend hD' hbind (by rw [e]; exact pre')
        · obtain rfl := root_unique hE hC hEr
          have e : (⟨D.root, a.status⟩ : Node) = a := by rw [hd]
          exact descend hD hbind (by rw [e]; exact pre)
  obtain ⟨C, hC, hr⟩ := root_of_extends ⟨B, hB, rfl⟩ h
  have he : (⟨C.root, tip.status⟩ : Node) = tip := by rw [hr]
  have hk : count C ≤ blocks.length := List.filter_sublist.length_le
  unfold refinedPath
  rw [← he]
  exact go _ C hC tip.status hk (he.symm ▸ h)

/-- The frame of a read is finite, with one block per root. -/
private theorem read_frame_finite_injOn {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams}
    {r : (epbsSystem ep V).Run} {v : V} {t : Time} :
    let Φ := Goldilocks.Node.frame (localAt ep r v t).node
    Φ.tree.Finite ∧ Set.InjOn (fun C : Beacon (Fintype.card V) => C.root) Φ.tree := by
  classical
  have hHeld := Family.frame_header_retained r v (((epbsSystem ep V).trace r).endCut t)
  exact ⟨(Finset.finite_toSet ((localAt ep r v t).node.ac.blocks.map Prod.fst).toFinset).subset
      fun C hC => List.mem_toFinset.mpr (hHeld C hC),
    fun C hC D hD => (Family.retained_headers r v _).2 C (hHeld C hC) D (hHeld D hD)⟩

/-- At an output cut with a matching record and anchor, a pending candidate appears
with the status chosen by the path; a resolved candidate keeps its exact status. -/
theorem onChain_of_record_and_anchor {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {v : V} {t : Time}
    {B : Beacon (Fintype.card V)} {status : Status}
    (h : let L := localAt ep r v t
      let Φ := Goldilocks.Node.frame L.node
      let x : Node := ⟨B.root, status⟩
      Φ.F ∈ Φ.tree ∧ B ∈ Φ.tree ∧
        Extends Φ ⟨Φ.F.root, .pending⟩ x ∧ Extends Φ x L.node.ac.latestConfirmed ∧
        Extends Φ x (AC.anchor (Family.params L) L.node.ac Φ L.time)) :
    ∃ observed, (status = .pending ∨ status = observed) ∧
      OnChain ep r .confirmed v t B observed := by
  classical
  obtain ⟨hF, hB, hFx, hRec, hAnchor⟩ := h
  let i := ((epbsSystem ep V).trace r).endCut t
  obtain ⟨hTree, hRoot⟩ := read_frame_finite_injOn (ep := ep) (r := r) (v := v) (t := t)
  exact mem_refinedPath_of_extends (Family.frame_header_retained r v i)
    (Family.retained_headers r v i).2 hB
    (extends_refinedTip_of_record_and_anchor hTree hRoot hF hFx hRec hAnchor)

/-- **The read from the locks.** A recorded node of `B` under the finalized root is on the
confirmed chain once it is in the domain, an unexpired stored lock is above it, and every
unexpired stored lock in the frame is on its line. A non-PENDING status is read exactly. -/
theorem onChain_of_locks {V : Type} [Fintype V] [DecidableEq V]
    {ep : EpbsParams} {r : (epbsSystem ep V).Run} {v : V} {t : Time}
    {B : Beacon (Fintype.card V)} {status : Status}
    (h : let L := localAt ep r v t
      let Φ := Goldilocks.Node.frame L.node
      let sp := Family.params L
      let b : Node := ⟨B.root, status⟩
      Φ.F ∈ Φ.tree ∧ B ∈ Φ.tree ∧ Extends Φ ⟨Φ.F.root, .pending⟩ b ∧
        Extends Φ b L.node.ac.latestConfirmed ∧ AC.domain sp L.node.ac Φ Φ.tree b ∧
        (∃ l ∈ L.node.ac.locks, sp.slot L.time ≤ l.expiry ∧ Extends Φ b l.target ∧
          ∃ C ∈ Φ.tree, C.root = l.target.root) ∧
        ∀ l ∈ L.node.ac.locks, sp.slot L.time ≤ l.expiry →
          (∃ C ∈ Φ.tree, C.root = l.target.root) →
          Extends Φ b l.target ∨ Extends Φ l.target b) :
    ∃ observed, (status = .pending ∨ status = observed) ∧
      OnChain ep r .confirmed v t B observed := by
  classical
  obtain ⟨hF, hB, hFx, hRec, hDom, ⟨l₀, hl₀, he₀, hbl₀, hr₀⟩, hAll⟩ := h
  obtain ⟨hTree, hRoot⟩ := read_frame_finite_injOn (ep := ep) (r := r) (v := v) (t := t)
  obtain ⟨l, hl, -, -, -, hbl⟩ := AC.exists_live hTree hRoot hl₀ he₀ hr₀ hDom hbl₀
  have hAnchor := AC.extends_anchor hTree hRoot
    (fun l hl => AC.live_comparable hRoot hAll hl) hl hbl
  exact onChain_of_record_and_anchor ⟨hF, hB, hFx, hRec, hAnchor⟩

end Consensus.EpbsGoldilocks

end
