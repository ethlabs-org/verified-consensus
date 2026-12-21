module
public import ConsensusLean.Instances.Goldilocks.DynastyRule.Rule
public import ConsensusLean.ProtocolBlocks.Lemmas.FGDynasty.Rule

public section

/-! # The rule is today's dynasty

`quorum_eq`: `DynastyRule.quorum`, defined on the stock transition alone, equals the rule read from
today's registry replay, whatever its epoch clock. -/

namespace Consensus.Valset

private theorem fold_range {n : Nat} (N : Nat) : ∀ (L : CommittedLog) (k : Nat) (s : MemberState n),
    k + L.length ≤ N →
    (L.zipIdx k).foldl (fun s (p : Entry × Nat) =>
      if p.2 ∈ Finset.range N then memberStep s p.1 else s) s = L.foldl memberStep s
  | [], _, _, _ => rfl
  | e :: L, k, s, h => by
    simp only [List.length_cons] at h
    rw [List.zipIdx_cons, List.foldl_cons, List.foldl_cons,
      ite_eq_left (Finset.mem_range.mpr (by omega : k < N)), fold_range N L (k + 1) _ (by omega)]

private theorem fold_requests {n : Nat} : ∀ (L : CommittedLog) (s : MemberState n),
    L.foldl memberStep s = (L.filterMap requestTx).foldl
      (fun s x => match Request.decode n x with
        | some q => applyRequest s q
        | none => s) s
  | [], _ => rfl
  | .request x t :: L, s => by
    rw [List.foldl_cons, fold_requests L]; rfl
  | .handoff _ _ :: L, s => by
    rw [List.foldl_cons, fold_requests L]; rfl

/-- Canonical membership of a whole log weighs its requests. -/
theorem members_eq (n : Nat) (L : CommittedLog) :
    membersOn (n := n) L (Finset.range L.length) = weightsOf n (L.filterMap requestTx) := by
  exact congrArg Prod.fst ((fold_range L.length L 0 _ (by omega)).trans (fold_requests L _))

end Consensus.Valset

namespace Consensus.Goldilocks.DynastyRule
open TableRule
open FG Dynasty

variable (gp : FG.FGParams) (epochOf : Nat → Nat)

/-- A table as today's snapshot. -/
def Capture.snapshot (n : Nat) (C : Capture) : Snapshot (Fin n) := ⟨C.index, C.block, C.weights n⟩

theorem Capture.snapshot_weights (n : Nat) (C : Capture) :
    (C.snapshot n).weights = C.weights n := by rfl

theorem Capture.snapshot_root (n : Nat) (C : Capture) :
    (C.snapshot n).captureRoot = C.block := by rfl

/-- What the two replays of one chain have in common. -/
structure Same (c : List (FG.FGBlock gp.n)) (s : Dynasty.ChainState gp.n CanonApp)
    (p : FG.ChainState gp.n × Tables) : Prop where
  state : p.1 = { s.toChainState with chain := c }
  previous : p.2.previous.snapshot gp.n = s.cfg.previous
  current : p.2.current.snapshot gp.n = s.cfg.current
  next : p.2.next.snapshot gp.n = s.cfg.next
  index : s.cfg.next.index = s.cfg.dynasty + 1
  start : p.2.start = s.cfg.startSlot
  slots : ∀ r, slotOf c r = s.slots r
  log : s.cfg.app.log.filterMap Valset.requestTx = txs c

private theorem passes_iff {c : List (FG.FGBlock gp.n)} {s : Dynasty.ChainState gp.n CanonApp}
    {p : FG.ChainState gp.n × Tables} (h : Same gp c s p) (A : Finset (Fin gp.n)) :
    p.2.Passes A ↔ dualQuorum s.cfg A := by
  simp only [Tables.Passes, Tables.installed, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  unfold dualQuorum
  rw [← h.previous, ← h.current]
  rfl

private theorem slotOf_snoc {n : Nat} (c : List (FG.FGBlock n)) (B : FG.FGBlock n) (r : Nat) :
    slotOf (c ++ [B]) r = if B.root = r then B.slot else slotOf c r := by
  unfold slotOf
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
  by_cases h : B.root = r <;> simp [h]

private theorem log_step (a : CanonApp) (B : Dynasty.FGBlock gp.n) (s : FG.ChainState gp.n)
    {c : List (FG.FGBlock gp.n)} (h : a.log.filterMap Valset.requestTx = txs c) :
    ((canonicalRegistry gp.n epochOf).update a B s).log.filterMap Valset.requestTx =
      txs (c ++ [B.toFGBlock]) := by
  change (a.log ++ _).filterMap _ = _
  rw [List.filterMap_append, h, txs, txs, List.flatMap_append, List.flatMap_singleton,
    List.filterMap_map]
  congr 1
  exact List.filterMap_some

private theorem run_snoc (c : List (FG.FGBlock gp.n)) (B : FG.FGBlock gp.n) :
    run gp (c ++ [B]) = (run gp c).bind fun s =>
      (({ gp with quorum := s.2.rule } : FG.FGParams).stateTransition s.1 B).map
        fun σ' => (σ', s.2.rotate s.1 σ') := by
  unfold run
  rw [List.foldl_append]
  rfl

/-- **The two replays agree on every chain**: both refuse it, or both accept it with the same
state and the same tables, by number, capture block and weights. -/
theorem same (c : List (Dynasty.FGBlock gp.n)) :
    (∃ (s : Dynasty.ChainState gp.n CanonApp) (p : FG.ChainState gp.n × Tables),
      replay (canon gp epochOf) c = some s ∧ run gp (c.map (·.toFGBlock)) = some p ∧
      Same gp (c.map (·.toFGBlock)) s p) ∨
    (replay (canon gp epochOf) c = none ∧ run gp (c.map (·.toFGBlock)) = none) := by
  induction c using List.reverseRecOn with
  | nil => exact Or.inl ⟨_, _, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩⟩
  | append_singleton c B ih =>
    rw [replay_append, List.map_append, List.map_singleton, run_snoc]
    rcases ih with ⟨s, ⟨σ, T⟩, hs, hp, h⟩ | ⟨hs, hp⟩
    swap
    · rw [hs, hp]; exact Or.inr ⟨rfl, rfl⟩
    obtain rfl : σ = { s.toChainState with chain := c.map (·.toFGBlock) } := h.state
    rw [hs, hp]
    have hQ : T.rule.On (c.map (·.toFGBlock)) = dualQuorum s.cfg :=
      funext fun A => propext (decide_eq_true_iff.trans (passes_iff gp h A))
    have key := transition_eq gp epochOf s B (c.map (·.toFGBlock)) T.rule hQ
    simp only [Option.bind_some]
    rw [key]
    cases ht : stateTransition (canon gp epochOf) s B with
    | none => exact Or.inr ⟨ht, rfl⟩
    | some t =>
      left
      have hts := stateTransition_latest _ ht
      obtain ⟨-, he⟩ := (stateTransition_eq_some _).mp ht
      have hslots : t.slots = Function.update s.slots B.root B.slot := by rw [← he]
      have hslot : ∀ r, slotOf (c.map (·.toFGBlock) ++ [B.toFGBlock]) r = t.slots r := by
        intro r
        rw [slotOf_snoc, hslots, h.slots]
        by_cases hr : B.root = r
        · subst hr; simp
        · rw [ite_eq_right hr, Function.update_of_ne (Ne.symm hr)]
      have hcfg : t.cfg = rotate (canonicalRegistry gp.n epochOf) s t.toChainState B t.slots := by
        rw [← he]
      have hl := log_step gp epochOf s.cfg.app B t.toChainState h.log
      have hstart := h.start
      dsimp only at hstart
      have hpop : ((canonicalRegistry gp.n epochOf).pop
          ((canonicalRegistry gp.n epochOf).update s.cfg.app B t.toChainState)).log.filterMap
            Valset.requestTx = txs (c.map (·.toFGBlock) ++ [B.toFGBlock]) := by
        change (_ ++ [Valset.Entry.handoff _ _]).filterMap _ = _
        rw [List.filterMap_append, hl]
        simp [Valset.requestTx]
      by_cases hr : s.h < t.h ∧ 0 < t.hF ∧ s.cfg.startSlot ≤ t.slots t.F
      · have hC := hcfg.trans (ite_eq_left hr)
        have hr' : s.h < t.h ∧ 0 < t.hF ∧
            T.start ≤ slotOf (c.map (·.toFGBlock) ++ [B.toFGBlock]) t.F := by
          rw [hstart, hslot]; exact hr
        refine ⟨t, (_, ⟨T.current, T.next, ⟨T.next.index + 1, t.L,
          txs (c.map (·.toFGBlock) ++ [B.toFGBlock])⟩, t.s⟩), ht,
          congrArg some (Prod.ext rfl (ite_eq_left hr')), ?_⟩
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, hslot, ?_⟩
        · rw [hC]; exact h.current
        · rw [hC]; exact h.next
        · rw [hC]
          have hi : T.next.index = s.cfg.dynasty + 1 :=
            (congrArg Snapshot.index h.next).trans h.index
          have hw := Valset.members_eq gp.n ((canonicalRegistry gp.n epochOf).pop
            ((canonicalRegistry gp.n epochOf).update s.cfg.app B t.toChainState)).log
          rw [hpop] at hw
          have hcap : (canonicalRegistry gp.n epochOf).capture ((canonicalRegistry gp.n epochOf).pop
              ((canonicalRegistry gp.n epochOf).update s.cfg.app B t.toChainState)) =
              Valset.weightsOf gp.n (txs (c.map (·.toFGBlock) ++ [B.toFGBlock])) := by
            rw [← hw]
            change Valset.membersOn _ (Finset.range _) = Valset.membersOn _ (Finset.range _)
            congr 2
            exact (List.length_append (bs := [Valset.Entry.handoff _ _])).symm
          change (⟨T.next.index + 1, t.L, Valset.weightsOf gp.n _⟩ : Snapshot (Fin gp.n)) =
            ⟨s.cfg.dynasty + 2, B.root, _⟩
          rw [hcap, hi, hts.1]
        · rw [hC]
        · rw [hC]; exact hts.2
        · rw [hC]; exact hpop
      · have hC := hcfg.trans (ite_eq_right hr)
        have hr' : ¬ (s.h < t.h ∧ 0 < t.hF ∧
            T.start ≤ slotOf (c.map (·.toFGBlock) ++ [B.toFGBlock]) t.F) := by
          rw [hstart, hslot]; exact hr
        refine ⟨t, (_, T), ht, congrArg some (Prod.ext rfl (ite_eq_right hr')), ?_⟩
        exact ⟨rfl, by rw [hC]; exact h.previous, by rw [hC]; exact h.current,
          by rw [hC]; exact h.next, by rw [hC]; exact h.index, by rw [hC]; exact h.start, hslot,
          by rw [hC]; exact hl⟩

/-- **The new rule is today's rule**, at every epoch clock. -/
theorem quorum_eq : quorum gp = dynastyQuorum gp epochOf := by
  have hpass : (quorum gp).pass = (dynastyQuorum gp epochOf).pass := by
    funext c A
    have hc : (c.map liftBlock).map (·.toFGBlock) = c := by
      rw [List.map_map]; exact List.map_id c
    unfold quorum dynastyQuorum installedCfg
    dsimp only
    rcases same gp epochOf (c.map liftBlock) with ⟨s, p, hs, hp, h⟩ | ⟨hs, hp⟩
    · rw [hc] at hp h
      rw [hp, show replay _ _ = some s from hs]
      exact decide_eq_decide.mpr (passes_iff gp h A)
    · rw [hc] at hp
      rw [hp, show replay _ _ = none from hs]
      rfl
  cases h1 : quorum gp
  cases h2 : dynastyQuorum gp epochOf
  simp only [h1, h2] at hpass
  subst hpass
  rfl

end Consensus.Goldilocks.DynastyRule
end
