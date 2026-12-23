module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.WrapLog
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.PendingRun
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Forwarding
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AttestDuty
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Handlers
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Entries
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.TreeConsistent
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LocalStep

public section

/-! # Every stored non-genesis block has a wrapper

A node stores a block only by accepting it from a processed item object, and then queues a signed
`forward` wrapper for it, carrying its wrapper of the parent; the parent is stored, so by the same
fact it has a wrapper unless it is genesis. So at every cut every stored block other than genesis
has an entry in the node's wrapper map (`TreeWrapped`, `treeWrapped_atCut`). -/

namespace Consensus.EpbsGoldilocks.Family

open Wire

variable {ep : EpbsParams} {p : Model.Public}

/-- Every stored block other than genesis has a wrapper entry. -/
def TreeWrapped (L : Local ep p) : Prop :=
  ∀ ρ X, L.node.fg.blocks ρ = some X → ρ ≠ ep.genesisRoot → ∃ W, (ρ, W) ∈ L.wrappers

theorem treeWrapped_iff (L : Local ep p) : TreeWrapped L ↔
    ∀ ρ X, L.node.fg.blocks ρ = some X → ρ ≠ ep.genesisRoot → ∃ W, (ρ, W) ∈ L.wrappers :=
  Iff.rfl

theorem TreeWrapped.of_sub {L U : Local ep p} (h : TreeWrapped L)
    (hb : ∀ ρ, U.node.fg.blocks ρ = L.node.fg.blocks ρ) (hw : L.wrappers ⊆ U.wrappers) :
    TreeWrapped U := fun ρ X hX hg => (h ρ X ((hb ρ).symm.trans hX) hg).imp fun _ h => hw h

private theorem lookup_isSome {β : Type} :
    ∀ (l : List (Nat × β)) {a : Nat} {b : β}, (a, b) ∈ l → (l.lookup a).isSome
  | [], _, _, h => by cases h
  | (k, v) :: l, a, b, h => by
    simp only [List.lookup]
    split
    · rfl
    · rename_i hk
      rcases List.mem_cons.mp h with h | h
      · cases h; simp at hk
      · exact lookup_isSome l h

private theorem queueAccepted_sub (L : Local ep p) (o : Object p.n)
    (W : List (Nat × Object p.n) × List (Forward p.n)) (B : Beacon p.n) :
    W.1 ⊆ (queueAccepted L o W B).1 := by
  unfold queueAccepted
  dsimp only
  split
  · exact List.Subset.refl _
  · exact fun x hx => List.mem_cons_of_mem _ hx

/-- Publishing a block call keeps `TreeWrapped`: an accepted block gets its wrapper, since its
parent is stored and so has one, unless it is genesis. -/
theorem TreeWrapped.publish_onBlock {L : Local ep p} (h : TreeWrapped L) (o : Object p.n)
    (B : Beacon p.n) :
    TreeWrapped (publish L (some o) (Goldilocks.Node.onBlock L.key L.node L.time B)) := by
  classical
  unfold Goldilocks.Node.onBlock
  split
  · exact h.of_sub (fun _ => rfl) (List.Subset.refl _)
  split
  · exact h.of_sub (fun _ => rfl) (List.Subset.refl _)
  · rename_i fg' hfg
    intro ρ X hX hg
    change fg'.blocks ρ = some X at hX
    change ∃ W, (ρ, W) ∈ (queueAccepted L o (L.wrappers, L.forwards) B).1
    rw [onBlock_blocks_apply hfg ρ] at hX
    split_ifs at hX with hρ
    · subst hρ
      obtain ⟨pr, σ', hp, -, hpr, -⟩ := Goldilocks.Store.onBlock_eq_some hfg
      unfold queueAccepted
      simp only [hp]
      by_cases hpg : pr = ep.genesisRoot
      · simp only [hpg, ite_true]
        exact ⟨_, List.mem_cons_self⟩
      · simp only [hpg, ite_false]
        obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hpr
        obtain ⟨W, hW⟩ := h pr P hP hpg
        obtain ⟨W', hl⟩ := Option.isSome_iff_exists.mp (lookup_isSome _ hW)
        simp only [hl, Option.map_some]
        exact ⟨_, List.mem_cons_self⟩
    · exact (h ρ X hX hg).imp fun _ hw => queueAccepted_sub L o _ B hw

/-- **Every step of the node keeps `TreeWrapped`**: an accepted block gets a wrapper, and no step
drops one. -/
private theorem treeWrapped_inv : DutyInv (ep := ep) (p := p) AnyObj TreeWrapped where
  pending _ _ _ := trivial
  own s h := by cases s <;> exact h
  step {L _} s h := by
    cases s with
    | attestation o a =>
      exact h.of_sub (fun ρ => congrFun (Goldilocks.Store.onAttestation_fields L.node.fg a).1 ρ)
        (List.Subset.refl _)
    | message origin m =>
      refine h.of_sub (fun _ => rfl) ?_
      cases origin <;> exact List.Subset.refl _
    | block o ds B d => exact TreeWrapped.publish_onBlock (L := declared L d) h o B
    | _ => exact h

section Run

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **At every cut every stored non-genesis block has a wrapper.** -/
theorem treeWrapped_atCut (r : (epbsSystem ep V).Run) (y : V) (k : Nat) :
    TreeWrapped (Reads.atCut r y k) := by
  refine RunInv.stateBefore (rho := r.2) (v := y) (I := TreeWrapped)
    { treeWrapped_inv with
      digests := fun _ _ _ => trivial
      inbox := fun _ _ _ _ _ => trivial
      drain := fun h => h
      receive_start := fun _ h => h
      clock := fun _ _ h => h
      deliver := fun _ h => h
      restart := fun _ h => h } (fun ρ' X hX hg => ?_) k
  change (if ρ' = ep.genesisRoot then some _ else none) = some X at hX
  simp [hg] at hX

end Run

end Consensus.EpbsGoldilocks.Family

end
