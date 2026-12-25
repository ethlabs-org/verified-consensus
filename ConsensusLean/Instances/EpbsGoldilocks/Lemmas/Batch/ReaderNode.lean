module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderOld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderLocks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ReadMajority

/-! # The reader's locks over a window, for any candidate node of a held block

The locks of a reader before its regular tick are on the line of a candidate `P` rooted at the held
block `b` (`readerLocks_comparable_node`). `P` may have any status. With `P = ⟨b, FULL⟩` the honest
batch targets may split between FULL-binding children, so the unlocking views hold a half-committee
of votes above `P` in the tally's frame, not votes naming `P`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **An older lock below an unlock destination against a batch for the candidate is on its
line.** At an honest cut `j` of `v`, let the voter tally `q` read the erased frame of a reachable
store inside `v`'s store, holding `b` above its finalized block, with views holding a
half-committee of supported votes above `P`. A lock whose target is below (in `v`'s store) an
admissible unlock destination against those views is comparable with `P` in the honest tree. -/
private theorem oldLock_comparable_node (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r)
    {v : V} {j : Nat} (hj : j ≤ r.2.events.length) (hvj : r.2.point.HonestAt v (r.2.cutTime j))
    {b : Beacon (Fintype.card V)} {P : Node} (hPb : P.root = b.root) {q : Tally (Fintype.card V)}
    {st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload)
    (hB : BoundTree st.tree) (hf : q.frame = eraseFrame st.toFrame)
    (hsub : st.tree ⊆ (Reads.atCut r v j).node.fg.tree) (hbst : b ∈ st.tree)
    (hFb : st.Anc st.F b) (H : Finset (Fin (Fintype.card V)))
    (hH : (Family.params (Reads.atCut r v j)).committeeSize ≤ 2 * H.card)
    (hVotes : ∀ k ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = k ∧
      Extends q.frame P c.target)
    {l : Lock} {x : Node} (hlx : LocalExtends (Reads.atCut r v j) l.target x)
    (hok : AC.UnlockOk (sp := Family.params (Reads.atCut r v j)) q.frame q.heads x) :
    NodesComparable r P l.target := by
  have hsubH := store_subset_honestBlocks hv hj hvj
  have hbH : b ∈ HonestBlocks r := hsubH (hsub hbst)
  have hbΦ : ∃ B ∈ (eraseFrame st.toFrame).tree, B.root = P.root :=
    ⟨eraseBlock b, ⟨b, ⟨hbst, hFb⟩, rfl⟩, hPb.symm⟩
  rw [hf] at hok
  have hc := AC.unlockOk_comparable (AC.erase_injOn hr) (AC.erase_anchored hB _ hbΦ) H hH
    (fun k hk => by
      obtain ⟨c, hcs, hch, hck, hct⟩ := hVotes k hk
      exact ⟨c, hcs, hch, hck, hf ▸ hct⟩) hok
  have toRun : ∀ {y z : Node}, Extends (eraseFrame st.toFrame) y z → RunExtends r y z :=
    fun h => runExtends_of_local hsubH hbH (localExtends_iff.mpr (extends_of_erase
      (Ψ := st.toFrame) (Φ := ⟨(Reads.atCut r v j).node.fg.tree, (Reads.atCut r v j).node.fg.F, ∅⟩)
      (fun X hX => hsub hX.1) h))
  have hlx' := runExtends_of_local hsubH hbH hlx
  exact nodesComparable_below hv hnc (nodesComparable_iff.mpr (hc.imp toRun toRun)) hlx'

/-- **Every lock of the reader before its regular tick is on the candidate's line.** Let `v` be
honest at its cuts `m ≤ j`, its events before cut `j` all before `ts(s+1) + 2Δ`, and those from a
cut `i0 ≤ m` on in the window of slot `s + 1` with no restart. The guard is below `s + 1` at `i0`
and at least `s + 1` at `m` (the reader's deadline tick). Locks of slot `s` or later are on `P`'s
line from the honest ballots (`recentLock_comparable`, given `hLine`). An older one is a lock of cut
`m` moved down (`oldLift_cuts`), which the voter tally that passed the guard unlocked (`hUnlock`:
its store holds `b` above its finalized block, and its views a half-committee of votes above `P`).
-/
theorem readerLocks_comparable_node (hv : (epbsSystem ep V).Valid r)
    (hnc : ¬ (epbsSystem ep V).Excuse r) {s : Nat} (hF : CommitteeHonestHalf r s)
    {b : Beacon (Fintype.card V)}
    {P : Node} (hPb : P.root = b.root) (hbH : b ∈ HonestBlocks r) {v : V} {i0 m j : Nat}
    (hi : i0 ≤ m) (hm : m ≤ j) (hj : j ≤ r.2.events.length)
    (hvm : r.2.point.HonestAt v (r.2.cutTime m)) (hvj : r.2.point.HonestAt v (r.2.cutTime j))
    (hT : ∀ k < j, ∀ e, r.2.events[k]? = some e → e.node = v → e.phase ≠ 0 →
      e.time < 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC)
    (hwin : ∀ k, i0 ≤ k → k < j →
      (∀ e, r.2.events[k]? = some e → e.node = v →
        4 * r.1.ΔAC * (s + 1 : Nat) ≤ e.time ∧
          e.time < 4 * r.1.ΔAC * (s + 1 : Nat) + 2 * r.1.ΔAC) ∧
      ∀ t, r.2.events[k]? ≠ some (.restart v t))
    (hlo : (Reads.atCut r v i0).node.ac.voted < ((s + 1 : Nat) : Int))
    (hhi : ((s + 1 : Nat) : Int) ≤ (Reads.atCut r v m).node.ac.voted)
    (hLine : ∀ a k, k < j → EmittedAt r a k →
      r.2.point.HonestAt (r.2.key a.signer) r.2.horizon → a.signer ∈ r.2.sel (.c1 a.slot) →
      s ≤ a.slot → NodesComparable r P a.target)
    (hUnlock : ∀ (q : Tally (Fintype.card V)) k, k < m → q ∈ Reads.talliesAt r v k →
      q.kind = .voter → s ≤ q.slot →
      ∀ st : Goldilocks.Store (Family.params (Reads.atCut r v m)).toParams
          (Header (Fintype.card V)),
        st.Reachable (epbsAC (Family.params (Reads.atCut r v m))).genesisPayload →
        BoundTree st.tree → q.frame = eraseFrame st.toFrame →
        st.tree ⊆ (Reads.atCut r v m).node.fg.tree →
        b ∈ st.tree ∧ st.Anc st.F b ∧ ∃ H : Finset (Fin (Fintype.card V)),
          (Family.params (Reads.atCut r v m)).committeeSize ≤ 2 * H.card ∧
          ∀ k ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = k ∧
            Extends q.frame P c.target) :
    ∀ l ∈ (Reads.atCut r v j).node.ac.locks, NodesComparable r P l.target := by
  obtain ⟨n₁, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨n₂, rfl⟩ := Nat.exists_eq_add_of_le hm
  intro l hl
  by_cases hs : s ≤ l.slot
  · exact recentLock_comparable hv hnc hF hLine hj hvj hT hl hs
  obtain ⟨-, -, hmv, -⟩ := Family.oldLift_iff.mp (oldLift_cuts hv v s (i0 + n₁) n₂
    fun k h₁ h₂ => hwin k (by omega) h₂)
  obtain ⟨l₀, hl₀, hs₀, hx₀⟩ := hmv l hl (by omega)
  obtain ⟨q, ⟨k, hk, hq⟩, hkind, hqs, hall, st, hr, hB, hf, hsub⟩ :=
    old_lock_unlocked hv v s i0 n₁ (fun k h₁ h₂ => hwin k h₁ (by omega)) hlo hhi
  obtain ⟨x, hlx, hok⟩ := hall l₀ hl₀ (by omega)
  obtain ⟨hbst, hFb, H, hH, hVotes⟩ := hUnlock q k hk hq hkind hqs st hr hB hf hsub
  have hc := oldLock_comparable_node hv hnc (by omega) hvm hPb hr hB hf hsub hbst hFb H hH hVotes
    hlx hok
  exact nodesComparable_below hv hnc hc
    (runExtends_of_local (store_subset_honestBlocks hv hj hvj) hbH hx₀)

end Consensus.EpbsGoldilocks

end
