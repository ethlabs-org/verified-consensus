module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RegimePremises
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.OldLift
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.RefinedCounted
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReadFrame
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.ReaderLocks

/-! # Older locks over a node's cuts in a slot's window

`Family.OldLift` (Batch/OldLift) carried over a range of a node's cuts whose events are all in
the window `[ts(lo+1), ts(lo+1) + 2Δ)` of slot `lo + 1` and none a restart of the node
(`oldLift_cuts`); with the guard passing `lo + 1` in the range, every lock of a slot below `lo` at
the end is below an admissible unlock destination against the views of a voter tally appended at
an event of the range (`old_lock_unlocked`). -/

public section

namespace Consensus.EpbsGoldilocks

variable {rh : Nat}

open Goldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **`OldLift` over a window of a node's cuts.** -/
theorem oldLift_cuts (hv : (epbsSystem ep V).Valid r) (v : V) (lo i0 : Nat) :
    ∀ n, (∀ k, i0 ≤ k → k < i0 + n →
      (∀ e, r.2.events[k]? = some e → e.node = v →
        4 * r.1.ΔAC * (lo + 1 : Nat) ≤ e.time ∧
          e.time < 4 * r.1.ΔAC * (lo + 1 : Nat) + 2 * r.1.ΔAC) ∧
      ∀ t, r.2.events[k]? ≠ some (.restart v t)) →
    Family.OldLift lo (Reads.atCut r v i0) (Reads.atCut r v (i0 + n)) := by
  intro n
  induction n with
  | zero => intro _; exact Family.oldLift_refl lo _
  | succ n ih =>
    intro h
    have hk := h (i0 + n) (by omega) (by omega)
    exact Family.nodeStepOn_succ_exact r hv (Family.oldLift_step lo _ _) v (i0 + n) hk.1 hk.2
      (ih fun k h₁ h₂ => h k h₁ (by omega))

/-- **An older lock after the guard passes is below an unlock destination of the window.** Over
a window range from cut `i0` to cut `i0 + n` of `v`, when the guard is below `lo + 1` at `i0` and
at least `lo + 1` at the end, every lock of a slot below `lo` at the end is below (in the end
store) an admissible unlock destination against the views of a voter tally of slot at least `lo`
appended at an event before the end, whose frame is the erased frame of a reachable store
inside the end store. -/
theorem old_lock_unlocked (hv : (epbsSystem ep V).Valid r) (v : V) (lo i0 n : Nat)
    (hwin : ∀ k, i0 ≤ k → k < i0 + n →
      (∀ e, r.2.events[k]? = some e → e.node = v →
        4 * r.1.ΔAC * (lo + 1 : Nat) ≤ e.time ∧
          e.time < 4 * r.1.ΔAC * (lo + 1 : Nat) + 2 * r.1.ΔAC) ∧
      ∀ t, r.2.events[k]? ≠ some (.restart v t))
    (hlo : (Reads.atCut r v i0).node.ac.voted < ((lo + 1 : Nat) : Int))
    (hhi : ((lo + 1 : Nat) : Int) ≤ (Reads.atCut r v (i0 + n)).node.ac.voted) :
    ∃ q : Tally (Fintype.card V), (∃ j < i0 + n, q ∈ Reads.talliesAt r v j) ∧
      q.kind = .voter ∧ lo ≤ q.slot ∧
      (∀ l ∈ (Reads.atCut r v (i0 + n)).node.ac.locks, l.slot < lo →
        ∃ x, LocalExtends (Reads.atCut r v (i0 + n)) l.target x ∧
          AC.UnlockOk (sp := Family.params (Reads.atCut r v (i0 + n))) q.frame q.heads x) ∧
      ∃ st : Goldilocks.Store (Family.params (Reads.atCut r v (i0 + n))).toParams
          (Header (Fintype.card V)),
        st.Reachable (epbsAC (Family.params (Reads.atCut r v (i0 + n)))).genesisPayload ∧
        BoundTree st.tree ∧ q.frame = eraseFrame st.toFrame ∧
        st.tree ⊆ (Reads.atCut r v (i0 + n)).node.fg.tree := by
  obtain ⟨qs, hqs, -, hun⟩ := Family.oldLift_iff.mp (oldLift_cuts hv v lo i0 n hwin)
  obtain ⟨q, hq, hk, hlq, hall, hst⟩ := hun hlo hhi
  have hmem : q ∈ (Reads.atCut r v (i0 + n)).node.ac.tallies := by
    rw [hqs]; exact List.mem_append_left _ hq
  exact ⟨q, exists_talliesAt_of_mem v _ q hmem, hk, hlq, hall, hst⟩

/-- **The unlock input of a reader's voter tally of the candidate's slot** (`hUnlock` of
`readerLocks_comparable_node`). An honest voter tally `q` of slot `b.slot` appended at event `j'`,
whose frame is the erased frame of a store `st` inside the reader's store at a later honest cut `k`,
holds in its views a half-committee of supported votes for `⟨b, PENDING⟩`
(`honestViewMajorityH_of_drained`, the honest ballots naming `⟨b, PENDING⟩` by `hRoot`, `hPend`),
and `st` holds `b` above its finalized block (a vote's frame block of `b`'s root). -/
theorem unlock_of_view (hv : (epbsSystem ep V).Valid r) (hnc : ¬ (epbsSystem ep V).Excuse r)
    {g aR : Time} {u : Nat} {z : Time} (hD : DrainedFrom r g rh aR u z)
    {b : Beacon (Fintype.card V)} (hbH : b ∈ HonestBlocks r) (hs1 : 1 ≤ b.slot)
    (hg : g ≤ 4 * r.1.ΔAC * (b.slot - 1 : Nat))
    (hbz : 4 * r.1.ΔAC * b.slot + 3 * r.1.ΔAC ≤ z)
    (hRoot : ∀ c jc, EmittedAt r c jc → r.2.point.HonestAt (r.2.key c.signer) r.2.horizon →
      c.signer ∈ r.2.sel (.c1 b.slot) → c.slot = b.slot → c.target.root = b.root)
    (hPend : ∀ c jc, EmittedAt r c jc → c.slot = b.slot →
      r.2.point.HonestAt (r.2.key c.signer) r.2.horizon → c.target.status = .pending)
    {v : V} {j' : Nat} (hj' : j' < r.2.events.length)
    (hvh : r.2.point.HonestAt v (r.2.cutTime (j' + 1)))
    {q : Tally (Fintype.card V)} (hq : q ∈ Reads.talliesAt r v j') (hk : q.kind = .voter)
    (hqs : q.slot = b.slot)
    (hFb : Goldilocks.Anc (HonestBlocks r) (Reads.atCut r v (j' + 1)).node.fg.F b)
    {k : Nat} (hkl : k ≤ r.2.events.length) (hvk : r.2.point.HonestAt v (r.2.cutTime k))
    {st : Goldilocks.Store (Family.params (Reads.atCut r v k)).toParams (Header (Fintype.card V))}
    (hf : q.frame = eraseFrame st.toFrame) (hsub : st.tree ⊆ (Reads.atCut r v k).node.fg.tree) :
    b ∈ st.tree ∧ st.Anc st.F b ∧ ∃ H : Finset (Fin (Fintype.card V)),
      (Family.params (Reads.atCut r v k)).committeeSize ≤ 2 * H.card ∧
      ∀ k ∈ H, ∃ c ∈ q.heads.support, c ∈ q.heads.held ∧ c.signer = k ∧
        c.target = ⟨b.root, .pending⟩ := by
  have hT (c) (jc) (hc : EmittedAt r c jc)
      (hch : r.2.point.HonestAt (r.2.key c.signer) r.2.horizon) (hcs : c.slot = b.slot) :
      c.target = ⟨b.root, .pending⟩ := (Node.mk.injEq ..).mpr
    ⟨hRoot c jc hc hch (hcs ▸ emittedAt_seated hv hc) hcs, hPend c jc hc hcs hch⟩
  obtain ⟨H, -, -, hcC, hH⟩ := voterView_majority_above hv hnc hD hbH (i := .pending) hs1 hg hbz
    (fun c jc hc hch hcs => hT c jc hc hch hcs ▸ ⟨b, hbH, .refl⟩) hj' hvh hq hk hqs hFb
  obtain ⟨k₀, hk₀⟩ : H.Nonempty := Finset.card_pos.mp (by
    have := lt_min (Fintype.card_pos_iff.mpr ⟨v⟩) ep.headSeats_pos
    omega)
  obtain ⟨c, -, -, -, -, ⟨X, hX, hXr⟩, jc, hcE, hch, hcs⟩ := hH k₀ hk₀
  rw [hf] at hX
  obtain ⟨B, ⟨hB, hFB⟩, rfl⟩ := hX
  obtain rfl : B = b := (heldBlocks_coherent hv hnc).1
    (honestBlocks_subset_held (store_subset_honestBlocks hv hkl hvk (hsub hB)))
    (honestBlocks_subset_held hbH) (hXr.trans (congrArg Node.root (hT c jc hcE hch hcs)))
  refine ⟨hB, hFB, H, hcC, fun k hk => ?_⟩
  obtain ⟨c, hc, hck, hcsup, -, -, jc, hcE, hch, hcs⟩ := hH k hk
  exact ⟨c, hcsup, hc, hck, hT c jc hcE hch hcs⟩

end Consensus.EpbsGoldilocks

end
