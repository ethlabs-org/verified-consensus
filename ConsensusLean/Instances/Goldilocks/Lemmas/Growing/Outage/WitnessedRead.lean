module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Sources
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.Frame
public import ConsensusLean.Instances.Goldilocks.Lemmas.FGStore.Witnessed.EmbedKept
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Outage.Local
import ConsensusLean.ProtocolBlocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.ProtocolBlocks.Lemmas.FGStore.Invariant

public section

/-! # Outage under growing faults: OB-F and (VA) through the witnessed frame argument

The stores of the outage run read with their dependency store `K` (`KStore.ofKept`) at a read
time `t` (`witnessedRead_by`: honesty and the fault bound at `t`, cuts `≤ n` with every cut before
`n` at a time `≤ t`, `U = tr.HonestBlocksAt H`), and the rows sourced with their signing records
(`rows_sourced_signed_by`). From them:

* **OB-F** (`caches_compatible_witnessed_by`): `Σ.F` and `Σ.J` of a reader are compatible with a
  block compatible with every FG source before `n` (`KStore.caches_compatible_of_rows`: the
  justification quorum's target rows, not the crossing rows);
* **(VA)** (`held_candidate_witnessed_by`): a block of the reader's frame below such a block is a
  viable-ancestor candidate (`KStore.held_candidate_of_rows_below`: the top frame through `Σ.J`,
  a wider frame through the named block of the honest crossing row at `h_max − 1`).

`witnessedRead_of` takes any witnessed stores of the run (reachable, with the run's trees) and the
named premise `KOccurrence`; `witnessedRead_by` instantiates it with the run's stores through
`ofKept` (`wReachable_ofKept`), whose `K`s are the run's: `KOccurrence` is collision resistance
over the honest `K`s (`kOccurrence_ofKept`, from `honestKept_root_inj`). The source projections of
`rows_sourced_signed_by` read `Σ.σ` at held blocks, where it is the Spec's `keptσ`
(`Store.Reachable.keptσ_eq`).

Left: the post-stop relay service behind the receiver service used at a restored vote (timed tree
and AC acceptance, not `K` retention). -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Payload Vote)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n}
  {ini : Fin sp.n → (goldilocksNode sp).State}

/-- **Run-authenticated occurrence of the honest `K`s** (the premise a run keeping `K` in its
trace must supply): no two distinct blocks of `U = tr.HonestBlocksAt H` and of the `K`s of the
stores `st x k`, for `x` honest at `t` and cuts `k ≤ n`, share a root. In a run whose `K` holds
blocks off every tree (witnesses kept off `Σ.F`, nested dependencies) this is the authenticated
occurrence of every kept block (`kOccurrence_ofKept`). -/
def KOccurrence (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (st : Fin sp.n → Nat → KStore sp.toParams (goldilocksNode sp).Payload) (t : Time) (n : Nat) :
    Prop :=
  ∀ B ∈ tr.HonestBlocksAt H ∪ KStore.HonestKept st (H t) n,
    ∀ C ∈ tr.HonestBlocksAt H ∪ KStore.HonestKept st (H t) n, B.root = C.root → B = C

theorem kOccurrence_iff {st : Fin sp.n → Nat → KStore sp.toParams (goldilocksNode sp).Payload}
    {t : Time} {n : Nat} : KOccurrence tr H st t n ↔
      ∀ B ∈ tr.HonestBlocksAt H ∪ KStore.HonestKept st (H t) n,
        ∀ C ∈ tr.HonestBlocksAt H ∪ KStore.HonestKept st (H t) n, B.root = C.root → B = C :=
  Iff.rfl

/-- **The universe bridge at a read time, for any witnessed stores of the run.** Stores `st x k`
of the nodes honest at `t`, at cuts `≤ n` (every cut before `n` at a time `≤ t`), reachable under
the witnessed rules, whose trees are the run's trees, with run-authenticated occurrence of their
`K`s (`KOccurrence`): a witnessed read with honesty at `t` and `U = tr.HonestBlocksAt H`. -/
theorem witnessedRead_of (hnc : NoCollRun dg tr)
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    {st : Fin sp.n → Nat → KStore sp.toParams (goldilocksNode sp).Payload} {n : Nat} {t : Time}
    (ht0 : 0 ≤ t) (ht : ∀ k < n, tr.time k ≤ t)
    (hreach : ∀ x ∈ H t, ∀ k ≤ n, KStore.WReachable (goldilocksNode sp).genesisPayload (st x k))
    (htree : ∀ x ∈ H t, ∀ k ≤ n, (st x k).tree = (tr.state x k).fg.tree)
    (hocc : KOccurrence tr H st t n) :
    KStore.WitnessedRead (goldilocksNode sp).genesisPayload st (H t) n (tr.HonestBlocksAt H) :=
  ⟨hreach, fun x hx k hk B hB => ⟨x, k, t, ht0, fun k' hk' => ht k' (by omega), hx,
      htree x hx k hk ▸ hB⟩, honestBlocksAt_coherent hrun hnc,
    fun B hB => (honestAt_genesis_anc hrun hB).2, hocc⟩

/-- **The run supplies the occurrence of its `K`s**: the `K`s of the run's stores, read through
`ofKept`, and the honest trees share no root between distinct blocks (`honestKept_root_inj`). -/
theorem kOccurrence_ofKept (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {n : Nat} {t : Time} (ht0 : 0 ≤ t) (ht : ∀ k < n, tr.time k ≤ t) :
    KOccurrence tr H (fun x k => KStore.ofKept (tr.state x k).fg) t n := by
  have key : ∀ {B}, B ∈ tr.HonestBlocksAt H ∪
      KStore.HonestKept (fun x k => KStore.ofKept (tr.state x k).fg) (H t) n →
      B ∈ honestKept tr H := by
    rintro B (hB | hB)
    · exact honestBlocks_subset_kept hrun.toLocalRun hB
    · obtain ⟨x, hx, k, hk, hBK⟩ := KStore.mem_honestKept.1 hB
      rw [KStore.ofKept_keptSet] at hBK
      exact mem_honestKept.2 ⟨x, k, t, ht0, fun k' hk' => ht k' (by omega), hx, hBK⟩
  exact fun B hB C hC he => honestKept_root_inj hrun.toLocalRun hnc (key hB) (key hC) he

/-- **The universe bridge at a read time** (`witnessedRead_of` with `ofKept` and
`kOccurrence_ofKept`). -/
theorem witnessedRead_by (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {n : Nat} {t : Time} (ht0 : 0 ≤ t) (ht : ∀ k < n, tr.time k ≤ t) :
    KStore.WitnessedRead (goldilocksNode sp).genesisPayload
      (fun x k => KStore.ofKept (tr.state x k).fg) (H t) n (tr.HonestBlocksAt H) :=
  witnessedRead_of hnc hrun ht0 ht
    (fun x hx k hk => KStore.wReachable_ofKept
      (Healing.Growing.fg_reachable_at hrun ht0 (fun k' hk' => ht k' (by omega)) hx))
    (fun _ _ _ _ => KStore.ofKept_tree _) (kOccurrence_ofKept hrun hnc ht0 ht)

/-- The rows of a reader's tree, sourced with their signing records by blocks compatible with
`B`, as the witnessed source premise. -/
private theorem rows_sourced_witnessed_by
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {B : AC.Blk sp.n (List (FG.Att sp.n))} {n : Nat}
    (hsrc : ∀ x k, k < n → x ∈ H (tr.time k) → ∀ ℓ C, AC.ToFGAt tr.projAC x k ℓ C →
      Compatible (tr.HonestBlocksAt H) C B)
    {y : Fin sp.n} {t : Time} (ht0 : 0 ≤ t) (ht : ∀ k < n, tr.time k ≤ t) (hy : y ∈ H t) :
    KStore.HonestRowsSourcedW (fun x k => KStore.ofKept (tr.state x k).fg) (H t) n
      (fun D => Compatible (tr.HonestBlocksAt H) D B) y n := by
  refine KStore.honestRowsSourcedW_iff.2 fun X hX a ha hav => ?_
  rw [KStore.ofKept_tree] at hX
  obtain ⟨src, hc, k, hk, hst, hT, hh⟩ :=
    rows_sourced_signed_by hrun hnc hsrc ht0 ht hy X hX a ha hav
  have hR := Healing.Growing.fg_reachable_at hrun ht0
    (fun k' (hk' : k' < k) => ht k' (by omega)) hav
  have hσ : (KStore.ofKept (tr.state a.val k).fg).σ src.root = (tr.state a.val k).fg.σ src.root :=
    by rw [KStore.ofKept_σ]; exact hR.keptσ_eq (r := src.root) hst
  exact ⟨src, hc, KStore.rowSource_iff.2 ⟨k, hk.le, by rwa [KStore.ofKept_tree], hσ ▸ hT,
    hσ ▸ hh⟩⟩

/-- **OB-F at a read time, through the witnessed frame argument**: at a cut `n` of a node honest
at a time `t ≥ 0` after every cut before `n`, with `2 f_t < n`, and every FG source before `n` (of
a node honest at its cut) compatible with a block `B` held while honest, `Σ.F` and `Σ.J` are
compatible with `B`. -/
theorem caches_compatible_witnessed_by
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} {n : Nat} {t : Time} (ht0 : 0 ≤ t)
    (ht : ∀ k < n, tr.time k ≤ t) (hy : y ∈ H t) (hf : 2 * (H t)ᶜ.ncard < sp.n)
    {B : AC.Blk sp.n (List (FG.Att sp.n))} (hBU : B ∈ tr.HonestBlocksAt H)
    (hsrc : ∀ x k, k < n → x ∈ H (tr.time k) → ∀ ℓ C, AC.ToFGAt tr.projAC x k ℓ C →
      Compatible (tr.HonestBlocksAt H) C B) :
    Compatible (tr.HonestBlocksAt H) (tr.state y n).fg.F B ∧
      Compatible (tr.HonestBlocksAt H) (tr.state y n).fg.J B := by
  have h := KStore.caches_compatible_of_rows (witnessedRead_by hrun hnc ht0 ht) hf hy le_rfl
    (rows_sourced_witnessed_by hrun hnc hsrc ht0 ht hy) (fun _ h => h) hBU
  rwa [KStore.ofKept_F, KStore.ofKept_J] at h

/-- **(VA) at a read time, through the witnessed frame argument**: at a cut `n` of a node honest
at a time `t ≥ 0` after every cut before `n`, with `2 f_t < n`, and every FG source before `n`
compatible with `P`, a block of the frame below `P` is below `fc_root` or in the full viable
tree. -/
theorem held_candidate_witnessed_by
    (hrun : Consensus.Goldilocks.Growing.GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} {n : Nat} {t : Time} (ht0 : 0 ≤ t)
    (ht : ∀ k < n, tr.time k ≤ t) (hy : y ∈ H t) (hf : 2 * (H t)ᶜ.ncard < sp.n)
    {P B : AC.Blk sp.n (List (FG.Att sp.n))}
    (hsrc : ∀ x k, k < n → x ∈ H (tr.time k) → ∀ ℓ C, AC.ToFGAt tr.projAC x k ℓ C →
      Compatible (tr.HonestBlocksAt H) C P)
    (hBP : Anc (tr.HonestBlocksAt H) B P) (hBt : B ∈ (Node.frame (tr.state y n)).tree) :
    (Node.frame (tr.state y n)).Anc B (Node.frame (tr.state y n)).F ∨
      B ∈ (Node.frame (tr.state y n)).viableTree (Node.frame (tr.state y n)).tree := by
  have hFr := KStore.ofKept_toFrame
    (Healing.Growing.fg_reachable_at hrun ht0 (fun k' hk' => ht k' (by omega)) hy)
  have h := KStore.held_candidate_of_rows_below (witnessedRead_by hrun hnc ht0 ht) hf hy le_rfl
    (rows_sourced_witnessed_by hrun hnc hsrc ht0 ht hy) (fun _ h => h) hBP
    (by rw [hFr]; exact hBt)
  rwa [hFr] at h

end Consensus.Goldilocks.Compose.Growing

end
