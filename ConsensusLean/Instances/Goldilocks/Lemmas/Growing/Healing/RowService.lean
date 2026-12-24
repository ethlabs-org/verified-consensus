module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Kernel.ResetFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Outcome.RowSource
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Rows
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Healthy.HighReports
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.DeepQuarantine
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.SourceCover
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Trees
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Obligations.Network.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Run.LocalFacts
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Source
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.ClientSteps
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Healed
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Attest
import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.ClientSteps

public section

/-! # Same-height rows from reports, under growing faults

The growing forms of the row services of `Healing/Outcome/Service` and of the row provenance of
`Healing/Retention/Rows`. Each node is honest at its own cut: a signer at its signing, a reporter
at its report, an origin's writer at its write. A reader of a held state is honest at an
observation time after the state's cuts. The node-local steps are the static ones on the prefix
through the node's cut; the only cross-node fact is the comparability of bounded high origins
(`ResetPremisesUpTo.origins_compatible_at`).

* `ResetPremisesUpTo.high_row_source_at`: a high attestation names the entry of a high origin's
  chain written by its signer before the signing;
* `ResetPremisesUpTo.row_target_of_sign_at`: a high signature's target and timeout fields;
* `ResetPremisesUpTo.sign_of_report_at`, `ResetPremisesUpTo.row_of_report_at`: a same-height
  report supplies an actual signature by its time. -/

namespace Consensus.Goldilocks.Healing.Growing

open AC (ACParams Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {proposer : Nat → Fin sp.n} {g ΔF a : Time}

namespace ResetPremisesUpTo

variable {b : Time}
variable {hold : Time}

/-- **The source of a high attestation**, under growing faults. An attestation of height
`≥ H_z + 1` signed at cut `d` by a node honest at its signing and at `c_z` names the entry `E`
(at its height) of the chain of a high origin `(O, l)` written by the signer at a cut `r < d`.
The signing is before the deep quarantine ends (`hq`), so the row's high source is a fast-lock
candidate (`KernelProof.high_toFG_fast_at`). -/
theorem high_row_source_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {v : Fin sp.n} {d : Nat} (hvz : v ∈ H (max (cutZ sp.toParams g) (tr.time d)))
    {att : FG.Att sp.n}
    (hs : tr.SignAt v d att) (hh : HZ tr H g + 1 ≤ att.h)
    (hq : InQuarantine sp g (tr.time d)) :
    ∃ r < d, ∃ l O, HighOrigin tr H g v r l O ∧ ∃ E ∈ (tr.state v r).fg.tree,
      (tr.state v r).fg.Anc E O ∧ E.root = att.T ∧ ((tr.state v r).fg.σ E.root).h = att.h ∧
      ((tr.state v r).fg.σ E.root).Th = E.root :=
  Outcome.high_row_source_at hp.run hp.noColl hvz hs hh (hp.snapshot.imp fun _ h => h.1) hq

/-- `E` is its own entry, at height `h`, in a store read at a time after its cuts at which its node
is honest. -/
private def HeldEntry (tr : GoldilocksTrace sp) (H : Time → Set (Fin sp.n))
    (E : AC.Blk sp.n (List (FG.Att sp.n))) (h : Nat) : Prop :=
  ∃ y i t, 0 ≤ t ∧ (∀ q < i, tr.time q ≤ t) ∧ y ∈ H t ∧ E ∈ (tr.state y i).fg.tree ∧
    ((tr.state y i).fg.σ E.root).h = h ∧ ((tr.state y i).fg.σ E.root).Th = E.root

/-- A block below a covered block is covered. -/
private theorem covered_of_anc {B C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hC : HighOrCovered tr H g a b C) (hBC : Anc (tr.HonestBlocksAt H) B C) :
    HighOrCovered tr H g a b B := by
  rw [highOrCovered_iff] at hC ⊢
  rcases hC with ⟨x, i, s, O, ho, hib, hCO⟩ | ⟨hc, hC⟩
  · exact Or.inl ⟨x, i, s, O, ho, hib, hBC.trans hCO⟩
  · obtain ⟨O, s, ho, hCO⟩ := Compose.Growing.onHealedChain_iff.mp hC
    exact Or.inr ⟨hc, Compose.Growing.onHealedChain_iff.mpr ⟨O, s, ho, hBC.trans hCO⟩⟩

/-- Covered blocks are pairwise compatible: every one is below a member of the healed family, and
without the cover both are below high origins. -/
private theorem covered_compatible {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {B C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hB : HighOrCovered tr H g a b B) (hC : HighOrCovered tr H g a b C) :
    Compatible (tr.HonestBlocksAt H) B C := by
  have healed {X} (hX : HighOrCovered tr H g a b X) := (highOrCovered_iff.1 hX).elim
    (fun ⟨_, _, s, O, ho, hib, hXO⟩ =>
      Compose.Growing.onHealedChain_iff.2 ⟨O, s, .of_high hib ho, hXO⟩) And.right
  by_cases hc : HighSourceCover tr H g a b
  · exact Compose.Growing.healed_sources_compatible_at hp.run hp.noColl hc.s1 (healed hB)
      (healed hC)
  obtain ⟨_, _, _, _, ho, hib, hBO⟩ := (highOrCovered_iff.1 hB).resolve_right fun h => hc h.1
  obtain ⟨_, _, _, _, ho', hjb, hCO⟩ := (highOrCovered_iff.1 hC).resolve_right fun h => hc h.1
  exact Compose.Growing.compatible_of_anc_both
    (Compose.Growing.honestBlocksAt_coherent hp.run hp.noColl) hBO hCO
    (hp.origins_compatible_at ho hib ho' hjb)

/-- Covered entries of the same height are equal: the earlier one is transported to the later one's
store before comparing heights. -/
private theorem covered_entry_eq {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {E E' : AC.Blk sp.n (List (FG.Att sp.n))} {h : Nat}
    (hc : HighOrCovered tr H g a b E) (hc' : HighOrCovered tr H g a b E')
    (hE : HeldEntry tr H E h) (hE' : HeldEntry tr H E' h) : E = E' := by
  wlog hEE' : Anc (tr.HonestBlocksAt H) E E' generalizing E E'
  · exact (this hc' hc hE' hE ((covered_compatible hp hc hc').resolve_left hEE')).symm
  obtain ⟨y, i, t, ht, hle, hy, hEt, hEh, hET⟩ := hE
  obtain ⟨z, j, u, hu, hle', hz, hEt', hEh', hET'⟩ := hE'
  have he := σ_eq_honest_at hp.run hp.noColl ht hle hy hu hle' hz hEt
    (mem_of_honest_anc_at hp.run hp.noColl hu hle' hz hEE' hEt')
  have he' := Healing.Th_eq_of_anc (fg_reachable_at hp.run hu hle' hz)
    (store_anc_of_honest_anc_at hp.run hp.noColl hu hle' hz hEE' hEt') (by rw [← he, hEh, hEh'])
  exact (Compose.Growing.honestBlocksAt_coherent hp.run hp.noColl).1
    ⟨y, i, t, ht, hle, hy, hEt⟩ ⟨z, j, u, hu, hle', hz, hEt'⟩ (by rw [← hET, he, ← he', hET'])

/-- A high attestation signed by a node honest at its signing and at `c_z` names a covered entry of
the signer's store at its height, and its fields are read from the signer's record there. -/
private theorem signed_entry_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {k : Nat} {att : FG.Att sp.n}
    (hyz : y ∈ H (max (cutZ sp.toParams g) (tr.time k))) (hs : tr.SignAt y k att)
    (hkb : tr.time k ≤ b) (hh : HZ tr H g + 1 ≤ att.h) :
    ∃ E ∈ (tr.state y k).fg.tree, HighOrCovered tr H g a b E ∧ HeldEntry tr H E att.h ∧
      E.root = att.T ∧ att.val = y ∧
      att.fin = (tr.state y k).record.finalityPair ((tr.state y k).fg.σ E.root) ∧
      (att.timeout = true → (tr.state y k).record.timeout att.h ≠ ∅ ∨
        ∃ T, (tr.state y k).record.target att.h = some T ∧ T ≠ E.root) := by
  have hy := hp.run.antitone (le_max_right _ _) hyz
  obtain ⟨C, hcall⟩ := hs
  obtain ⟨i, rfl, ell, hc, hto, htime, hret, hfg⟩ := Compose.Growing.attest_source hp.run hy hcall
  have hrep : AC.ToFGAt tr.projAC y i ell C := by
    refine ⟨Compose.projAC_callAt.mpr hc, hto, ?_⟩
    rwa [Compose.Growing.projAC_state_at hp.run (htime ▸ hy)]
  have hC : C ∈ (tr.state y (i + 1)).fg.tree := by
    rw [hfg]
    exact toFG_mem_tree_at hp.run (htime ▸ hy) hrep
  have hi0 := hp.run.time_nonneg (i + 1)
  have hle : ∀ q < i + 1, tr.time q ≤ tr.time (i + 1) := fun _ hq => hp.run.time_mono hq.le
  have hcut := (hp.run.cutLaw y (i + 1) _ hcall hy).1
  obtain ⟨E, hE, hEr, hEC, hTh, hET, hEh, hCh⟩ :=
    ProtocolBlocks.entry_of_createAtt (fg_reachable_at hp.run hi0 hle hy) hC hcut
  obtain ⟨hv, hah, -, hfin, -, hτ⟩ := ProtocolBlocks.createAtt_fields hcut
  rw [hTh] at hfin hτ hah
  rw [← hah, hET] at hτ
  have hCy := hp.high_or_covered_at (htime ▸ hyz) hrep (htime ▸ hkb) (by rwa [← hfg, hCh])
  exact ⟨E, hE, covered_of_anc hCy (honest_anc_of_store_anc_at hi0 hle hy hEC),
    ⟨y, _, _, hi0, hle, hy, hE, hEh.trans hCh, hET⟩, hEr, hv, hfin, hτ⟩

/-- **A high record entry is the covered entry of its height**: a record of a node honest at
`t ≤ b` after its cuts and at `c_z`, with a target, timeout or lock entry at `h ≥ H_z + 1`, names
the root of every covered entry at `h`. -/
private theorem record_entry_eq_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {i : Nat} {t : Time} (ht0 : 0 ≤ t) (hle : ∀ q < i, tr.time q ≤ t)
    (hyz : y ∈ H (max (cutZ sp.toParams g) t)) (htb : t ≤ b) {h r : Nat} (hh : HZ tr H g + 1 ≤ h)
    (hr : (tr.state y i).record.target h = some r ∨ r ∈ (tr.state y i).record.timeout h ∨
      (tr.state y i).record.lock h = some r)
    {E : AC.Blk sp.n (List (FG.Att sp.n))} (hc : HighOrCovered tr H g a b E)
    (hE : HeldEntry tr H E h) : r = E.root := by
  have hrun := hp.run
  have hy := hrun.antitone (le_max_right _ _) hyz
  have horig := Consensus.Goldilocks.Growing.LocalRun.client_record_origin
    hrun.toLocalRun ht0 hle hy h r
  have signed {k att} (hki : k < i) (hs : tr.SignAt y k att) :=
    signed_entry_at hp (hrun.antitone (max_le_max le_rfl (hle k hki)) hyz) hs
      ((hle k hki).trans htb)
  rcases or_assoc.symm.mp hr with htarget | hl
  · obtain ⟨k, hki, att, hs, rfl, rfl⟩ := horig.1 htarget
    obtain ⟨X, -, hcX, hX, hXr, -⟩ := signed hki hs hh
    rw [← hXr, covered_entry_eq hp hcX hc hX hE]
  · obtain ⟨k, hki, att, hs, hfin⟩ := horig.2 hl
    have hyk : y ∈ H (tr.time k) := hrun.antitone (hle k hki) hy
    have hk0 := hrun.time_nonneg k
    have hlek : ∀ q < k, tr.time q ≤ tr.time k := fun _ hq => hrun.time_mono hq.le
    obtain ⟨J, hJ, X, hX, hXr, hJX, hJr, hJh, hJT⟩ := Healing.signed_fin_pair_entry_of_run
      (hrun.upTo hk0) hyk ((RunTrace.upTo_signAt _).mpr ⟨le_rfl, hs⟩) hfin
    rw [RunTrace.upTo_state_of_le hrun.time_mono le_rfl] at hJ hX hJX hJh hJT
    have hlt := (Consensus.Goldilocks.Growing.LocalRun.signAt_wellFormed hrun.toLocalRun hyk hs).2
      (h, r) (by simp [hfin])
    obtain ⟨X', hX', hcX, -, hX'r, -⟩ := signed hki hs (hh.trans hlt.le)
    obtain rfl : X' = X := (Compose.Growing.honestBlocksAt_coherent hrun hp.noColl).1
      ⟨y, k, _, hk0, hlek, hyk, hX'⟩ ⟨y, k, _, hk0, hlek, hyk, hX⟩ (hX'r.trans hXr.symm)
    rw [← hJr, covered_entry_eq hp
      (covered_of_anc hcX (honest_anc_of_store_anc_at hk0 hlek hyk hJX)) hc
      ⟨y, k, _, hk0, hlek, hyk, hJ, hJh, hJT⟩ hE]

/-- A high attestation, signed by a node honest at its signing and at `c_z` that has recorded no
timeout at its height, is not a timeout. Its predecessor need not be high. -/
private theorem sign_timeout_eq_false_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {k : Nat} (hyz : y ∈ H (max (cutZ sp.toParams g) (tr.time k)))
    {att : FG.Att sp.n}
    (hs : tr.SignAt y k att) (hkb : tr.time k ≤ b) (hh : HZ tr H g + 1 ≤ att.h)
    (he : (tr.state y k).record.timeout att.h = ∅) : att.timeout = false := by
  obtain ⟨E, -, hc, hE, -, -, -, hτ⟩ := signed_entry_at hp hyz hs hkb hh
  refine Bool.eq_false_iff.2 fun hto => (hτ hto).elim (· he) fun ⟨T, hT, hne⟩ => hne ?_
  exact record_entry_eq_at hp (hp.run.time_nonneg k) (fun _ hq => hp.run.time_mono hq.le) hyz hkb
    hh (Or.inl hT) hc hE

/-- A node honest at `t ≤ b`, after its cuts, and at `c_z` has no recorded timeout at a high
height. -/
private theorem timeout_empty_before_at {cm : Time → Finset (Fin sp.n)}
    {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {y : Fin sp.n} {t : Time} (ht0 : 0 ≤ t) (hyz : y ∈ H (max (cutZ sp.toParams g) t))
    (htb : t ≤ b) :
    ∀ i, (∀ q < i, tr.time q ≤ t) → ∀ h, HZ tr H g + 1 ≤ h →
      (tr.state y i).record.timeout h = ∅
  | 0, _, h, _ => by
    rw [Trace.state, hp.run.init y (hp.run.antitone (ht0.trans (le_max_right _ _)) hyz)]; rfl
  | i + 1, hle, h, hh => by
    have ih := timeout_empty_before_at hp ht0 hyz htb i fun q hq => hle q (by omega)
    have hit : tr.time i ≤ t := hle i (by omega)
    have hyiz := hp.run.antitone (max_le_max le_rfl hit) hyz
    rcases Healing.record_step_of_cutLaw y i fun c hc =>
      hp.run.cutLaw y i c hc (hp.run.antitone (le_max_right _ _) hyiz) with he | ⟨att, hs, he⟩
    · rw [he, ih h hh]
    · by_cases hha : att.h = h
      · subst hha
        simp [he, FG.Record.recordAtt, ih _ hh,
          sign_timeout_eq_false_at hp hyiz hs (hit.trans htb) hh (ih _ hh)]
      · simp only [he, FG.Record.recordAtt]
        split_ifs <;> simp [Function.update_of_ne (Ne.symm hha), ih h hh]

set_option linter.unusedVariables false in
/-- Finite normalization of a high signature's target and timeout fields, for a signer honest
at its signing and at `c_z`. -/
theorem row_target_of_sign_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {z : Fin sp.n} {j : Nat} (hzz : z ∈ H (max (cutZ sp.toParams g) (tr.time j)))
    {att : FG.Att sp.n}
    (hs : tr.SignAt z j att) (hjb : tr.time j ≤ b)
    {T : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {m : Nat} {t : Time} (ht : 0 ≤ t)
    (hle : ∀ q < m, tr.time q ≤ t) (hy : y ∈ H t) (hT : T ∈ (tr.state y m).fg.tree)
    {σT : FG.ChainState sp.n} (hσ : (tr.state y m).fg.σ T.root = σT) (hTe : σT.Th = T.root)
    (hhT : HZ tr H g + 1 ≤ σT.h)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrCovered tr H g a b B) (hB : B ∈ tr.HonestBlocksAt H)
    (hTB : Anc (tr.HonestBlocksAt H) T B) (hatt : att.h = σT.h) :
    att.val = z ∧ att.T = T.root ∧ att.timeout = false := by
  subst hσ
  have hh : HZ tr H g + 1 ≤ att.h := hatt ▸ hhT
  obtain ⟨E, -, hc, hE, hEr, hv, -⟩ := signed_entry_at hp hzz hs hjb hh
  rw [← hEr, covered_entry_eq hp hc (covered_of_anc ho hTB) hE
    ⟨y, m, t, ht, hle, hy, hT, hatt.symm, hTe⟩]
  exact ⟨hv, rfl, sign_timeout_eq_false_at hp hzz hs hjb hh (timeout_empty_before_at hp
    (hp.run.time_nonneg j) hzz hjb j (fun _ hq => hp.run.time_mono hq.le) _ hh)⟩

/-- A bounded same-height report of a node honest at the report and at `c_z` supplies a signature
of it by the report's time, including the case where previously signed content suppresses the
call. -/
theorem sign_of_report_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {z : Fin sp.n} {r : Nat} (hzz : z ∈ H (max (cutZ sp.toParams g) (tr.time r)))
    {ell : ACLabel (goldilocksNode sp)} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hrep : AC.ToFGAt tr.projAC z r ell C) (hrb : tr.time r ≤ b)
    {T : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {m : Nat} {t : Time} (ht : 0 ≤ t)
    (hle : ∀ q < m, tr.time q ≤ t) (hy : y ∈ H t) (hT : T ∈ (tr.state y m).fg.tree)
    {σT : FG.ChainState sp.n} (hσ : (tr.state y m).fg.σ T.root = σT) (hTe : σT.Th = T.root)
    (hhT : HZ tr H g + 1 ≤ σT.h) (hTC : Anc (tr.HonestBlocksAt H) T C)
    (hCh : ((tr.state z r).fg.σ C.root).h = σT.h)
    {B : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : HighOrCovered tr H g a b B) (hTB : Anc (tr.HonestBlocksAt H) T B) :
    ∃ j att, tr.SignAt z j att ∧ tr.time j ≤ tr.time r ∧ att.h = σT.h := by
  subst hσ
  have hrun := hp.run
  have hnc := hp.noColl
  have hz := hrun.antitone (le_max_right _ _) hzz
  have h0 := hrun.time_nonneg r
  have leR : ∀ q < r, tr.time q ≤ tr.time r := fun _ hq => hrun.time_mono hq.le
  have leR1 : ∀ q < r + 1, tr.time q ≤ tr.time r := fun _ hq => hrun.time_mono (by omega)
  have hCt := toFG_mem_tree_at hrun hz hrep
  obtain ⟨hpc, hcall, hC⟩ := hrep
  have hTt := mem_of_honest_anc_at hrun hnc h0 leR hz hTC hCt
  have hσT := σ_eq_honest_at hrun hnc h0 leR hz ht hle hy hTt hT
  have hCTh : ((tr.state z r).fg.σ C.root).Th = T.root := by
    rw [Healing.Th_eq_of_anc (fg_reachable_at hrun h0 leR hz)
      (store_anc_of_honest_anc_at hrun hnc h0 leR hz hTC hCt)
      (by rw [hCh, hσT]), hσT, hTe]
  rw [Obligations.Growing.projAC_state_at hrun hz] at hC
  obtain ⟨s, hs, hts, hfg⟩ := Healing.toFG_attest (hrun.upTo h0).toLocalRun hz
    ((Trace.upTo_callAt_of_le _ le_rfl).mpr (Compose.projAC_callAt.1 hpc)) hcall
    (by rwa [RunTrace.upTo_state_of_le hrun.time_mono le_rfl])
  rw [RunTrace.upTo_state_of_le hrun.time_mono le_rfl, Trace.upTo_state tr z leR1] at hfg
  have hs' : tr.CallAt z (r + 1) (.fg (.attest C s)) := ((Trace.upTo_callAt _).mp hs).2
  have hts' : tr.time (r + 1) = tr.time r := hts
  have hz1 : z ∈ H (tr.time (r + 1)) := hts' ▸ hz
  have hσe : (tr.state z (r + 1)).fg.σ ((tr.state z (r + 1)).fg.σ C.root).Th =
      (tr.state y m).fg.σ T.root := by rw [hfg, hCTh, hσT]
  cases s with
  | some att =>
    have hcl := (hrun.cutLaw z _ _ hs' hz1).1
    change (tr.state z (r + 1)).record.createAtt z ((tr.state z (r + 1)).fg.σ
      ((tr.state z (r + 1)).fg.σ C.root).Th) = some (att, _) at hcl
    exact ⟨r + 1, att, ⟨C, hs'⟩, hts'.le, by rw [(ProtocolBlocks.createAtt_fields hcl).2.1, hσe]⟩
  | none =>
    have hcl := (hrun.cutLaw z _ _ hs' hz1).1
    change (tr.state z (r + 1)).record.createAtt z ((tr.state z (r + 1)).fg.σ
      ((tr.state z (r + 1)).fg.σ C.root).Th) = none at hcl
    rw [hσe] at hcl
    rcases FG.Record.createAtt_eq_none.1 hcl with ⟨hl, hl'⟩ | hb
    · obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 hl
      have := record_entry_eq_at hp h0 leR1 hzz hrb hhT (Or.inr (Or.inr hr'))
        (covered_of_anc ho hTB) ⟨y, m, t, ht, hle, hy, hT, rfl, hTe⟩
      exact absurd (by rw [hr', this, hTe]) hl'
    · obtain ⟨k, hk, att, hsk, hah, -⟩ :=
        (Consensus.Goldilocks.Growing.LocalRun.client_record_origin
          hrun.toLocalRun h0 leR1 hz _ _).1 hb
      exact ⟨k, att, hsk, (hrun.time_mono hk.le).trans hts'.le, hah⟩

/-- A bounded same-height report of a node honest at the report and at `c_z` supplies the exact
entry attestation, with historical finality permission checked at the actual signing cut. -/
theorem row_of_report_at {cm : Time → Finset (Fin sp.n)} {βK : ℚ}
    (hp : ResetPremisesUpTo tr H proposer dg g ΔF a b cm βK hold)
    {z : Fin sp.n} {r : Nat} (hzz : z ∈ H (max (cutZ sp.toParams g) (tr.time r)))
    {ell : ACLabel (goldilocksNode sp)} {C : AC.Blk sp.n (List (FG.Att sp.n))}
    (hrep : AC.ToFGAt tr.projAC z r ell C) (hrb : tr.time r ≤ b)
    {T : AC.Blk sp.n (List (FG.Att sp.n))} {y : Fin sp.n} {m : Nat} {t : Time} (ht : 0 ≤ t)
    (hle : ∀ q < m, tr.time q ≤ t) (hy : y ∈ H t) (hT : T ∈ (tr.state y m).fg.tree)
    {σT : FG.ChainState sp.n} (hσ : (tr.state y m).fg.σ T.root = σT) (hTe : σT.Th = T.root)
    (hhT : HZ tr H g + 1 ≤ σT.h) (hhj : σT.previousHeightJustified → HZ tr H g + 1 ≤ σT.hj)
    (hTC : Anc (tr.HonestBlocksAt H) T C)
    (hCh : ((tr.state z r).fg.σ C.root).h = σT.h) :
    ∃ j att, tr.SignAt z j att ∧ tr.time j ≤ tr.time r ∧ att.val = z ∧
      att.h = σT.h ∧ att.T = T.root ∧ att.timeout = false ∧
      (σT.previousHeightJustified → att.fin = some (σT.hj, σT.J)) := by
  have ho := hp.high_or_covered_at hzz hrep hrb (by rw [hCh]; exact hhT)
  have hC : C ∈ tr.HonestBlocksAt H := ⟨z, r, _, hp.run.time_nonneg r,
    (fun _ hq => hp.run.time_mono hq.le), hp.run.antitone (le_max_right _ _) hzz,
    toFG_mem_tree_at hp.run (hp.run.antitone (le_max_right _ _) hzz) hrep⟩
  obtain ⟨j, att, hs, htj, hh⟩ :=
    hp.sign_of_report_at hzz hrep hrb ht hle hy hT hσ hTe hhT hTC hCh ho hTC
  subst hσ
  have hzj := hp.run.antitone (max_le_max le_rfl htj) hzz
  have hjb := htj.trans hrb
  have hz := hp.run.antitone (le_max_right _ _) hzj
  have hj0 := hp.run.time_nonneg j
  have hlej : ∀ q < j, tr.time q ≤ tr.time j := fun _ hq => hp.run.time_mono hq.le
  obtain ⟨hv, hroot, htimeout⟩ :=
    hp.row_target_of_sign_at hzj hs hjb ht hle hy hT rfl hTe hhT ho hC hTC hh
  refine ⟨j, att, hs, htj, hv, hh, hroot, htimeout, fun hb => ?_⟩
  -- the signer's record permits the predecessor, a covered entry at a high height
  have hcT := covered_of_anc ho hTC
  obtain ⟨E, hE, hcE, hEe, -, -, hfin, -⟩ := signed_entry_at hp hzj hs hjb (hh ▸ hhT)
  obtain rfl := covered_entry_eq hp hcE hcT hEe ⟨y, m, t, ht, hle, hy, hT, hh.symm, hTe⟩
  rw [σ_eq_honest_at hp.run hp.noColl hj0 hlej hz ht hle hy hE hT] at hfin
  obtain ⟨J, hJ, hJT, hJr, hJh, hJe⟩ :=
    (ProtocolBlocks.chain_pairs_entry (fg_reachable_at hp.run ht hle hy) hT).1 hb.1
  have heq {r} hr := (record_entry_eq_at hp hj0 hlej hzj hjb (hhj hb) (r := r) hr
    (covered_of_anc hcT (honest_anc_of_store_anc_at ht hle hy hJT))
    ⟨y, m, t, ht, hle, hy, hJ, hJh, hJe⟩).trans hJr
  have hperm : (tr.state z j).record.permits ((tr.state y m).fg.σ E.root).hj
      ((tr.state y m).fg.σ E.root).J := by
    refine ⟨?_, timeout_empty_before_at hp hj0 hzj hjb j hlej _ (hhj hb), ?_⟩
    · rcases ht' : (tr.state z j).record.target _ with _ | r
      exacts [Or.inl rfl, Or.inr (by rw [heq (Or.inl ht')])]
    · rcases hl : (tr.state z j).record.lock _ with _ | r
      exacts [Or.inl rfl, Or.inr (by rw [heq (Or.inr (Or.inr hl))])]
  simp only [hfin, FG.Record.finalityPair, hb, hperm, ↓reduceIte]

end ResetPremisesUpTo

end Consensus.Goldilocks.Healing.Growing

end
