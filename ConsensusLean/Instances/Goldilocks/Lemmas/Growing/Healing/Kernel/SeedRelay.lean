module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.AC.Run
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Healing.AC
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Healing.Retention.Defs
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Provenance
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Run.Projection
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Timing
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.Relay
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Setting
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Run.HealingCut

public section

/-! # Historical frame transport for reset seeds

The source and recipient use their own honest prefixes. AC synchrony and
pre-GST catch-up suffice; no stock FG execution or reset record is required.
-/

namespace Consensus.Goldilocks.Compose.Growing.SleepyKernel

open AC (ACParams Payload)

variable {sp : ACParams} {tr : GoldilocksTrace sp} {H : Time → Set (Fin sp.n)}
  {proposer : Nat → Fin sp.n} {ini : Fin sp.n → AC.ACState sp.n} {g b : Time}

/-- A fixed high origin written before a reset is held at every later guarded
honest call; the same transport serves stock and selected reset seeds. -/
theorem high_origin_held_at_call
    (hac : AC.Growing.ACRun proposer tr.projAC H (tr.HonestBlocksAt H) ini)
    (ht : ∀ q, 0 ≤ tr.time q) (hm : Monotone tr.time) (hH : Antitone H)
    (sync : SyncACAt (goldilocksNode sp) H (tr.HonestBlocksAt H) g b tr.projAC)
    (restart : ∀ y k, y ∈ H (tr.time k) → tr.time k ≤ b →
      tr.projAC.RestartAt y k → tr.time k ≤ sp.ts (sp.slot (AC.gbar g) + 1 : Nat))
    (catchUp : ∀ x q D, x ∈ H (tr.time q) → tr.projAC.AcceptAt x q D →
      tr.time q < AC.gbar g → ∀ y i ell, y ∈ H (tr.time i) →
      tr.projAC.CallAt y i ell → AC.gbar g + 2 * sp.Δ ≤ tr.time i →
      Anc (tr.HonestBlocksAt H) ell.frame.F D →
      ∃ k ≤ i, tr.projAC.AcceptAt y k D ∧ tr.time k < AC.gbar g + 2 * sp.Δ)
    {a : Time} (hcut : Healing.cutZ sp.toParams g < a)
    {x : Fin sp.n} {r m : Nat} {O : AC.Blk sp.n (List (FG.Att sp.n))}
    (ho : Healing.Growing.HighOrigin tr H g x r m O) (hr : tr.time r ≤ a)
    {y : Fin sp.n} {j : Nat} {ell : ACLabel (goldilocksNode sp)}
    (hy : y ∈ H (tr.time j)) (hc : tr.projAC.CallAt y j ell)
    (haj : a + sp.Δ ≤ tr.time j) (hjb : tr.time j ≤ b)
    (hF : Anc (tr.HonestBlocksAt H) ell.frame.F O) : O ∈ ell.frame.tree := by
  have hx := hH (le_max_right _ _) ho.1
  have hrx := (hac.upTo (ht r)).localRun
  have hry := (hac.upTo (ht j)).localRun
  have hc' := (Trace.upTo_callAt tr.projAC).mpr (And.intro le_rfl hc)
  obtain ⟨CV, ellx, D, hcx, hfl, hOD⟩ := ho.2.2.1
  obtain ⟨ellx', hcx', hD⟩ := Healing.fastLock_mem hfl
  obtain rfl : ellx = ellx' := Option.some.inj (hcx.2.symm.trans hcx'.2)
  replace hcx := (Trace.upTo_callAt tr.projAC).mpr (And.intro le_rfl hcx)
  have hΦ := AC.frameIn_of_callAt hrx hx hcx
  have hO : O ∈ ellx.frame.tree := hOD ▸ (AC.viableAncestor_anc hΦ.1 hD).1
  -- The origin's writer holds `O`: it is the genesis block, or accepted by then.
  rcases Compose.frame_anc_accepted hrx hx r ellx hcx O hO O .refl with hgen | ⟨q, hqr, ha⟩
  · obtain ⟨G, hGU, hGr, hGp⟩ := AC.genesis_mem_of_call sp hry hy j ell hc'
    obtain rfl : O = G := hac.localRun.coherent.1 (hΦ.2 hO) hGU (hgen.trans hGr.symm)
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).mp hF with he | ⟨c, _, hpar⟩
    · exact he ▸ (AC.frameIn_of_callAt hry hy hc').1.rooted.1
    · exact absurd (hpar.2.2.symm.trans hGp) (Option.some_ne_none _)
  -- An acceptance is relayed after `ḡ`, and caught up before it.
  replace ha := (ACTrace.upTo_acceptAt.mp ha).2
  have hΔ := sp.toParams.hΔ
  have hqa : tr.time q ≤ a := (hm hqr).trans hr
  have hqb : tr.time q ≤ b := by linarith
  have hnext : AC.gbar g < sp.ts (sp.slot (AC.gbar g) + 1 : Nat) :=
    not_le.mp ((AC.ts_le_iff_le_slot sp (AC.gbar_nonneg g)
      ((sp.slot (AC.gbar g) + 1 : Nat) : Int)).not.mpr (by push_cast; omega))
  have hcut' : sp.ts (sp.slot (AC.gbar g) + 1 : Nat) + 2 * sp.Δ ≤ a := by
    rw [ProtocolBlocks.cutZ_eq] at hcut
    simp only [ACParams.ts] at hcut ⊢
    push_cast at hcut ⊢
    linarith
  obtain ⟨k, hkj, hak⟩ : ∃ k ≤ j, tr.projAC.AcceptAt y k O := by
    rcases le_or_gt (AC.gbar g) (tr.time q) with hnew | hpre
    · have hdl : tr.projAC.deadline y j (tr.time q) ≤ tr.time j :=
        (Compose.ac_deadline_le_of_restarts (T := tr.projAC) (c := j)
          (fun k hkj hk => restart y k (hH (hm hkj) hy) ((hm hkj).trans hjb) hk) _).trans
          (by change max _ _ + sp.Δ ≤ _; linarith [max_le hqa (by linarith : _ ≤ a)])
      obtain ⟨k, hkj, hak, _⟩ := sync.2 x q O (hH (hm hqr) hx) ha ((AC.le_gbar g).trans hnew)
        hqb y j ell hy hc hdl hF
      exact ⟨k, hkj, hak⟩
    · obtain ⟨k, hkj, hak, _⟩ :=
        catchUp x q O (hH (hm hqr) hx) ha hpre y j ell hy hc (by linarith) hF
      exact ⟨k, hkj, hak⟩
  exact AC.mem_tree_of_acceptAt sp hry hy (ACTrace.upTo_acceptAt.mpr ⟨hm hkj, hak⟩) hkj hc' hF

end Consensus.Goldilocks.Compose.Growing.SleepyKernel
end
