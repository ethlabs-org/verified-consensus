module
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Contract.Actions
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.Relay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.High
public import ConsensusLean.ProtocolBlocks.Lemmas.Healing.FG.Quorum
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Projection.Run
import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Retention.RecordsCore
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Goldilocks Healing, HR.4: the run's event order at a slot start and at its late tick

The local run facts behind the report-time bound (`Retention/Prefix`), on a run with no
collisions, with no reset, retention or service premise; the static prefix argument and its
growing-fault siblings read them on the honest prefix they need:

* **pools at a slot start** (`admit_pool_mem`, `receipt_pool_mem`, `step_pool_new`): at a slot
  start, a call other than a vote delivery takes in no vote but the node's own and those of the
  block it receives;
* **one signing per attestation** (`sign_unique`): an honest client refuses to
  sign a height pair it sent already;
* **the slot-start write** (`slot_start_optimistic`): an optimistic write of slot `m` before a
  signing at `t_m` counts only the signer's slot-`m` votes, so the committee size is at most one
  and the signer's own vote is at or before the write;
* **the late tick** (`vote_before_late_delivery`): a block accepted at `t_m + Δ` does not precede
  the recipient's slot-`m` vote. -/

namespace Consensus.Goldilocks.Healing

open AC (ACParams Payload)

/-! ### Pools at a slot start -/

section Pools

variable {FGP : Type} {sp : AC.ACParams}

/-- A vote in a pool after an admission was there before, or is the admitted vote. -/
theorem admit_pool_mem {A : AC.ACState sp.n} {t : Time} {m w : AC.Vote sp.n} {s : Nat}
    (h : w ∈ (AC.admitVote sp A t m).pool s) : w ∈ A.pool s ∨ w = m := by
  exact (AC.admit_pool_mem h).imp_right And.left

/-- A vote in a pool after a block's receipt was there before (the receipt only stamps the
block), or is a vote of the block. -/
theorem receipt_pool_mem {A : AC.ACState sp.n} {t : Time} {B : AC.Blk sp.n FGP}
    {w : AC.Vote sp.n} {s : Nat} (h : w ∈ (AC.blockReceipt sp A t B).pool s) :
    w ∈ A.pool s ∨ w ∈ AC.declaredHeadVotes B :=
  Or.inl h

private theorem tryVote_pool_mem (self : Fin sp.n) (A : AC.ACState sp.n) (Φ : AC.Frm sp.n FGP)
    (t : Time) {w : AC.Vote sp.n} {s : Nat} (h : w ∈ (AC.tryVote sp self A Φ t).1.pool s) :
    w ∈ A.pool s ∨ w.val = self := by
  revert h
  refine AC.tryVote_ind (P := fun r => w ∈ r.1.pool s → w ∈ A.pool s ∨ w.val = self) Or.inl
    (fun _ _ _ _ h => Or.inl (by simpa using h)) fun _ _ _ _ h => ?_
  rw [AC.optimistic_pool] at h
  rcases admit_pool_mem h with h | rfl
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simp)

/-- At a slot start, a nondelivery call takes only own votes or votes from its input block. -/
theorem step_pool_new (self : Fin sp.n) (A : AC.ACState sp.n) (Φ : AC.Frm sp.n FGP)
    {t : Time} (ht : t = sp.ts (sp.slot t)) (hΔ : 0 < sp.Δ) (c : (AC.goldilocksAC sp FGP).Call)
    (hm : ∀ m, c ≠ .message m) (hc : c ≠ .restart) {w : AC.Vote sp.n} {s : Nat}
    (h : w ∈ ((AC.goldilocksAC sp FGP).step self A Φ t c).1.pool s) :
    w ∈ A.pool s ∨ w.val = self ∨ ∃ B, c = .block B ∧ w ∈ AC.declaredHeadVotes B := by
  cases c with
  | tick =>
    change w ∈ (AC.acOnTick sp self A Φ t).1.pool s at h
    rw [AC.acOnTick_state_eq_phases] at h
    dsimp only at h
    split_ifs at h <;> first
      | exact Or.inl h
      | (exfalso; linarith)
  | proposal =>
    change w ∈ (AC.acProposal sp A Φ t).1.pool s at h
    exact Or.inl (by simpa only [AC.acProposal_state] using h)
  | toFG =>
    change w ∈ (AC.acToFG sp A Φ t).1.pool s at h
    rw [AC.acToFG_state] at h
    exact Or.inl h
  | message m => exact absurd rfl (hm m)
  | block B =>
    change w ∈ (AC.tryVote sp self (AC.optimisticConfirmation sp (AC.blockReceipt sp A t B) Φ t)
      Φ t).1.pool s at h
    rcases tryVote_pool_mem _ _ _ _ h with h | h
    · rw [AC.optimistic_pool] at h
      exact Or.inl h
    · exact Or.inr (Or.inl h)
  | restart => exact absurd rfl hc

end Pools

/-! ### One signing per attestation -/

variable {sp : ACParams}
  {proposer : Nat → Fin sp.n} {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)}
  {H : Set (Fin sp.n)} {tr : GoldilocksTrace sp}

/-- The entries recorded by an honest client only grow. -/
private theorem entry_succ {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : GoldilocksRun proposer dg H tr ini)
    {v : Fin sp.n} (hv : v ∈ H)
    (c : Nat) {h T : Nat} (hb : (tr.state v c).record.target h = some T ∨
      T ∈ (tr.state v c).record.timeout h) :
    (tr.state v (c + 1)).record.target h = some T ∨ T ∈ (tr.state v (c + 1)).record.timeout h := by
  rcases record_step_from hrun.toLocalRun hv c with he | ⟨a, ⟨C, hc⟩, he⟩ <;> rw [he]
  · exact hb
  · obtain ⟨-, -, -, -, -, -, -, -, ht⟩ :=
      FG.Record.createAtt_some (hrun.cutLaw v hv c _ hc).1
    exact (FG.Record.recordAtt_entry_iff ht.mp).2 (Or.inl hb)

/-- **An honest validator signs an attestation at most once**: the record retains its entry,
and `create_attestation` refuses that entry. -/
theorem sign_unique {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : GoldilocksRun proposer dg H tr ini)
    {v : Fin sp.n} (hv : v ∈ H)
    {d d' : Nat} {att : FG.Att sp.n} (hs : tr.SignAt v d att) (hs' : tr.SignAt v d' att) :
    d = d' := by
  wlog hlt : d < d' generalizing d d'
  · exact (lt_or_eq_of_le (not_lt.1 hlt)).elim (fun h => (this hs' hs h).symm) Eq.symm
  obtain ⟨C, hc⟩ := hs
  obtain ⟨C', hc'⟩ := hs'
  have hmem : ∀ c, d + 1 ≤ c → (tr.state v c).record.target att.h = some att.T ∨
      att.T ∈ (tr.state v c).record.timeout att.h := by
    intro c hdc
    induction c, hdc using Nat.le_induction with
    | base =>
      obtain ⟨-, hr, -, -, -, -, -, -, ht⟩ :=
        FG.Record.createAtt_some (hrun.cutLaw v hv d _ hc).1
      rw [tr.state_succ_of_call hc, hr, FG.Record.recordAtt_entry_iff ht.mp]
      exact Or.inr ⟨rfl, rfl⟩
    | succ c _ ih => exact entry_succ hrun hv c ih
  obtain ⟨-, -, -, -, -, -, ht, hm, -⟩ :=
    FG.Record.createAtt_some (hrun.cutLaw v hv d' _ hc').1
  exact ((hmem d' hlt).elim ht hm).elim

/-! ### The slot-start write and the late tick -/

/-- **An optimistic write of slot `m` before a signing at `t_m`** (the signing at a slot start).
The signing is in the signer's tick at `t_m`, and no vote is delivered to the signer at `t_m` by
then (before the tick, the node's cuts at `t_m` are restarts), so every slot-`m` vote in its pools
is its own (`Compose.sendOrAdmit_forward_source`): the pool of the optimistic check holds
slot-`m` votes of the signer only, so three quarters of the committee size is at most one
validator, the committee size is at most one, and the signer's own slot-`m` vote is at or before
the write. -/
theorem slot_start_optimistic {ini}
    (hrun : GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr)
    {v : Fin sp.n} (hv : v ∈ H) {d : Nat} {att : FG.Att sp.n}
    (hs : tr.SignAt v d att) {m : Nat} (hdt : tr.time d = sp.ts m)
    {r : Nat} (hrd : r < d) {D : AC.Blk sp.n (List (FG.Att sp.n))}
    {CV : Set (AC.Vote sp.n)} (hopt : AC.OptimisticLockAt tr.projAC v r m D CV)
    (hcs : 0 < sp.committeeSize) :
    sp.committeeSize ≤ 1 ∧ ∃ j' ≤ r, ∃ e', AC.VoteAt tr.projAC v j' e' ∧ e'.msg.slot = m := by
  have hrun' := Compose.goldilocks_ac_projection_from hrun hnc
  have hr := hrun'.localRun
  obtain ⟨ell, A, hpt, hsl, hsel, -⟩ := hopt
  have hat : ∀ k ≤ d, m ≤ sp.slot (tr.time k) → tr.time k = sp.ts m := fun k hk h =>
    le_antisymm (hdt ▸ hrun.time_mono hk)
      ((AC.ts_le_iff_le_slot sp (hr.time_nonneg k) m).2 (by exact_mod_cast h))
  obtain ⟨C, hcd⟩ := hs
  obtain ⟨j, ev, q, hg, hdj, hq⟩ := Compose.call_in_group hrun.toLocalRun hv hcd
  obtain ⟨x, rfl⟩ := @Compose.signed_only_in_ticks sp.toParams (goldilocksNode sp)
    proposer dg v _ _ _ C att (List.mem_of_getElem? hq)
  have hlen := (List.getElem?_eq_some_iff.1 hq).1
  have hnomsg : ∀ i ≤ d, tr.time i = sp.ts m → ∀ mm, ¬ tr.MsgCallAt v i mm := by
    rintro i hi ht mm ⟨ell', hc, hm⟩
    rcases lt_or_ge i j with hij | hij
    · obtain ⟨_, he, hr'⟩ :=
        Compose.before_tick hrun.toLocalRun hv ⟨x, true, hg⟩ hc hij (ht.trans hdt.symm)
      cases he
      cases hm.symm.trans hr'
    · have hl := (hg.2.1 (i - j) (by omega)).2.2.2.2
      rw [Nat.add_sub_cancel' hij, hc.2] at hl
      cases (exec_ac_call v _ _ _ (Option.some.inj hl ▸ List.getElem_mem (by omega))).2 mm hm
  have hQ : ∀ c ≤ d, ∀ w ∈ (tr.projAC.state v c).pool m, w.val = v := by
    intro c hc w hw
    obtain rfl := AC.state_pool_slot sp hr hrun.vstart hv c m w hw
    obtain ⟨k, hk, hsend, -, hsk⟩ := AC.pool_origin_sent hr hrun.vstart hv c w hw
    rcases Compose.sendOrAdmit_forward_source hrun hv hsend with
      ⟨ell', hc', e, he, rfl⟩ | ⟨hm, -⟩
    · exact (AC.castAt_spec hr hv ⟨Compose.projAC_callAt.2 hc', he⟩).1
    · exact (hnomsg k (by omega) (hat k (by omega) hsk) w hm).elim
  have hP : ∀ w ∈ A.pool m, w.val = v := by
    intro w hw
    obtain ⟨hcv, ⟨mm, hmm, -⟩ | ⟨B, hB, rfl⟩ | ⟨e, he, rfl⟩⟩ := id hpt
    · exact (hnomsg r hrd.le (hat r hrd.le hsl.ge) mm
        ⟨ell, Compose.projAC_callAt.1 hcv, hmm⟩).elim
    · exact hQ r hrd.le w hw
    · rcases admit_pool_mem hw with hw | rfl
      · exact hQ (r + 1) hrd w (AC.readPoint_pool hr hv ⟨hcv, he⟩ hw).1
      · exact (AC.castAt_spec hr hv ⟨hcv, he⟩).1
  have h34 := AC.optimisticSelect_pass hsel
  rw [hsl] at h34
  have hle1 := Set.ncard_le_ncard (t := {v}) (fun i ⟨w, hw, hwi, _⟩ => hwi ▸ hP w hw :
    AC.optimisticVoters sp A ell.frame m D ⊆ {v}) (Set.toFinite _)
  rw [Set.ncard_singleton] at hle1
  refine ⟨by omega, ?_⟩
  obtain ⟨i, w, hw, rfl, -⟩ :=
    Set.nonempty_of_ncard_ne_zero (s := AC.optimisticVoters sp A ell.frame m D) (by omega)
  have hwv := hP w hw
  obtain ⟨hws, j', hj', e', hve', rfl⟩ :=
    AC.optimisticPoint_pool_vote hrun' hv hpt hw (hwv ▸ hv)
  exact ⟨j', hj', e', hwv ▸ hve', hws⟩

/-- **A delivery at `t_m + Δ` comes after the slot-`m` vote** (the
signing at `t_m + Δ`). At a public time a node's deliveries follow its tick, and its tick at
`t_m + Δ` casts its slot-`m` vote unless it voted in slot `m` already; so an honest voter of slot
`m` accepts no block at `t_m + Δ` before its vote. -/
theorem vote_before_late_delivery
    {ini : Fin sp.n → (goldilocksNode sp).State}
    (hrun : GoldilocksRun proposer dg H tr ini) (hnc : Compose.NoCollRun dg tr)
    {y : Fin sp.n} (hy : y ∈ H) {k : Nat}
    {ell : ACLabel (goldilocksNode sp)} {e : AC.Em sp (List (FG.Att sp.n))}
    (hc : AC.CastAt tr.projAC y k ell e) {i : Nat} {W : AC.Blk sp.n (List (FG.Att sp.n))}
    (hA : tr.AcceptAt y i W) (hik : i < k) (ht : tr.time i = sp.ts e.msg.slot + sp.Δ) :
    False := by
  have hr := (Compose.goldilocks_ac_projection_from hrun hnc).localRun
  have hΔ : (0 : Int) < sp.Δ := sp.toParams.hΔ
  obtain ⟨-, hsk, hj, -⟩ := AC.castAt_spec hr hy hc
  have htk : tr.time k = tr.time i := le_antisymm
    (ht ▸ (Compose.cast_head_fcRoot hr hrun.vstart hy hc).2) (hrun.time_mono hik.le)
  have hslot : sp.slot (tr.time i) = e.msg.slot := htk ▸ hsk.symm
  obtain ⟨jt, x, fgDue, hgt⟩ := hrun.tick_of_awake y hy (tr.time i) (hr.time_nonneg i)
    ⟨4 * (e.msg.slot : Int) + 1, by rw [ht]; simp only [ACParams.ts]; ring⟩
    (hrun.awake_of_call y hy i ⟨_, hA⟩)
  obtain ⟨hct, htt⟩ := tick_first_cut hgt
  -- the tick precedes the acceptance: only restarts precede a tick at its time
  have hjti : jt < i := by
    rcases lt_trichotomy jt i with h | rfl | h
    · exact h
    · cases hct.2.symm.trans hA.2
    · obtain ⟨_, he, -⟩ :=
        Compose.before_tick hrun.toLocalRun hy ⟨x, fgDue, hgt⟩ hA h rfl
      cases he
  have hve : AC.VoteAt tr.projAC y k e := ⟨ell, hc⟩
  have huniq : ∀ q < k, ∀ e', AC.VoteAt tr.projAC y q e' → e'.msg.slot ≠ e.msg.slot :=
    fun q hq e' hv hs =>
      hq.ne (AC.one_vote_per_slot sp _ H _ tr.projAC hr y hy q k e' e hv hve hs).1
  have hmay : (tr.projAC.state y jt).mayVote e.msg.slot = true := by
    rw [(AC.trace_mayVote hr hy jt).trans (AC.trace_mayVote hr hy k).symm]
    exact AC.mayVote_of_castAt hr hy hc
  -- the node is joined at its vote, so at its tick
  have hjt : AC.joined sp (tr.projAC.state y jt) (tr.projAC.time jt) := by
    have hpost : AC.joined sp (tr.projAC.post k) (tr.projAC.time k) := by
      unfold AC.joined at hj ⊢
      rwa [AC.restartTime_of_castAt hr hy hc]
    have hrs := (AC.joined_awake sp _ H _ tr.projAC hr y hy k ell hc.1 hpost).2
    unfold AC.joined
    rcases AC.restartTime_state hr hrun.vstart hy jt with h | ⟨r, hrj, hR, h⟩ <;> rw [h]
    · exact bot_le
    · have := hrs r (by omega) hR
      rw [show tr.projAC.time k = tr.projAC.time jt from htk.trans htt.symm] at this
      exact WithBot.coe_le_coe.2 this
  have hslt : sp.slot (tr.projAC.time jt) = e.msg.slot := htt ▸ hslot
  by_cases hvs : (tr.projAC.state y jt).votedSlot = (e.msg.slot : Int)
  · obtain ⟨j', hj', e', hv', hes⟩ :=
      (AC.cast_of_votedSlot hr hrun.vstart hy jt e.msg.slot hvs).resolve_right (by simp [hmay])
    exact huniq j' (by omega) e' hv' hes
  · obtain ⟨R, hb⟩ := AC.voteBranchAt_of_tick hr hy (Compose.projAC_callAt.2 hct) rfl
      (by rw [hslt]; exact htt.trans ht) hjt (by rw [hslt]; exact hvs)
    obtain ⟨e', hc', -, -, hes⟩ := AC.castAt_of_voteBranchAt hr hy hb (by rw [hslt]; exact hmay)
    exact huniq jt (by omega) e' ⟨_, hc'⟩ (hes.trans hslt)

end Consensus.Goldilocks.Healing

end
