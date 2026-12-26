module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Start
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Walk
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.Invariant
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.TickRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Locks
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.BuilderRelease
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryCast
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OwnEmission
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.RunAncestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Sleepy.CastCarry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.AnchorCompare
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Ledger
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.NextSlotViable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadClock
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReaderBatch
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Regular
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.WalkSpanDomain
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # A payload committee member's head is the honest block of the slot

In a run that is sleepy from a start, let `B` be the honest proposal of a later slot `s`, and let
every honest HEAD of the slot be for `B`. A ready member then runs its payload walk at
`t_s + 2Δ`, and the walk ends at `B` (`ptc_head_eq`): the honest HEADs of the slot have arrived and
are a majority (`read_majority`), and everything that the member still acts on from before is at or
below `B` (`eventFrom_le_block`). -/

namespace Consensus.EpbsGoldilocks

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {st : Start}

namespace AC

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {Φ : Frame sp.n} {t : Time}

/-- The regular update keeps the pools, the receipts and the member's own guards. -/
theorem regular_keeps (s : Nat) :
    (regular sp A Φ t s).heads = A.heads ∧ (regular sp A Φ t s).blocks = A.blocks ∧
      (regular sp A Φ t s).envelopes = A.envelopes ∧
      (regular sp A Φ t s).observations = A.observations ∧
      (regular sp A Φ t s).mayPtc = A.mayPtc ∧
      (regular sp A Φ t s).sampledSlot = A.sampledSlot := by
  classical
  unfold regular
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [record]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem headView_congr {n : Nat} {Φ : Frame n} {A U : State n}
    (hh : U.heads = A.heads) (hb : U.blocks = A.blocks)
    (he : U.envelopes = A.envelopes) (s : Nat) (c : ETime) :
    U.headView Φ s c = A.headView Φ s c := by
  have : U.headStamp Φ = A.headStamp Φ := by
    funext v
    unfold State.headStamp State.targetStamp
    rw [hb, he]
  unfold State.headView
  rw [hh, this]

theorem domain_congr {A U : State sp.n} (he : U.envelopes = A.envelopes)
    (ho : U.observations = A.observations) (S : Set (Beacon sp.n)) (x : Node) :
    domain sp U Φ S x ↔ domain sp A Φ S x := by
  unfold domain State.holds State.sampled
  rw [he, ho]

end AC

private theorem eraseFrame_eq {n : Nat} {Φ : Frame n} (h : ∀ X ∈ Φ.tree, eraseBlock X = X)
    (hF : Φ.F ∈ Φ.tree) (hv : Φ.viableHeads ⊆ Φ.tree) : eraseFrame Φ = Φ := by
  have fixed (S : Set (Beacon n)) (hS : S ⊆ Φ.tree) : eraseBlock '' S = S := by
    ext X
    refine ⟨?_, fun hX => ⟨X, hX, h X (hS hX)⟩⟩
    rintro ⟨Y, hY, rfl⟩
    rwa [h Y (hS hY)]
  unfold eraseFrame
  rw [fixed _ fun _ h => h, h _ hF, fixed _ hv]

/-- At an honest cut the frame holds no payment evidence. -/
theorem eraseFrame_atCut (hv : (epbsSystem ep V).Valid r) {y : V} {k : Nat}
    (hk : HonestCut r y k) :
    eraseFrame (Goldilocks.Node.frame (Reads.atCut r y k).node) =
      Goldilocks.Node.frame (Reads.atCut r y k).node := by
  obtain ⟨-, -, hF, -⟩ := rawFrame_wellFormed r y k
  exact eraseFrame_eq (fun X hX => (store_honest_erased hv hk hX.1).2) hF
    fun X hX => ⟨hX.1, hX.2.1⟩

private theorem eraseState_eq {n : Nat} {A : State n}
    (h : A.blocks.map (Prod.map eraseBlock id) = A.blocks) : eraseState A = A := by
  unfold eraseState
  rw [h]

/-- The AC block log holds no payment evidence. -/
theorem eraseState_atCut (y : V) (k : Nat) :
    eraseState (Reads.atCut r y k).node.ac = (Reads.atCut r y k).node.ac := by
  have h : ((Reads.atCut r y k).node.ac.blocks.map (Prod.map eraseBlock id)) =
      (Reads.atCut r y k).node.ac.blocks := by
    conv_rhs => rw [← List.map_id (Reads.atCut r y k).node.ac.blocks]
    refine List.map_congr_left fun e he => Prod.ext ?_ rfl
    obtain ⟨-, -, D, -, hD⟩ := (Family.headers_iff _).mp (Family.headers_atCut r y k) e he
    change eraseBlock e.1 = e.1
    exact hD ▸ eraseBlock_idem D
  exact eraseState_eq h

/-- **Every node confirmed from the start on, up to `t_s + 2Δ`, is at or below `B`**, when every
honest HEAD of slot `s` is for `B`. -/
theorem eventFrom_le_block (sleepy : SleepyFrom r st) (svc : ACService r st.gst r.2.horizon)
    {B : Beacon (Fintype.card V)} (hs : st.slot < B.slot)
    (hvotes : ∀ a j, EmittedAt r a j → a.slot = B.slot → a.target = ⟨B.root, .pending⟩)
    (y : V) (hT : 4 * r.1.ΔAC * B.slot + r.1.ΔAC ≤ r.2.horizon) {n : Nat}
    (hn : ∀ i < n, evtTime r i < 4 * r.1.ΔAC * (B.slot + 1 : Nat)) {c : Node}
    (hc : EventFrom r st n c) : RunExtends r c ⟨B.root, .pending⟩ := by
  have hv := sleepy.clean.1
  obtain ⟨a, j, ha, has⟩ := vote_exists sleepy y hs.le hT
  rcases eventFrom_iff.mp hc with rfl | ⟨w, i, p, m, hi, hw, hσ, hc⟩
  · exact hvotes a j ha has ▸ sleepy.start_le_vote svc ha (hs.le.trans has.ge)
  have hm : m ≤ B.slot := by
    by_contra! h
    have h1 := slotStart_le (E := r.1) (Nat.succ_le_of_lt h)
    have h2 := event_label_le hv hc
    have h3 := hn i hi
    linarith
  rcases hm.lt_or_eq with h | rfl
  · exact hvotes a j ha has ▸ sleepy.confirmed_le_vote svc hw hσ hc ha (has ▸ h)
  · obtain ⟨-, n', -, v, -, hv', -, hvs, hcv⟩ := hc.sleepy_supporter sleepy svc hσ hw
      (((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_le_horizon (i + 1)
        hc.event_lt_length)
    rwa [hvotes v n' hv' hvs] at hcv

/-- **The payload walk of a ready member ends at the honest block of the slot.** The walk runs in
the tick at `t_s + 2Δ`, after the regular update of the previous slot. -/
theorem ptc_head_eq (sleepy : SleepyFrom r st) (svc : ACService r st.gst r.2.horizon)
    {i m : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hm : B.slot = m + 1)
    (hs : st.slot < B.slot)
    (hvotes : ∀ a j, EmittedAt r a j → a.slot = B.slot → a.target = ⟨B.root, .pending⟩)
    {y : V} (hy : ReadyRead ep r y (updateTime r m)) {g : Nat}
    (hg : r.2.events[g]? = some (.tick y (updateTime r m)))
    (hjoin : AC.joined (Family.params (Reads.atCut r y g)) (eraseState (Reads.atCut r y g).node.ac)
      (updateTime r m)) :
    let L := Reads.atCut r y g
    let sp := Family.params L
    let Φ := Goldilocks.Node.frame L.node
    ∀ input, let U := AC.regular sp {L.node.ac with input} Φ (updateTime r m) m
      B ∈ Φ.tree ∧ (AC.walk sp U Φ (updateTime r m) false true).2.2.head = B := by
  intro L sp Φ input U
  obtain ⟨hUh, hUb, hUe, hUo, -, -⟩ := AC.regular_keeps (sp := sp)
    (A := {L.node.ac with input}) (Φ := Φ) (t := updateTime r m) m
  have hv := sleepy.clean.1
  have hΔ := r.1.ΔAC_pos
  have hl := (Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv
  have hgl : g < r.2.events.length := (List.getElem?_eq_some_iff.mp hg).1
  have htg : evtTime r g = updateTime r m := time_of_tick hg
  have hcg : r.2.cutTime g ≤ updateTime r m :=
    htg ▸ hl.cutTime_mono g (g + 1) (Nat.le_succ g) hgl
  have hcut : HonestCut r y g := ⟨hgl.le, fun hf => hy.2.2.1 (r.2.faultyAt_mono hcg hf)⟩
  have hT : updateTime r m = 4 * r.1.ΔAC * B.slot + 2 * r.1.ΔAC := by
    rw [hm]; unfold updateTime; push_cast; linarith
  have hslotT : sp.slot (updateTime r m) = B.slot := (slot_updateTime L m).trans hm.symm
  have hhor : 4 * r.1.ΔAC * B.slot + r.1.ΔAC ≤ r.2.horizon := by have := hy.2.1; linarith
  let b : Node := ⟨B.root, .pending⟩
  have hBH := honestProposal_mem_honestBlocks (r := r) hv sleepy.clean.2 hB
    (proposed_slot_pos hB.1)
  have hbb : RunExtends r b b := ⟨B, hBH, .refl⟩
  -- everything confirmed before the tick is at or below `B`
  have hbelow : ∀ c, EventFrom r st g c → RunExtends r c b := fun c hc =>
    eventFrom_le_block sleepy svc hs hvotes y hhor (fun i hi => by
      have := evtTime_mono hv hi.le hgl
      rw [htg, hT] at this
      push_cast; linarith) hc
  have hP : ∀ c, EventFrom r st g c → CompatibleNodes r c b := fun c hc => Or.inl (hbelow c hc)
  obtain ⟨c₀, hc₀, hFc⟩ := sleepy.finalized_atCut hcut
  have hFb : RunExtends r ⟨L.node.fg.F.root, .pending⟩ b := hFc.trans (hbelow c₀ hc₀)
  -- the member holds `B`
  obtain ⟨a, j, ha, has⟩ := vote_exists sleepy y hs.le hhor
  have hγ : st.gst ≤ 4 * r.1.ΔAC * m + 5 * r.1.ΔAC := by
    have h := sleepy.gst_le_deadline hs.le
    rw [hm] at h; push_cast at h; linarith
  have hud : updateTime r m ≤ updateTime r m + 4 * r.1.ΔAC := by linarith
  have W : UpdateWindow r y g m g (updateTime r m) :=
    ⟨hg, hy, le_rfl, hud, hjoin, le_rfl, hgl.le, hcg⟩
  obtain ⟨q, hq, hqa, hhon⟩ := emittedAt_iff.mp ha
  obtain ⟨⟨-, hjl, -⟩, hjt, -, hhi⟩ := head_cast_sends hv hq hqa
  obtain ⟨T, hTx, hTr⟩ := emitted_target_held hv hq hqa
  obtain rfl : T = B := honestBlocks_root_inj sleepy.clean (honestBlocks_of_cut hv ⟨hjl,
    (hjt ▸ hhon : r.2.point.HonestAt _ (evtTime r j))⟩ hTx) hBH
    (hTr.trans (by rw [hvotes a j ha has]))
  obtain ⟨hTk, -⟩ := (next_reader sleepy.clean svc W hγ).block_in_time (z := b) (hjt ▸ hhon) hjl
    (by rw [← hm, ← has]; exact hhi) hTx rfl hFb
  have hBΦ : T ∈ Φ.tree := target_frame sleepy.clean hcut hTk (x := b) rfl hFb
  refine ⟨hBΦ, ?_⟩
  obtain ⟨hTree, hRoot, hF, hanch⟩ := rawFrame_wellFormed r y g
  have hE := eraseFrame_atCut hv hcut
  have frame {x z : Node} (hx : ∃ X ∈ Φ.tree, X.root = x.root) (hz : ∃ Z ∈ Φ.tree, Z.root = z.root)
      (h : RunExtends r x z) : Extends Φ x z := by
    have := extends_frame_of_run sleepy.clean hcut (x := x) (z := z) (by rwa [hE]) (by rwa [hE]) h
    rwa [hE] at this
  have hbΦ : ∃ X ∈ Φ.tree, X.root = b.root := ⟨T, hBΦ, rfl⟩
  have hpast : st.Past r (updateTime r m) := Start.past_iff.mpr (.inr (by
    have h1 := slotStart_le (E := r.1) (Nat.succ_le_of_lt hs)
    rw [hT]; linarith))
  -- a live lock of the member is at or below `B`
  have hold : ∀ l ∈ L.node.ac.locks, sp.slot (updateTime r m) ≤ l.expiry →
      (∃ X ∈ Φ.tree, X.root = l.target.root) → Extends Φ l.target b := fun l hl hlive hlΦ => by
    obtain ⟨c, hc, hlc⟩ := sleepy.live_lock_from hcut hpast hl hlive
    exact frame hlΦ hbΦ (hlc.trans (hbelow c hc))
  obtain ⟨Hs, hHs, hmaj, hvote⟩ := read_majority sleepy svc (hm ▸ hs.le) W hFb hbΦ
    (fun a j ha has => hvotes a j ha (has.trans hm.symm) ▸ hbb)
  have hW : U.headView Φ (sp.slot (updateTime r m)) ⊤ = L.node.ac.headView Φ (m + 1) ⊤ :=
    (congrArg (fun s => U.headView Φ s ⊤) (hslotT.trans hm)).trans
      (AC.headView_congr hUh hUb hUe (m + 1) ⊤)
  refine AC.ptcWalk_beacon hTree hRoot hF hBΦ hslotT.symm (fun X hX => ?_) (hanch b hbΦ)
    (fun l hl hlive hlΦ => Or.inr ?_) (fun x hx => (AC.domain_congr hUe hUo _ _).mpr
      (walkSpan_domain sleepy hcut hP (hbelow _ .start) ⟨T, sleepy.viable_atCut hcut hBΦ rfl hP
        (hbelow _ .start), rfl, Or.inl rfl⟩ x hx)) hW Hs hHs hmaj hvote
  · exact (frame_block_slot_le_clock hv hgl.le hX).trans
      (Family.params_slot_mono L (le_trans (by
        obtain ⟨-, -, h, -⟩ := Family.key_time_queuedHeads r hv y hgl.le
        cases g <;> exact h) hcg))
  · rcases AC.regular_locks hl with h | h | ⟨x, hx, hlx⟩
    · exact hold l h hlive hlΦ
    · obtain ⟨l₀, h₀, he₀, hr₀, -, -, hx₀, -, hle⟩ := AC.mem_live h
      exact hle.trans (hold l₀ h₀ he₀ hr₀)
    · have hyg : r.2.point.HonestAt y (evtTime r g) := htg ▸ hy.2.2.1
      obtain ⟨⟨p, hp⟩, -⟩ := tick_regular r hv hg hjoin (c := x) (by
        rw [AC.regularView_eq, hE, eraseState_atCut]; exact hx)
      have hxb := sleepy.confirmed_le_vote svc hyg (by omega) hp ha (by omega)
      rw [hvotes a j ha has] at hxb
      exact hlx.trans (frame (root_of_extends hlΦ hlx) hbΦ hxb)

end Consensus.EpbsGoldilocks

end
