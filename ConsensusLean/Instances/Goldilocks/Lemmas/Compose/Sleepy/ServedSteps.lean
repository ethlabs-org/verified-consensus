module
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Tick
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ViewFacts
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.ServedBase
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Chain
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Provenance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Compare
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.FrameFrozen
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transfer
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.HonestPool
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Persist.Vote
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Service.Kernel.SuffixRelay
public import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordWrites
import ConsensusLean.Instances.Goldilocks.Lemmas.Compose.Sleepy.RecordHistory
import ConsensusLean.Lemmas.Tactic.Linarith
public import ConsensusLean.Instances.Goldilocks.Milestones.Statements.Compose.Service

public section

/-! # Goldilocks under `Sleepy`: the steps of the served head

The chain-generic steps of `Compose/Sleepy/Served`, which imports them privately, shared with the
growing-fault forms (`Growing/Sleepy/Node/ServedRead`): the record step (`record_step_of`), the
served cuts of the latest view's slot (`tickAt_acCall`, `not_before_tick`,
`latest_slot_tick_at_read`), the read invariant (`ReadAtCut`, `ReadInvWith`, `ReadSyncOrService`),
the honest head in the frame (`honest_head_in_frame_at_read`), the delivery of votes in the latest
view (`latest_vote_delivered`, with `latestView_lt_six`), the record's label or lock
(`record_label_or_lock`), and the head support at a read (`head_support_at`,
`read_head_support_of`), given the latest view's majority for an older origin of the record's block.
-/

namespace Consensus.Goldilocks.Compose

open AC (ACParams Vote Payload)

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

set_option linter.unusedVariables false in
/-- The record step over a chain `Ch` of pairwise compatible honest blocks that holds the
record's block, `Σ.F`, and the selections of the cut. -/
theorem record_step_of {ini} (hrun : GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {y : Fin sp.n} (hy : y ∈ H) (i : Nat) {Ch : AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    (hcomp : ∀ X Y, X ∈ tr.HonestBlocks H → Y ∈ tr.HonestBlocks H → Ch X → Ch Y →
      Compatible (tr.HonestBlocks H) X Y)
    (hrec : ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y i).ac.latestConfirmed ∧ Ch C)
    (hFc : Ch (tr.state y i).fg.F)
    (hnew : ∀ C s CV, AC.ResultAt tr.projAC y i s C CV ∨ AC.OptimisticLockAt tr.projAC y i s C CV →
      Ch C) :
    ∀ E ∈ tr.HonestBlocks H, E.root = (tr.state y i).ac.latestConfirmed →
      ∃ E' ∈ tr.HonestBlocks H, E'.root = (tr.state y (i + 1)).ac.latestConfirmed ∧
        Anc (tr.HonestBlocks H) E E' := by
  intro E hE hEr
  have hac := (goldilocks_ac_projection_from hrun hnc).localRun
  have hU := hac.coherent
  have hst : ∀ k, tr.projAC.state y k = (tr.state y k).ac := projAC_state hrun.toLocalRun hy
  by_cases hcall : ∃ ℓ, tr.projAC.CallAt y i ℓ
  swap
  · refine ⟨E, hE, ?_, .refl⟩
    rw [← hst, tr.projAC.state_succ_of_not fun ℓ h => hcall ⟨ℓ, h⟩, hst]
    exact hEr
  obtain ⟨ℓ, hc⟩ := hcall
  obtain ⟨hΦ, hΦU⟩ := AC.frameIn_of_callAt hac hy hc
  have hw := call_writes hac hy hc
  rw [← tr.projAC.state_succ_of_call hc, hst, hst] at hw
  rw [writes_iff] at hw
  have hfr : ℓ.frame = Node.frame (tr.state y i) := frame_of_projAC hrun hy hc
  obtain ⟨C₀, hC₀, hC₀r, hEc⟩ := hrec
  obtain rfl : E = C₀ := hU.1 hE ⟨y, hy, i, hC₀⟩ (hEr.trans hC₀r.symm)
  -- each write keeps the record's block or moves it to a descendant, in `y`'s tree and on the chain
  suffices key : ∃ E' ∈ (tr.state y i).fg.tree, E'.root = (tr.state y (i + 1)).ac.latestConfirmed ∧
      Anc (tr.HonestBlocks H) E E' ∧ Ch E' by
    obtain ⟨E', hE', hE'r, hEE', -⟩ := key
    exact ⟨E', ⟨y, hy, i, hE'⟩, hE'r, hEE'⟩
  generalize (tr.state y (i + 1)).ac.latestConfirmed = r at hw ⊢
  induction hw with
  | refl => exact ⟨E, hC₀, hEr, .refl, hEc⟩
  | tail _ hstep ih =>
    obtain ⟨E₁, hE₁, hE₁r, hEE₁, hc₁⟩ := ih
    obtain ⟨C, hC, ⟨s, CV, hO⟩, hk | ⟨hn, rfl⟩⟩ := hstep
    · exact ⟨E₁, hE₁, hE₁r.trans hk.2.symm, hEE₁, hc₁⟩
    have hCc : Ch C := hnew C s CV hO
    refine ⟨C, (hfr ▸ hC).1, rfl, hEE₁.trans ?_, hCc⟩
    refine (hcomp _ _ ⟨y, hy, i, hE₁⟩ (hΦU hC) hc₁ hCc).resolve_right fun h => hn ?_
    have hFC := (hΦ.rooted.2 C hC).mono hΦU
    rw [hfr] at hFC
    have hT : E₁ ∈ ℓ.frame.tree := hfr ▸ ⟨hE₁, honest_held_anc hrun hnc hy (hFC.trans h) hE₁⟩
    exact ⟨E₁, hT, hE₁r, ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hC h hT⟩

/-- The first cut of a tick is the AC's tick call. -/
theorem tickAt_acCall {y : Fin sp.n} {j : Nat} {T : Time} (hT : tr.TickAt proposer dg y j T) :
    ∃ ℓ, tr.projAC.CallAt y j ℓ ∧ ℓ.call = .tick ∧ tr.time j = T := by
  obtain ⟨x, fgDue, hg⟩ := hT
  obtain ⟨ℓ, hc, hl, ht⟩ :=
    tick_first_cut (A := goldilocksNode sp) (tr := tr) proposer dg y hg
  exact ⟨ℓ, projAC_callAt.2 hl, hc, ht⟩

/-- A call of an honest node at a time `T` where it is joined is not before its tick at `T`: at
one time restarts come first, then the tick, and a restart at `T` is not joined at `T`. -/
theorem not_before_tick {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H)
    {i j₁ : Nat} (hc : tr.IsCall y i) (hj : tr.JoinedAt y (tr.time i))
    (hT : tr.TickAt proposer dg y j₁ (tr.time i)) (hij : i < j₁) : False := by
  obtain ⟨x₁, fgDue₁, hj₁⟩ := hT
  obtain ⟨c, hcc⟩ := hc
  obtain ⟨j₀, e, hg, hj₀i, hij₀⟩ := hrun.grouped y hy i c hcc
  have hph := hrun.phase_order y hy y hy j₀ j₁ _ e (.tick x₁ fgDue₁) hg hj₁ (by omega) (.inl rfl)
  cases e with
  | tick x fgDue =>
    exact absurd (hrun.tick_unique y hy j₀ j₁ _ ⟨x, fgDue, hg⟩ ⟨x₁, fgDue₁, hj₁⟩) (by omega)
  | restart =>
    have hlen : (Node.exec proposer dg y (tr.state y j₀) (tr.time i) .restart).2.length = 1 := rfl
    obtain ⟨hn0, -, -, -, hl0⟩ := hg.2.1 0 (by rw [hlen]; omega)
    obtain rfl : i = j₀ := by rw [hlen] at hij₀; omega
    simp only [Nat.add_zero] at hn0 hl0
    obtain ⟨hpos, h⟩ := hj i ⟨_, ⟨hn0, hl0⟩, rfl⟩ le_rfl
    rw [sp.slotTime_eq] at h
    have hσ := (AC.ts_le_iff_le_slot sp (hrun.time_nonneg i) (sp.slot (tr.time i))).2 le_rfl
    have h1 : ((sp.toParams.slotOf (tr.time i) - 1 : Nat) : Int) + 1 = sp.slot (tr.time i) := by
      simp only [ACParams.slot]; omega
    have h2 : sp.ts (sp.slot (tr.time i) : Int) =
        4 * sp.Δ * ((sp.toParams.slotOf (tr.time i) - 1 : Nat) : Int) + 4 * sp.Δ := by
      simp only [ACParams.ts]; rw [← h1]; ring
    linarith [sp.toParams.hΔ]
  | block B => simp [Node.Event.phase] at hph
  | message m => simp [Node.Event.phase] at hph
  | attestation a => simp [Node.Event.phase] at hph

/-- `y`'s state before cut `i`, read at the time `t ≥ 0`: every earlier cut is at or before `t`,
cut `i` at or after it, `y`'s tick at `t` (if any) at or before cut `i`, and `y` is awake and
joined at `t`. -/
structure ReadAtCut (proposer : Nat → Fin sp.n)
    (dg : Digest (List (FG.Att sp.n)) (Payload sp.n))
    (tr : GoldilocksTrace sp) (y : Fin sp.n) (i : Nat) (t : Time) : Prop where
  /-- The read time is from `0` on. -/
  nonneg : 0 ≤ t
  /-- Every cut before `i` is at or before `t`. -/
  before : ∀ k < i, tr.time k ≤ t
  /-- Cut `i` is at or after `t`. -/
  after : t ≤ tr.time i
  /-- `y`'s tick at `t` is at or before cut `i`. -/
  tick : ∀ k, tr.TickAt proposer dg y k t → k ≤ i
  /-- `y` is awake at `t`. -/
  awake : tr.awake y t
  /-- `y` is joined at `t`. -/
  joined : tr.JoinedAt y t

/-- What the head support at a read of `y` before cut `i` at `t` reads of the invariant: a chain
`Ch` of pairwise compatible honest blocks, closed under ancestors, that holds the record's block,
the stored locks and the caches; origins `O`, among them those whose event precedes the cut,
viable at the cuts up to `i` and extended by the earlier honest votes of later slots; and the
service `Service` (`ReadSyncOrService` at the served head). `Compose/Sleepy/Served` builds it
under `Sleepy` from the full invariant, or from the invariant up to `b ≥ t`. -/
structure ReadInvWith (tr : GoldilocksTrace sp) (H : Set (Fin sp.n))
    (Ch : AC.Blk sp.n (List (FG.Att sp.n)) → Prop)
    (O : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop) (y : Fin sp.n) (i : Nat) (t : Time)
    (Service : Prop) : Prop where
  compat : ∀ X Y, X ∈ tr.HonestBlocks H → Y ∈ tr.HonestBlocks H → Ch X → Ch Y →
    Compatible (tr.HonestBlocks H) X Y
  anc : ∀ A B, A ∈ tr.HonestBlocks H → Anc (tr.HonestBlocks H) A B → Ch B → Ch A
  record : ∃ C ∈ (tr.state y i).fg.tree, C.root = (tr.state y i).ac.latestConfirmed ∧ Ch C
  locks : ∀ l ∈ (tr.state y i).ac.locks, ∃ L ∈ (tr.state y i).fg.tree, L.root = l.block ∧ Ch L
  caches : Ch (tr.state y i).fg.F ∧ Ch (tr.state y i).fg.J
  origin : ∀ C s, OriginBefore tr H C s i → O C s
  viable : ∀ m ≤ i, ∀ C s, O C s → C ∈ (Node.frame (tr.state y m)).tree →
    (Node.frame (tr.state y m)).Anc C (Node.frame (tr.state y m)).F ∨
      C ∈ (Node.frame (tr.state y m)).viableTree (Node.frame (tr.state y m)).tree
  vote_extends : ∀ C s, O C s → ∀ x ∈ H, ∀ k < i, ∀ e, AC.VoteAt tr.projAC x k e →
    s < e.msg.slot → AC.VoteExtends (tr.HonestBlocks H) e.msg C
  sync : Service

abbrev ReadSyncOrService (tr : GoldilocksTrace sp) (H : Set (Fin sp.n)) (t : Time) :=
  SyncAC (goldilocksNode sp) H (tr.HonestBlocks H) 0 (t - sp.Δ) tr.projAC ∨
    AC.ServiceBefore H (tr.HonestBlocks H) t tr.projAC

/-- The slot of a time `t ≥ 0` is at most one after the latest view's slot at `t`. -/
private theorem slot_le_latestView {t : Time} (ht0 : 0 ≤ t) (A : AC.ACState sp.n)
    (Φ : AC.Frm sp.n (List (FG.Att sp.n))) :
    (sp.slot t : Int) ≤ (AC.latestView sp A Φ t).2 + 1 := by
  have h : sp.ts (sp.slot t) < sp.ts ((AC.latestView sp A Φ t).2 + 2) :=
    ((AC.ts_le_iff_le_slot sp ht0 _).2 le_rfl).trans_lt
      (((AC.latestView_snd_eq_iff sp ht0).mp rfl).2.trans
        (by simp only [ACParams.ts]; linarith [sp.toParams.hΔ]))
  have := (AC.ts_lt_iff sp).1 h
  omega

/-- At a read of an honest node at `t`, with `l` the latest view's slot at `t`: `t_l + 2Δ ≤ t`, the
node's restarts up to `t` are at or before `t_l`, and it ran its AC tick at `t_l + 2Δ` at a cut
`j ≤ i`, with no restart from then to cut `i`. -/
private theorem latest_slot_call {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {t : Time} (hrd : ReadAtCut proposer dg tr y i t)
    {L : Nat} (hL : (L : Int) =
      (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2) :
    sp.ts L + 2 * sp.Δ ≤ t ∧ (∀ r, tr.RestartAt y r → tr.time r ≤ t → tr.time r ≤ sp.ts L) ∧
      ∃ j ≤ i, ∃ ℓ, tr.projAC.CallAt y j ℓ ∧ ℓ.call = .tick ∧
        tr.projAC.time j = sp.ts L + 2 * sp.Δ ∧
        (∀ r ≤ j, tr.projAC.RestartAt y r → tr.projAC.time r ≤ sp.ts L) ∧
        ∀ r, j ≤ r → r < i → ¬ tr.projAC.RestartAt y r := by
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hTt := ((AC.latestView_snd_eq_iff sp hrd.nonneg).mp hL.symm).1
  have hres : ∀ r, tr.RestartAt y r → tr.time r ≤ t → tr.time r ≤ sp.ts L := by
    intro r hr htr
    obtain ⟨-, h⟩ := hrd.joined r hr htr
    rw [sp.slotTime_eq] at h
    have hσ := slot_le_latestView hrd.nonneg (tr.state y i).ac (Node.frame (tr.state y i))
    have : ((sp.toParams.slotOf t - 1 : Nat) : Int) ≤ L := by
      simp only [ACParams.slot] at hσ; omega
    exact h.trans (mul_le_mul_of_nonneg_left this (AC.four_delta_pos sp).le)
  have hT0 : 0 ≤ sp.ts L + 2 * sp.Δ := by simp only [ACParams.ts]; positivity
  have hwT : tr.awake y (sp.ts L + 2 * sp.Δ) := by
    rcases hTt.lt_or_eq with hlt | heq
    · by_contra hn
      obtain ⟨k, hk, hk1, hk2⟩ := hrun.restart_at_wake y hy _ _ hT0 hlt hn hrd.awake
      linarith [hres k hk hk2]
    · rw [heq]; exact hrd.awake
  obtain ⟨j, hj⟩ := hrun.tick_of_awake y hy _ hT0
    (Dvd.intro (4 * (L : Int) + 2) (by simp only [ACParams.ts]; ring)) hwT
  obtain ⟨ℓ, hc, hcall, ht⟩ := tickAt_acCall hj
  refine ⟨hTt, hres, j, ?_, ℓ, hc, hcall, ht, fun r hr hrr => hres r (projAC_restartAt.1 hrr)
    ((hrun.time_mono hr).trans (ht.trans_le hTt)), fun r h₁ h₂ hrr => ?_⟩
  · rcases hTt.lt_or_eq with hlt | heq
    · by_contra hji
      linarith [hrd.after, hrun.time_mono (not_le.1 hji).le]
    · exact hrd.tick j (heq ▸ hj)
  · linarith [hres r (projAC_restartAt.1 hrr) (hrd.before r h₂), hrun.time_mono h₁]

/-- **The tick of the latest view's slot at a read.** At a read of an honest node at `t`, with
`l` the latest view's slot at `t`: `t_l + 2Δ ≤ t`, the node's restarts up to `t` are at or before
`t_l`, and it ran its AC tick at `t_l + 2Δ` at a cut at or before `i`. -/
theorem latest_slot_tick_at_read {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    {y : Fin sp.n} (hy : y ∈ H)
    {i : Nat} {t : Time} (hrd : ReadAtCut proposer dg tr y i t)
    {L : Nat} (hL : (L : Int) =
      (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2) :
    sp.ts L + 2 * sp.Δ ≤ t ∧
      (∀ r, tr.RestartAt y r → tr.time r ≤ t → tr.time r ≤ sp.ts L) ∧
      ∃ j ≤ i, ∃ ℓ, tr.projAC.CallAt y j ℓ ∧ tr.time j = sp.ts L + 2 * sp.Δ :=
  have ⟨hTt, hres, j, hj, ℓ, hc, _, ht, _⟩ := latest_slot_call hrun hy hrd hL
  ⟨hTt, hres, j, hj, ℓ, hc, ht⟩

/-- The service of a read, as window service from `0`. -/
private theorem ReadSyncOrService.window {t : Time} (h : ReadSyncOrService tr H t) :
    AC.ServiceWindowBefore H (tr.HonestBlocks H) 0 t tr.projAC := by
  refine h.elim (fun h => AC.serviceWindowBefore_of_sync ?_) id
  have hd : ∀ y j i, tr.projAC.deadline y j (tr.projAC.time i) ≤ t →
      tr.projAC.time i ≤ t - sp.Δ := fun y j i hb =>
    le_sub_iff_add_le.2 ((projAC_deadline y j _ ▸ tr.self_add_le_deadline y j _ sp.Δ).trans hb)
  exact ⟨fun x hx i m hm h0 y hy j ℓ hc hb => h.1 x hx i m hm h0 (hd y j i hb) y hy j ℓ hc,
    fun x hx i B hB h0 y hy j ℓ hc hb => h.2 x hx i B hB h0 (hd y j i hb) y hy j ℓ hc⟩

/-- **An honest head reaches a read node** (acceptance relay): at a read at `t`, with `l` the
latest view's slot, the head `Hd` of an honest slot-`l` vote that extends the node's `Σ.F` is in
its frame, with a finite stamp: the voter accepted it before its vote, and it is relayed to the
node before `t_l + 2Δ` (by its tick then), with no restart since. -/
theorem honest_head_in_frame_at_read {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} {i : Nat} {t : Time} (hsync : ReadSyncOrService tr H t ∨ ∃ a,
      SyncACWindowBefore H (tr.HonestBlocks H) a t tr.projAC ∧
      CatchACWindowBefore tr.projAC H (tr.HonestBlocks H) a (2 * sp.Δ) t ∧
      a ≤ sp.ts (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2)
    (hy : y ∈ H)
    (hrd : ReadAtCut proposer dg tr y i t) {L : Nat}
    (hL : (L : Int) = (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2)
    {x : Fin sp.n} (hx : x ∈ H) {j' : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : AC.VoteAt tr.projAC x j' e) (hes : e.msg.slot = L)
    {Hd : AC.Blk sp.n (List (FG.Att sp.n))} (hHd : Hd ∈ tr.HonestBlocks H)
    (hHdr : Hd.root = e.msg.head) (hF : Anc (tr.HonestBlocks H) (tr.state y i).fg.F Hd) :
    Hd ∈ (Node.frame (tr.state y i)).tree ∧ (tr.projAC.state y i).blockStamp Hd.root < ⊤ := by
  have hr := (goldilocks_ac_projection_from hrun hnc).localRun
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨hTt, -, jc, hjci, ℓj, hcj, htick, htj, hres, hnr⟩ :=
    latest_slot_call hrun hy hrd hL
  obtain ⟨ℓ', hcall, hem⟩ := hv
  obtain ⟨⟨Hd', hHd'Φ, hHd'r, -⟩, htj'⟩ := cast_head_fcRoot hr hrun.vstart hx ⟨hcall, hem⟩
  obtain rfl : Hd' = Hd := hr.coherent.1 ((AC.frameIn_of_callAt hr hx hcall).2 hHd'Φ) hHd
    (hHd'r.trans hHdr.symm)
  rw [hes] at htj'
  have hgr := fg_grows hrun hy hjci
  have hframe := frame_of_projAC hrun hy hcj
  -- in either case there is window service from some `a`, with older acceptances caught up by then
  obtain ⟨a, κ, hw, hcatch, ha⟩ : ∃ a κ,
      AC.ServiceWindowBefore H (tr.HonestBlocks H) a t tr.projAC ∧
      CatchACWindowBefore tr.projAC H (tr.HonestBlocks H) a κ t ∧ a + κ ≤ tr.projAC.time jc := by
    rcases hsync with h | ⟨a, h, hcatch, ha⟩
    · exact ⟨0, 0, h.window, ⟨fun _ _ k _ _ hk => absurd hk (not_lt.2 (hr.time_nonneg k))⟩,
        by simpa using hr.time_nonneg jc⟩
    · exact ⟨a, _, AC.serviceWindowBefore_of_sync h, hcatch, by rw [htj, hL]; linarith⟩
  have hj : Hd' ∈ ℓj.frame.tree := by
    refine ServiceKernel.relay_mem_window_before hr hw hcatch hx hy hHd hcj (htj.trans_le hTt) ha
      hres ?_ (by rw [hframe]; exact hgr.2.trans hF)
    refine (frame_anc_accepted hr hx j' ℓ' hcall Hd' hHd'Φ Hd' .refl).imp_right
      fun ⟨k, hk, hkA⟩ => ⟨k, hkA, ?_⟩
    rw [htj]
    linarith [max_le ((hr.time_mono hk).trans htj') (le_add_of_nonneg_right hΔ.le)]
  have ht := hgr.1 (hframe ▸ hj).1
  refine ⟨⟨ht, honest_held_anc hrun hnc hy hF ht⟩, blockStamp_finite hr hy hjci hnr ?_⟩
  refine (AC.blockStamp_lt_of_acceptedBefore sp hr hrun.vstart hy hcj hj
    (T := tr.projAC.time jc + sp.Δ) ((frame_anc_accepted hr hy jc ℓj hcj Hd' hj Hd' .refl).imp_right
      fun ⟨k, hk, hkA⟩ => ⟨k, hkA, by linarith [hr.time_mono hk]⟩)
    (fun k hk _ => by linarith [hr.time_mono hk]) (Or.inr (by simp [htick]))).trans
    (WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _))

/-- **An honest vote of the latest view's slot reaches a read node's pool** (Sync): at a read at
`t`, with `l` the latest view's slot, a slot-`l` vote of an honest validator, cast by `t_l + Δ`,
is processed or retained by the node's tick at `t_l + 2Δ ≤ t`, with no restart since, so it is
in the node's slot-`l` pool before the read. -/
theorem latest_vote_delivered {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} {i : Nat} {t : Time}
    (hsync : ReadSyncOrService tr H t ∨ ∃ a,
      SyncACWindowBefore H (tr.HonestBlocks H) a t tr.projAC ∧
      a ≤ sp.ts (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2)
    (hy : y ∈ H)
    (hrd : ReadAtCut proposer dg tr y i t) {L : Nat}
    (hL : (L : Int) = (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2)
    {x : Fin sp.n} (hx : x ∈ H) {k : Nat} {e : AC.Em sp (List (FG.Att sp.n))}
    (hv : AC.VoteAt tr.projAC x k e) (hes : e.msg.slot = L) :
    e.msg ∈ (tr.state y i).ac.pool L := by
  have hrun' := goldilocks_ac_projection_from hrun hnc
  have hr := hrun'.localRun
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  obtain ⟨hTt, -, jc, hjci, ℓj, hcj, -, htj, hres, hnr⟩ :=
    latest_slot_call hrun hy hrd hL
  obtain ⟨ℓ, hck, he⟩ := hv
  obtain ⟨hval, hsl', -, -⟩ := AC.castAt_spec hr hx ⟨hck, he⟩
  have hk : tr.projAC.time k ≤ sp.ts L + sp.Δ :=
    hes ▸ (cast_head_fcRoot hr hrun.vstart hx ⟨hck, he⟩).2
  have hk0 : sp.ts L ≤ tr.projAC.time k :=
    (AC.ts_le_iff_le_slot sp (hr.time_nonneg k) L).2 (by omega)
  obtain ⟨a, hw, ha⟩ : ∃ a, AC.ServiceWindowBefore H (tr.HonestBlocks H) a t tr.projAC ∧
      a ≤ tr.projAC.time k := by
    rcases hsync with h | ⟨a, h, ha⟩
    · exact ⟨0, h.window, hr.time_nonneg k⟩
    · exact ⟨a, AC.serviceWindowBefore_of_sync h, ha.trans (hL ▸ hk0)⟩
  have hts : sp.ts ((L + 1 : Nat) : Int) = sp.ts L + 4 * sp.Δ := by
    simp only [ACParams.ts]; push_cast; ring
  rw [← projAC_state hrun.toLocalRun hy i]
  refine AC.pool_mono hr hy hjci hnr L ?_
  have h := AC.sync_window_before_forward hr hw hx ⟨ℓ, hck, Or.inl ⟨e, he, rfl⟩⟩ ha
    (by linarith) hy hcj (fun r h₁ h₂ => (hres r h₁ h₂).trans hk0) (by linarith) fun τ h₁ h₂ => by
      rw [hes, AC.slot_of_mem sp L (hk0.trans h₁) (by linarith)]; omega
  rw [hes, hval] at h
  exact h.resolve_right (AC.honest_pool_not_equivocator hr hrun.vstart hrun'.honest hy _ L hx)

/-- A read at `t ≥ 0` is before `t_l + 6Δ`, with `l` the latest view's slot at `t`. -/
theorem latestView_lt_six {A : AC.ACState sp.n} {Φ : AC.Frm sp.n (List (FG.Att sp.n))}
    {t : Time} (ht0 : 0 ≤ t) {L : Nat} (hL : (L : Int) = (AC.latestView sp A Φ t).2) :
    t < sp.ts L + 6 * sp.Δ := by
  exact ((AC.latestView_snd_eq_iff sp ht0).mp hL.symm).2

/-- **The record's label or its fast lock**: read at a time `t` at or after
every cut before `i` (so `t ≥ 0` unless the record is genesis), a record block `R` of the frame
that is not at or below `F` is an origin of a label below the latest view's slot at `t` (a
result, or an optimistic selection of an older slot), or a live lock block at `t` (an optimistic
selection of the current slot, or of the previous one before `t_σ + 2Δ`, whose fast lock is still
stored on `R`). -/
theorem record_label_or_lock {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {t : Time}
    {Ch : AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    {O : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop}
    (hI : ReadInvWith tr H Ch O y i t (ReadSyncOrService tr H t))
    (hle : ∀ k < i, tr.time k ≤ t) {R : AC.Blk sp.n (List (FG.Att sp.n))} (hR : RecordAt tr y i R)
    (hRf : ¬ (Node.frame (tr.state y i)).Anc R (Node.frame (tr.state y i)).F) :
    0 ≤ t ∧ (R ∈ AC.liveLockBlocks sp (tr.state y i).ac.locks (Node.frame (tr.state y i)) t ∨
      ∃ j, O R j ∧ (j : Int) <
        (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2) := by
  have hr := (goldilocks_ac_projection_from hrun hnc).localRun
  have hU := hr.coherent
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hΦ : FrameOK (Node.frame (tr.state y i)) :=
    Store.frame_realization _ _ _ _ (fg_reachable hrun.toLocalRun hy i)
  have hΦU : (Node.frame (tr.state y i)).tree ⊆ tr.HonestBlocks H := fun X hX => ⟨y, hy, i, hX.1⟩
  have hst := projAC_state hrun.toLocalRun hy i
  have hOb : ∀ k < i, ∀ C s CV, AC.ResultAt tr.projAC y k s C CV ∨
      AC.OptimisticLockAt tr.projAC y k s C CV → O C s :=
    fun k hk C s CV h => hI.origin C s (originBefore_iff.2 ⟨y, hy, k, hk, CV, h⟩)
  rcases record_writer_of_ac hr hrun.vstart hy (O := O) i
      (fun k hk C s CV h => hOb k hk C s CV (Or.inr h)) (fun k hk ℓ hc C hC s hO => by
        rw [frame_of_projAC hrun hy hc] at hC ⊢
        exact (hI.viable k hk.le C s hO hC).symm) with
    hg | ⟨k, hki, ℓk, hck, C, hCk, hCr, hres | ⟨⟨CV, hOk⟩, hlock⟩⟩
  · -- genesis is at or below `Σ.F`
    obtain rfl := honest_eq_genesis hrun hU (hΦU hR.1) (hR.2.trans (hst ▸ hg))
    exact absurd (ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hR.1
      (honest_genesis_anc hrun (hΦU hΦ.rooted.1)).2 hΦ.rooted.1) hRf
  all_goals
    obtain rfl : R = C := hU.1 (hΦU hR.1) ((AC.frameIn_of_callAt hr hy hck).2 hCk)
      (hR.2.trans (hst ▸ hCr.symm))
    have hki' : tr.time k ≤ t := hle k hki
    have ht0 : 0 ≤ t := (hr.time_nonneg k).trans hki'
    refine ⟨ht0, ?_⟩
  · -- a result: its label is below the latest view's slot
    obtain ⟨s, CV, hRes⟩ := hres
    refine Or.inr ⟨s, hOb k hki R s CV (Or.inl hRes), (AC.ts_lt_iff sp).1 ?_⟩
    obtain ⟨-, ⟨-, -, htk, -⟩, -⟩ := hRes
    have htk' : tr.time k = sp.ts s + 6 * sp.Δ := htk
    linarith [((AC.latestView_snd_eq_iff sp ht0 (A := (tr.state y i).ac)
      (Φ := Node.frame (tr.state y i))).mp rfl).2]
  · -- an optimistic selection: an older label, or its fast lock is still stored on `R`
    have hO : O R (sp.slot (tr.time k)) := hOb k hki R _ CV (Or.inr hOk)
    refine or_iff_not_imp_right.2 fun hn => ?_
    have hs : sp.slot t ≤ sp.slot (tr.time k) + 1 := by
      have := slot_le_latestView ht0 (tr.state y i).ac (Node.frame (tr.state y i))
      have := not_lt.1 fun h => hn ⟨_, hO, h⟩
      omega
    have hRk : R ∈ (tr.state y k).fg.tree := (frame_of_projAC hrun hy hck ▸ hCk).1
    obtain ⟨e, he, hl⟩ := hlock fun m' h₁ h₂ ℓ' hc' => by
      refine ⟨(AC.slot_mono sp (hr.time_nonneg m') (hle m' h₂)).trans hs, ?_⟩
      rw [frame_of_projAC hrun hy hc']
      have hRm := (fg_grows hrun hy h₁.le).1 hRk
      exact ⟨hRm, honest_held_anc hrun hnc hy
        ((fg_grows hrun hy h₂.le).2.trans ((hΦ.rooted.2 R hR.1).mono hΦU)) hRm⟩
    refine ⟨hR.1, _, ⟨_, hst ▸ hl, R, hR.1, rfl,
      show _ ≤ e from hs.trans ((Nat.le_succ _).trans he), rfl⟩, ?_⟩
    rw [AC.viableAncestor_self hΦ hR.1 (hI.viable i le_rfl R _ hO hR.1).symm]

/-- **G1, G2 at a read**: the state of an honest node before cut `i` read at `t`, with every
earlier cut at or before `t`, given the latest view's majority at `t ≥ 0` for each origin label
of the record's block `R` below the latest view's slot (`hmaj`): the anchor at `t` is
compatible with `R`, and `R` is at or below it, or viable with a strict majority of the latest
view's voters at `t` as supporters. -/
theorem head_support_at {ini} (hrun : GoldilocksRun proposer dg H tr ini) (hnc : NoCollRun dg tr)
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {t : Time}
    {Ch : AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    {O : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop}
    (hI : ReadInvWith tr H Ch O y i t (ReadSyncOrService tr H t))
    (hle : ∀ k < i, tr.time k ≤ t) {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hR : RecordAt tr y i R)
    (hmaj : 0 ≤ t → ∀ j, O R j →
      (j : Int) < (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2 →
      (AC.voters (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i))
          t).1.votes).ncard <
        2 * (AC.supporters (Node.frame (tr.state y i))
          (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).1
          (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2 R).ncard) :
    Compatible (Node.frame (tr.state y i)).tree
        (AC.getAnchor sp (tr.state y i).ac (Node.frame (tr.state y i)) t) R ∧
      ((Node.frame (tr.state y i)).Anc R
          (AC.getAnchor sp (tr.state y i).ac (Node.frame (tr.state y i)) t) ∨
        (R ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree ∧
          (AC.voters (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i))
              t).1.votes).ncard <
            2 * (AC.supporters (Node.frame (tr.state y i))
              (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).1
              (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2
              R).ncard)) := by
  have hac := (goldilocks_ac_projection_from hrun hnc).localRun
  have hU := hac.coherent
  have hΦ : FrameOK (Node.frame (tr.state y i)) :=
    Store.frame_realization _ _ _ _ (fg_reachable hrun.toLocalRun hy i)
  have hΦU : (Node.frame (tr.state y i)).tree ⊆ tr.HonestBlocks H :=
    fun X hX => ⟨y, hy, i, hX.1⟩
  -- the record's block, the live lock blocks and `F` are on the origin chain
  have hRc : Ch R := by
    obtain ⟨C₀, hC₀, hC₀r, hgo⟩ := hI.record
    obtain rfl : R = C₀ := hU.1 (hΦU hR.1) ⟨y, hy, i, hC₀⟩ (hR.2.trans hC₀r.symm)
    exact hgo
  set Φ := Node.frame (tr.state y i)
  have hlive : ∀ X ∈ AC.liveLockBlocks sp (tr.state y i).ac.locks Φ t, Ch X := by
    intro X hX
    obtain ⟨l, hl, B, hB, hBr, -, rfl⟩ := AC.mem_liveLockBlocks hΦ hX
    obtain ⟨L, hL, hLr, hLc⟩ := hI.locks l hl
    obtain rfl : B = L := hU.1 (hΦU hB) ⟨y, hy, i, hL⟩ (hBr.trans hLr.symm)
    exact hI.anc _ _ (hΦU hX.1) ((AC.viableAncestor_anc hΦ hB).2.mono hΦU) hLc
  have hcomp : ∀ X Y, X ∈ Φ.tree → Y ∈ Φ.tree → Ch X → Ch Y →
      Compatible Φ.tree X Y := fun X Y hX hY hXc hYc =>
    (hI.compat _ _ (hΦU hX) (hΦU hY) hXc hYc).imp
      (fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hX h hY)
      fun h => ProtocolBlocks.Frame.anc_tree_of_anc_U hU hΦ hΦU hY h hX
  obtain ⟨hat, hdom⟩ := AC.anc_getAnchor hΦ (A := (tr.state y i).ac) (t := t)
    fun X hX Y hY => hcomp X Y hX.1 hY.1 (hlive X hX) (hlive Y hY)
  have hac : Ch (AC.getAnchor sp (tr.state y i).ac Φ t) := by
    rcases AC.getAnchor_mem_liveLockBlocks_union_finalized (tr.state y i).ac t with h | h
    · exact hlive _ h
    · rw [Set.mem_singleton_iff.1 h]; exact hI.caches.1
  refine ⟨hcomp _ R hat hR.1 hac hRc, ?_⟩
  by_cases hRf : Φ.Anc R Φ.F
  · exact Or.inl (hRf.trans (hdom _ (Or.inr rfl)))
  obtain ⟨ht0, hl | ⟨j, hO, hjl⟩⟩ := record_label_or_lock hrun hnc hy hI hle hR hRf
  · exact Or.inl (hdom R (Or.inl hl))
  · exact Or.inr ⟨(hI.viable i le_rfl R j hO hR.1).resolve_left hRf,
      hmaj ht0 j hO hjl⟩

/-- G1, G2 at a read, from `ReadInv` and the latest view's majority (`hmaj`) at every read cut
whose earlier cuts are at or before `t`. When
the node's tick at `t` is at a cut `≥ i`, it makes no call in between (the tick is its first event
at `t`), so the read is the one before the tick's cut. -/
theorem read_head_support_of {ini} (hrun : GoldilocksRun proposer dg H tr ini)
    (hnc : NoCollRun dg tr) {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {t : Time}
    {Ch : AC.Blk sp.n (List (FG.Att sp.n)) → Prop}
    {O : AC.Blk sp.n (List (FG.Att sp.n)) → Nat → Prop}
    (hI : ∀ m, (∀ k < m, tr.time k ≤ t) → tr.time m ≤ tr.time i →
      ReadInvWith tr H Ch O y m t (ReadSyncOrService tr H t))
    (hle : ∀ k < i, tr.time k ≤ t) (hti : t ≤ tr.time i)
    (hwj : 0 ≤ t → tr.awake y t ∧ tr.JoinedAt y t) {R : AC.Blk sp.n (List (FG.Att sp.n))}
    (hR : RecordAt tr y i R)
    (hmaj : ∀ m, (∀ k < m, tr.time k ≤ t) → tr.time m ≤ tr.time i →
      ReadAtCut proposer dg tr y m t → RecordAt tr y m R → ∀ j, O R j →
      (j : Int) < (AC.latestView sp (tr.state y m).ac (Node.frame (tr.state y m)) t).2 →
      (AC.voters (AC.latestView sp (tr.state y m).ac (Node.frame (tr.state y m))
          t).1.votes).ncard <
        2 * (AC.supporters (Node.frame (tr.state y m))
          (AC.latestView sp (tr.state y m).ac (Node.frame (tr.state y m)) t).1
          (AC.latestView sp (tr.state y m).ac (Node.frame (tr.state y m)) t).2 R).ncard) :
    Compatible (Node.frame (tr.state y i)).tree
        (AC.getAnchor sp (tr.state y i).ac (Node.frame (tr.state y i)) t) R ∧
      ((Node.frame (tr.state y i)).Anc R
          (AC.getAnchor sp (tr.state y i).ac (Node.frame (tr.state y i)) t) ∨
        (R ∈ (Node.frame (tr.state y i)).viableTree (Node.frame (tr.state y i)).tree ∧
          (AC.voters (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i))
              t).1.votes).ncard <
            2 * (AC.supporters (Node.frame (tr.state y i))
              (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).1
              (AC.latestView sp (tr.state y i).ac (Node.frame (tr.state y i)) t).2
              R).ncard)) := by
  -- the read is the one before a cut `m` with the same state
  obtain ⟨m, hs, hlem, hmi, hrd⟩ : ∃ m, tr.state y m = tr.state y i ∧ (∀ k < m, tr.time k ≤ t) ∧
      tr.time m ≤ tr.time i ∧ (0 ≤ t → ReadAtCut proposer dg tr y m t) := by
    by_cases hT : ∃ j₁, i ≤ j₁ ∧ tr.TickAt proposer dg y j₁ t
    swap
    · exact ⟨i, rfl, hle, le_rfl, fun ht0 => ⟨ht0, hle, hti,
        fun k hk => not_lt.1 fun hik => hT ⟨k, hik.le, hk⟩, (hwj ht0).1, (hwj ht0).2⟩⟩
    obtain ⟨j₁, hij, hT⟩ := hT
    obtain ⟨-, -, -, ht₁⟩ := tickAt_acCall hT
    obtain ⟨hw, hj⟩ := hwj (ht₁ ▸ hrun.time_nonneg j₁)
    have hle₁ : ∀ k < j₁, tr.time k ≤ t := fun k hk => ht₁ ▸ hrun.time_mono hk.le
    refine ⟨j₁, ?_, hle₁, ht₁.trans_le hti, fun ht0 =>
      ⟨ht0, hle₁, ht₁.ge, fun k hk => (hrun.tick_unique y hy k j₁ t hk hT).le, hw, hj⟩⟩
    -- no call of `y` in `[i, j₁)`: it would be at `t`, before the tick
    suffices hst : ∀ m, i ≤ m → m ≤ j₁ → tr.state y m = tr.state y i from hst j₁ hij le_rfl
    intro m him
    induction m, him using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ m him ih =>
      intro hm
      have htm : tr.time m = t := le_antisymm (hle₁ m hm) (hti.trans (hrun.time_mono him))
      rw [tr.state_succ_of_not fun c hc => not_before_tick hrun hy ⟨c, hc⟩ (htm.symm ▸ hj)
        (htm.symm ▸ hT) hm, ih (by omega)]
  have hRm : RecordAt tr y m R := by rw [RecordAt, hs]; exact hR
  have h := head_support_at hrun hnc hy (hI m hlem hmi) hlem hRm
    fun ht0 => hmaj m hlem hmi (hrd ht0) hRm
  rwa [hs] at h

end Consensus.Goldilocks.Compose

end
