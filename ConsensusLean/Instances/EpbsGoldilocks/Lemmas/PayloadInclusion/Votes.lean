module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Defs
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Member
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Outage.Arming
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.LockMove
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.OwnEmission
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.EmitOnce
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.Receipt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RoleRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.Adopt
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.SleepyRows.ReadMajority
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Ready payload committee members vote YES for an honest block whose payload is out

Two delays into the slot of an honest block `B`, a ready committee member's walk ends at `B`
(`ptc_head_eq`), and it holds the payload that was sent by `t_s + Δ` (`envelope_by_update`). It has
not voted in the slot before (`sampledSlot_ne`), so its tick emits the YES ballot
(`ready_member_votes_yes`). -/

namespace Consensus.EpbsGoldilocks

open Goldilocks.AC (ACParams)

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}
  {st : Start}

/-- **An envelope for `T`, sent by an honest node by `t_{m+1} + Δ`, is held at a ready reader's
update tick of slot `m`**, two delays into slot `m + 1`. -/
theorem envelope_by_update (hclean : CleanRun r) {γ : Time} (hsvc : ACService r γ r.2.horizon)
    {y : V} {k m : Nat} {u : Time} (hγ : γ ≤ 4 * r.1.ΔAC * m + 5 * r.1.ΔAC)
    (hk : r.2.events[k]? = some (.tick y (updateTime r m)))
    (hy : ReadyRead ep r y u) (hdu : updateTime r m ≤ u) (hud : u ≤ updateTime r m + 4 * r.1.ΔAC)
    (hjoin : AC.joined (Family.params (Reads.atCut r y k)) (eraseState (Reads.atCut r y k).node.ac)
      (updateTime r m))
    {x : V} {i : Nat} {P : Envelope (Fintype.card V)}
    (hx : r.2.point.HonestAt x (evtTime r i)) (hs : SendOrAdmitAt r x i (.envelope P))
    (hi : evtTime r i ≤ 4 * r.1.ΔAC * m + 5 * r.1.ΔAC) {T : Beacon (Fintype.card V)}
    (hPb : P.Binds T id) (hTΦ : T ∈ (Goldilocks.Node.frame (Reads.atCut r y k).node).tree) :
    ∃ p, (P, p) ∈ (Reads.atCut r y k).node.ac.envelopes := by
  have hv := hclean.1
  have htk : evtTime r k = updateTime r m := time_of_tick hk
  have hyk : r.2.point.HonestAt y (evtTime r k) := by
    rw [htk]; exact fun hf => hy.2.2.1 (r.2.faultyAt_mono hdu hf)
  have hdk := next_deadline_le hv hk hy hdu hud le_rfl (max_le hi hγ)
  obtain ⟨e, he, -, henv, -, hcons⟩ := tick_consumes r hv hk hjoin
  obtain ⟨ℓ, hℓ, -⟩ := hcons P ⟨T, hTΦ, hPb⟩
  obtain ⟨use, huse, k', p', e', -, -, -, -, hKeep⟩ :=
    hsvc.message x i (.envelope P) hx hs y k 0 e ℓ hyk he hℓ
      (hdk.trans (hdu.trans hy.2.1)) (hdk.trans htk.symm.le)
  obtain rfl : use = e := Option.some.inj (huse.symm.trans he)
  obtain ⟨t, -, hPt⟩ := hKeep (hcons P ⟨T, hTΦ, hPb⟩)
  exact ⟨t, henv ▸ hPt⟩

/-! ### The member has not voted in the slot before -/

section Sampled

variable {sp : ACParams}

theorem step_sampledSlot (A : State sp.n) (Ψ : Frame sp.n) (t : Time) (self : Fin sp.n)
    (c : (epbsAC sp).Call) :
    ((epbsAC sp).step self A Ψ t c).1.sampledSlot = A.sampledSlot ∨
      (c = .tick ∧ t = sp.ts (sp.slot t) + 2 * sp.Δ ∧
        ((epbsAC sp).step self A Ψ t c).1.sampledSlot = sp.slot t) := by
  classical
  have hreceive (U : State sp.n) (m : Message sp.n) :
      (AC.receive sp U t m).sampledSlot = U.sampledSlot := by
    cases m <;> simp only [AC.receive] <;> (try split) <;> rfl
  have hopt (U : State sp.n) (Φ : Frame sp.n) :
      (AC.optimistic sp U Φ t).sampledSlot = U.sampledSlot := by
    unfold AC.optimistic AC.record
    dsimp only
    split <;> split_ifs <;> rfl
  have hhead (U : State sp.n) (Φ : Frame sp.n) :
      (AC.tryHead sp U Φ t self).1.sampledSlot = U.sampledSlot := by
    unfold AC.tryHead
    dsimp only
    split
    · rfl
    split
    · rfl
    split
    · rfl
    rw [hopt, hreceive]
    rfl
  cases c with
  | tick =>
    change (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1.sampledSlot = A.sampledSlot ∨ _ ∧ _ ∧
      (AC.tick sp (eraseState A) (eraseFrame Ψ) t self).1.sampledSlot = _
    unfold AC.tick
    dsimp only
    split
    · exact Or.inl rfl
    split
    · exact Or.inl (hhead _ _)
    split
    · rename_i ht
      have hU : (if sp.slot t = 0 then eraseState A else
          AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)).sampledSlot =
            A.sampledSlot := by
        split
        · rfl
        · exact (AC.regular_keeps _).2.2.2.2.2
      generalize (if sp.slot t = 0 then eraseState A else
          AC.regular sp (eraseState A) (eraseFrame Ψ) t (sp.slot t - 1)) = U at hU ⊢
      split
      · exact Or.inr ⟨rfl, ht, rfl⟩
      · exact Or.inl hU
    · exact Or.inl rfl
  | proposal =>
    refine Or.inl ?_
    change (AC.proposal sp (eraseState A) (eraseFrame Ψ) t).1.sampledSlot = A.sampledSlot
    unfold AC.proposal
    dsimp only
    split <;> rfl
  | toFG => exact Or.inl rfl
  | restart => exact Or.inl rfl
  | message m => exact Or.inl ((hhead _ _).trans ((hopt _ _).trans (hreceive _ _)))
  | block B =>
    refine Or.inl ((hhead _ _).trans ((hopt _ _).trans ?_))
    split <;> rfl

open Family in
theorem sampledSlot_step {p : Model.Public} (s : Nat) (T : Time) (ok : Wire.Object p.n → Prop)
    (hT : ∀ (L : Local ep p) t, (params L).slot t = s →
      t = (params L).ts ((params L).slot t) + 2 * (params L).Δ → t = T) :
    NodeStepOn ok (fun t => t ≠ T) (fun L : Local ep p => L.node.ac.sampledSlot ≠ s) := by
  have call : ∀ (L : Local ep p) (nd : Goldilocks.NodeState (epbsAC (params L))) (t : Time)
      (c : (epbsAC (params L)).Call), nd.ac.sampledSlot ≠ s → t ≠ T →
      (Goldilocks.Node.acCall L.key nd t c).1.ac.sampledSlot ≠ s := by
    intro L nd t c h ht
    rcases step_sampledSlot (sp := params L) nd.ac (Goldilocks.Node.frame nd) t L.key c with
      h' | ⟨-, h1, h'⟩
    · exact fun he => h (h'.symm.trans he)
    · exact fun he => ht (hT L t (by exact_mod_cast h'.symm.trans he) h1)
  refine ⟨fun L U _ _ hq _ hn => by rw [hn]; exact hq, fun L U _ _ hq _ _ hac => ?_,
    fun L m _ _ hq hG _ => call L L.node L.time (.message m) hq hG,
    fun L B' _ _ hq hG _ => ?_, fun L a _ _ hq _ => hq,
    fun L t _ _ hq hG => call L L.node t .tick hq hG⟩
  · obtain ⟨tal, dec, rcp, inp, blk, ha⟩ := hac
    rw [ha]; exact hq
  · rcases Compat.onBlock_ac L.key L.node L.time B' with h | ⟨fg', h⟩
    · change (Goldilocks.Node.onBlock L.key L.node L.time B').1.ac.sampledSlot ≠ s
      rw [h]; exact hq
    · change (Goldilocks.Node.onBlock L.key L.node L.time B').1.ac.sampledSlot ≠ s
      rw [h]; exact call L { L.node with fg := fg' } L.time (.block B') hq hG

/-- **The tick two delays into a slot emits the member's payload ballot** for the beacon at which
the payload walk ends, after the regular update of the previous slot. -/
theorem tick_ptc {A : State sp.n} {Φ : Frame sp.n} {t : Time} (self : Fin sp.n) {m : Nat}
    (hj : AC.joined sp A t) (hs : sp.slot t = m + 1) (ht : t = sp.ts (sp.slot t) + 2 * sp.Δ)
    (hmay : A.mayPtc (m + 1)) (hsamp : A.sampledSlot ≠ ((m + 1 : Nat) : Int)) :
    let U := AC.regular sp A Φ t m
    ∃ em ∈ (AC.tick sp A Φ t self).2, em.msg = Message.ptc (payloadBallot self (m + 1)
      (AC.walk sp U Φ t false true).2.2.head U.holds U.sampled id) := by
  classical
  intro U
  have hΔ : 0 < sp.Δ := sp.toParams.hΔ
  have hne : t ≠ sp.ts (sp.slot t) + sp.Δ := fun h => by linarith
  have hk := AC.regular_keeps (sp := sp) (A := A) (Φ := Φ) (t := t) m
  have hguard : U.mayPtc (m + 1) = true ∧ U.sampledSlot ≠ ((m + 1 : Nat) : Int) :=
    ⟨hk.2.2.2.2.1 ▸ hmay, hk.2.2.2.2.2 ▸ hsamp⟩
  unfold AC.tick
  rw [ite_eq_right (not_not_intro hj), ite_eq_right hne, ite_eq_left ht, hs]
  simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  rw [ite_eq_left hguard]
  exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩

end Sampled

/-- **Before its tick at `t_{m+1} + 2Δ` a node has not voted on the payload of slot `m + 1`.** -/
theorem sampledSlot_ne (hv : (epbsSystem ep V).Valid r) {y : V} {g m : Nat}
    (hg : r.2.events[g]? = some (.tick y (updateTime r m))) :
    (Reads.atCut r y g).node.ac.sampledSlot ≠ ((m + 1 : Nat) : Int) := by
  have hgl := (List.getElem?_eq_some_iff.mp hg).1
  suffices ∀ i ≤ g, (Reads.atCut r y i).node.ac.sampledSlot ≠ ((m + 1 : Nat) : Int) from
    this g le_rfl
  intro i
  induction i with
  | zero =>
    intro _ h
    change (-1 : Int) = _ at h
    omega
  | succ i ih =>
    intro hi
    by_cases hr : ∃ t, r.2.events[i]? = some (.restart y t)
    · obtain ⟨t, he⟩ := hr
      rw [(Compat.atCut_succ_restart he).2]
      exact ih (by omega)
    refine Family.nodeStepOn_succ_exact r hv (sampledSlot_step (m + 1) (updateTime r m) _ ?_) y i
      (fun e he hn => ?_) (fun t h => hr ⟨t, h⟩) (ih (by omega))
    · intro L t hs ht
      rw [ht, hs]
      unfold updateTime
      change 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC = _
      push_cast; linarith
    -- an event of `y` before the tick at the time of the tick would be a restart
    intro het
    have hil : i < r.2.events.length := by omega
    have e2 : r.2.events[g] = _ := (List.getElem?_eq_some_iff.mp hg).2
    have e1 : r.2.events[i] = _ := (List.getElem?_eq_some_iff.mp he).2
    have hkey := List.pairwise_iff_getElem.mp hv.sorted i g hil hgl (by omega)
    rw [e1, e2] at hkey
    rcases hkey with h | ⟨-, h⟩
    · exact absurd het (ne_of_lt h)
    cases e with
    | restart w t =>
      exact hr ⟨t, by rw [he]; exact congrArg some (by rw [show w = y from hn])⟩
    | deliver w o t => exact absurd h (by simp [Model.Event.phase])
    | tick w t =>
      have : r.2.events[i] = r.2.events[g] := by
        rw [e1, e2, show w = y from hn, show t = updateTime r m from het]
      have := (List.Nodup.getElem_inj_iff hv.nodup).mp this
      omega

private theorem payloadBallot_yes {n s : Nat} {B : Beacon n} {k : Fin n}
    {signed sampled : Envelope n → Prop} (hs : B.slot = s) (h : ReadyPayload B signed sampled id) :
    payloadBallot k s B signed sampled id = yesBallot B k := by
  simp [payloadBallot, yesBallot, hs, h]

/-- **A ready payload committee member votes YES** for the honest block of the slot, when an honest
node sent the payload by one delay into the slot. -/
theorem ready_member_votes_yes (sleepy : SleepyFrom r st) (svc : ACService r st.gst r.2.horizon)
    {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hs : st.slot < B.slot)
    (hvotes : ∀ a j, EmittedAt r a j → a.slot = B.slot → a.target = ⟨B.root, .pending⟩)
    {x : V} {j : Nat} {P : Envelope (Fintype.card V)} (hPb : P.Binds B id)
    (hx : r.2.point.HonestAt x (evtTime r j)) (hsend : SendOrAdmitAt r x j (.envelope P))
    (hsent : evtTime r j ≤ 4 * r.1.ΔAC * B.slot + r.1.ΔAC)
    {k : Fin (Fintype.card V)} (hk : k ∈ r.2.sel (.ptc B.slot))
    (hy : ReadyRead ep r (r.2.key k) (4 * r.1.ΔAC * B.slot + 2 * r.1.ΔAC)) :
    ∃ g, SendOrAdmitAt r (r.2.key k) g (.ptc (yesBallot B k)) ∧
      evtTime r g = 4 * r.1.ΔAC * B.slot + 2 * r.1.ΔAC := by
  classical
  have hv := sleepy.clean.1
  have hΔ := r.1.ΔAC_pos
  obtain ⟨m, hm⟩ : ∃ m, B.slot = m + 1 := ⟨B.slot - 1, by omega⟩
  have hT : 4 * r.1.ΔAC * B.slot + 2 * r.1.ΔAC = updateTime r m := by
    rw [hm]; unfold updateTime; push_cast; linarith
  rw [hT] at hy ⊢
  let y := r.2.key k
  obtain ⟨g, hg, hjoin⟩ := update_tick hv hy le_rfl (by linarith)
  have hgl := (List.getElem?_eq_some_iff.mp hg).1
  have htg : evtTime r g = updateTime r m := time_of_tick hg
  have hcut : HonestCut r y g := by
    refine ⟨hgl.le, fun hf => hy.2.2.1 (r.2.faultyAt_mono ?_ hf)⟩
    have h := ((Model.sysOf_laws epbsSchema (epbsFamily ep) V).trace r hv).cutTime_mono g (g + 1)
      (Nat.le_succ g) hgl
    exact h.trans htg.le
  let L := Reads.atCut r y g
  let sp := Family.params L
  let d := updateTime r m
  let L' := (Model.protoOf (epbsFamily ep) r.1).clock L d (Model.mempool r.2.inbox y d)
  let Φ := Goldilocks.Node.frame L.node
  let A := L'.node.ac
  have hA : eraseState A = A := by
    have h := eraseState_atCut (r := r) y g
    change {eraseState L.node.ac with input := A.input} = {L.node.ac with input := A.input}
    rw [h]
  have hΦ : eraseFrame Φ = Φ := eraseFrame_atCut hv hcut
  -- the log's first entry is the AC tick
  have haw : r.1.awake y d = true := hv.tick_awake y d (List.mem_of_getElem? hg)
  let z := (epbsAC sp).onTick L.key A Φ d
  have hlog : (eventLog r y g)[0]? = some ⟨.duty (.tick d), .ac ⟨.tick, Φ, z.2⟩, A, z.1⟩ := by
    rw [← List.head?_eq_getElem?]
    exact eventLog_tick_first r y g d hg haw (localDuty_selected hv y)
  have hkey : L.key = k := (FGProjection.RunCuts.key_stateBefore r.2
    (Fintype.card_pos_iff.mpr ⟨y⟩) g y).trans (r.2.key.symm_apply_apply k)
  have hslot : sp.slot d = m + 1 := slot_updateTime L m
  have ht : d = sp.ts (sp.slot d) + 2 * sp.Δ := by
    rw [hslot]
    change 4 * r.1.ΔAC * m + 6 * r.1.ΔAC = 4 * r.1.ΔAC * ((m + 1 : Nat) : Int) + 2 * r.1.ΔAC
    push_cast; linarith
  have hj : AC.joined sp A d := by
    have h : AC.joined sp (eraseState L.node.ac) d := hjoin
    rw [eraseState_atCut] at h
    exact h
  have hmay : A.mayPtc (m + 1) := by
    change L.node.ac.mayPtc (m + 1) = true
    rw [(roles_atCut r y g).2]
    refine decide_eq_true ?_
    rw [show r.2.ownKey y = k from r.2.key.symm_apply_apply k, ← hm]
    exact hk
  obtain ⟨em, hem, hmsg⟩ := tick_ptc (Φ := Φ) L.key hj hslot ht hmay (sampledSlot_ne hv hg)
  let U := AC.regular sp A Φ d m
  obtain ⟨-, -, h3, h4, -, -⟩ := AC.regular_keeps (sp := sp) (A := A) (Φ := Φ) (t := d) m
  obtain ⟨hBΦ, hhead⟩ := ptc_head_eq sleepy svc hB hm hs hvotes hy hg hjoin
    A.input
  -- the member holds the payload
  have hready : ReadyPayload B U.holds U.sampled id := by
    obtain ⟨p, hp⟩ := envelope_by_update sleepy.clean svc
      (by
        have h := sleepy.gst_le_deadline hs.le
        rw [hm] at h; push_cast at h; linarith)
      hg hy le_rfl (by linarith) hjoin hx hsend (by rw [hm] at hsent; push_cast at hsent; linarith)
      hPb hBΦ
    obtain ⟨u, hu⟩ := envelope_stamped r.2 hv y hgl.le _ hp
    refine ⟨P, ⟨p, ?_⟩, hPb, ⟨u, ?_⟩⟩
    · rw [h3]; exact hp
    · rw [h4]; exact hu
  refine ⟨g, ⟨trivial, hgl, _, List.mem_of_getElem? hlog, _, rfl, Or.inl ⟨em, ?_, ?_⟩⟩, htg⟩
  · change em ∈ (AC.tick sp (eraseState A) (eraseFrame Φ) d L.key).2
    rw [hA, hΦ]; exact hem
  · refine hmsg.trans (congrArg Message.ptc ((congrArg₂ (fun a b => payloadBallot a (m + 1) b
      U.holds U.sampled id) hkey hhead).trans
      (payloadBallot_yes hm hready)))

end Consensus.EpbsGoldilocks

end
