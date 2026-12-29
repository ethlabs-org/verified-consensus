module
public import ConsensusLeanLayers.Slots.EpbsReads
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.PayloadInclusion.Calm
import ConsensusLeanLayers.Slots.EpbsBallots
import ConsensusLeanLayers.Slots.EpbsCatchUp
import ConsensusLeanLayers.Slots.EpbsClock
import ConsensusLeanLayers.Slots.EpbsGenuine
import ConsensusLeanLayers.Slots.EpbsLockChain
import ConsensusLeanLayers.Slots.EpbsProposals
import ConsensusLeanLayers.Slots.EpbsReady
import ConsensusLeanLayers.Slots.EpbsRelay
import ConsensusLeanLayers.Slots.EpbsSent
import ConsensusLeanLayers.Slots.EpbsSole
import ConsensusLeanLayers.Slots.EpbsVoting
import ConsensusLeanLayers.Slots.EpbsWrites
import ConsensusLeanLayers.Slots.MapProof
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.ProposerTally
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.ProposalHonest
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.HeadRelayRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Outcome.Ancestry
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.OwnHeld
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Service.RoleRun
import ConsensusLean.Lemmas.Model.Credentials
import ConsensusLean.Lemmas.Model.View
import ConsensusLean.Lemmas.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-! # The nodes follow the block of an honest proposer

`led_proposal`: an honest proposer that is ready is the sole leader of its slot. So all voters vote
for its block, and no root is against it (`TodayEpbsQuick.Taken.agreed`). `followed` says this in
the words of the library (`Followed`), whose example runs need it: there an outside builder waits
for the votes before it publishes its payload. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog Model Blocks Chain Epbs TodayEpbs

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {r : (epbsSystem ep V).Run}

/-- An honest node has the block that it proposes. -/
theorem proposed_held (hc : Faithful r) {i : Nat} {b : Beacon (Fintype.card V)} (hB : Proposed ep r i b) (h0 : 0 < b.slot) : b ∈ HonestBlocks r := by
  have hv := hc.exec
  have hil := (List.getElem?_eq_some_iff.1 hB.1).1
  have hh : r.2.point.HonestAt (r.2.key b.proposer) (evtTime r i) := by
    rw [evtTime_of_getElem hB.1]
    exact (show r.2.ExecutionValid from hv).honest_only _ (List.mem_of_getElem? hB.1)
  exact (good_atCut hv (i := i + 1) hil (Family.cutTime_succ_mem hv hil).1 (fun l hl => evtTime_mono hv (Nat.le_of_lt_succ hl) hil) hh).honest
    (Family.accept_tree hv (proposed_own_accept hv hc.digests hB h0).1)

/-- **An honest proposer that is ready is the sole leader of its slot**, with this block. -/
theorem led_proposal [Ordered r] (hc : Faithful r) {i n : Nat} {b : Beacon (Fintype.card V)} {W η : Time} (hB : Proposed ep r i b) (hn : b.slot = n + 1) (hr : r.2.point.Ready (catchUp r) (r.2.key b.proposer) (time r (4 * (n + 1))))
    (hz : time r (4 * (n + 1) + 1) ≤ r.2.horizon) (hh : r.2.point.HonestAt (r.2.key b.proposer) (time r (4 * (n + 1) + 1))) (passed : Passed (heardRun r (catchUp r) W η) (mail r) n) :
    ∃ p Q, (outcome r (catchUp r) W η).onlyLeader n p Q ∧ Q.block = spot r ⟨b.root, .pending⟩ := by
  have hv := hc.exec
  have hx : r.2.ExecutionValid := hv
  have hkk : r.2.ownKey (r.2.key b.proposer) = b.proposer := r.2.key.symm_apply_apply _
  obtain ⟨hev, o, ho, it, hm, ha, hb⟩ := id hB
  have hil := (List.getElem?_eq_some_iff.1 hev).1
  have hhi : r.2.point.HonestAt (r.2.key b.proposer) (r.2.cutTime (i + 1)) := by
    change r.2.point.HonestAt _ (evtTime r i)
    rw [evtTime_of_getElem hev]
    exact hx.honest_only _ (List.mem_of_getElem? hev)
  have hsel : b.proposer ∈ r.2.sel (.proposer (n + 1)) := by
    have := r.2.selected_of_observed ⟨r.2.key b.proposer, i + 1, hil, hhi, (Model.mem_closure_iff _ _).2 ⟨_, r.2.releasesAt_seen (.inl hev) ho, .refl _⟩⟩ (Model.Obj.Contains.refl o) ha
    rwa [hn] at this
  obtain ⟨Q, hQ⟩ := leader_read (catchUp r) W η hc (show catchUp r ≤ catchUp r from le_rfl) n (r.2.key b.proposer) (show r.2.ownKey (r.2.key b.proposer) ∈ r.2.sel (.proposer (n + 1)) by rw [hkk]; exact hsel) hr hz hh passed
  have hl : (r.2.key b.proposer, Q) ∈ (run r (catchUp r) W η).leaders (n + 1) := (show (run r (catchUp r) W η).leaders (n + 1) = {(r.2.key b.proposer, Q)} from hQ.1.1) ▸ rfl
  obtain ⟨j, o', it', -, -, -, hB', hsl, -, hP, hQe⟩ := leader_block hc _ _ _ hl
  refine ⟨_, Q, hQ, ?_⟩
  -- it signs one block only
  obtain ⟨hev', o', ho', it', hm', ha', hb'⟩ := id hP
  rw [hsl, hkk] at ha'
  rw [hn] at ha
  have hs' : r.2.releases (r.2.key b.proposer) o' (4 * r.1.ΔAC * ((n + 1 : Nat) : Time)) := by
    refine ⟨j, .inl ?_, ho'⟩
    rw [hsl] at hev'
    exact hev'.trans (congrArg (fun k => some (Event.tick (r.2.key k) _)) hkk)
  obtain rfl := released_proposer_item_unique hc.valid.nodup ⟨i, .inl hev, ho⟩ hs' hm hm' ha ha'
  obtain rfl : it = it' := by injection hm.symm.trans hm'
  rw [hQe, proposal_eq hc hB', hb', hb]
  rfl

/-- **What a voter votes for** is what it signed. -/
theorem vote_is (hc : Faithful r) {c W η : Time} [Ordered r] (hW : 4 * r.1.ΔAC ≤ W) {s : Nat} {v : V} (hv : v ∈ (heardRun r c W η).voters s) :
    ∃ k y, CastIn (sp := paramsOf r v) (eventLog r v k) (.head y) ∧ y.slot = s ∧ (heardRun r c W η).vote s v = spot r y.target ∧ Fitting r s y.target := by
  obtain ⟨k, y, hcast, hs⟩ := voter_cast hc c W η hW hv
  have hf := cast_fits hc hcast
  rw [hs] at hf
  refine ⟨k, y, hcast, hs, ?_, hf⟩
  have h := released_head hc.exec hcast
  rw [hs] at h
  exact (congrArg (target r s) h).trans (target_fits hf)

omit [Nonempty V] in
private theorem cutTime_cut (hv : (epbsSystem ep V).Valid r) (T : Nat) : r.2.cutTime (cut r T) ≤ time r T := by
  rcases e : cut r T with _ | k
  · exact time_nonneg T
  have hk : k < cut r T := by omega
  have he := List.getElem?_eq_getElem (hk.trans_le List.countP_le_length)
  exact (evtTime_of_getElem he).trans_le (((lt_cut hv he).1 hk).elim le_of_lt fun h => h.1.le)

/-- **The nodes follow the block of an honest proposer** that is always awake, from a settled slot on. `T` is so late that who is honest then counts as honest for the vote. -/
theorem followed [Ordered r] (hc : Faithful r) {W g T : Time} {life a n : Nat} (hW : 4 * r.1.ΔAC ≤ W) (hW' : W ≤ 5 * r.1.ΔAC) (H : Takes r (catchUp r) W 0 life a)
    (settled : ∀ s ≥ a, time r (4 * s + 2) ≤ r.2.horizon → (outcome r (catchUp r) W 0).Settled life a s) (han : a ≤ n) (P : Prompt r g r.2.horizon) (hg : g ≤ time r (4 * (n + 1)))
    (passed : Passed (heardRun r (catchUp r) W 0) (mail r) n) {i : Nat} {B : Beacon (Fintype.card V)} (hB : HonestProposal r i B) (hBs : B.slot = n + 1) (haw : ∀ t, r.1.awake (r.2.key B.proposer) t = true)
    (hz : time r (4 * (n + 1) + 5) ≤ r.2.horizon) (hT : time r (4 * (n + 1) + 7) ≤ T ∨ T = r.2.horizon) : Followed r T B := by
  have hv := hc.exec
  have hx : r.2.ExecutionValid := hv
  have hΔ := r.1.ΔAC_pos
  have h0 : 0 < B.slot := by omega
  have e0 : 4 * r.1.ΔAC * (B.slot : Time) = time r (4 * (n + 1)) := by rw [hBs]; unfold time; push_cast; ring
  have e1 : 4 * r.1.ΔAC * (B.slot : Time) + r.1.ΔAC = time r (4 * (n + 1) + 1) := by rw [e0, time_add, Nat.cast_one, one_mul]
  have hh : r.2.point.HonestAt (r.2.key B.proposer) (time r (4 * (n + 1) + 1)) := e1 ▸ hB.2
  have hz1 := (time_mono (r := r) (show 4 * (n + 1) + 1 ≤ 4 * (n + 1) + 5 by omega)).trans hz
  have hBH := honestProposal_mem_honestBlocks hv hc.digests hB h0
  obtain ⟨p, Q, hQ, eQ⟩ := led_proposal hc (W := W) (η := 0) hB.1 hBs ⟨fun hf => hh (r.2.point.faultyAt_mono (time_mono (by omega)) hf), fun _ _ _ => haw _⟩ hz1 hh passed
  obtain ⟨votes, roots⟩ := H.agreed n p Q ⟨B.root⟩ (settled n han ((time_mono (by omega)).trans hz)) (settled _ (by omega) ((time_mono (by omega)).trans hz)) hQ eQ
  -- the roots of all nodes until a delay into the slot
  have low : ∀ {y m}, m ≤ r.2.events.length → r.2.cutTime m ≤ time r (4 * (n + 1) + 1) → (cutAt r y m).root ≤ (⟨⟨B.root⟩, .open⟩ : Spot r) := fun {y m} hm hle => by
    have h1 := (cut_later hc y (before_cut hv hm (hle.trans_lt (time_lt (T' := 4 * (n + 1) + 2) (by omega))))).2
    have h2 := roots y (4 * (n + 1) + 2) (by omega)
    change (EpbsRun.at r y (4 * (n + 1) + 2)).root ≤ _ at h2
    rw [at_eq (by omega)] at h2
    exact h1.trans h2
  have hil := (List.getElem?_eq_some_iff.1 hB.1.1).1
  have hacc := (proposed_own_accept hv hc.digests hB.1 h0).1
  have htick : evtTime r i = time r (4 * (n + 1)) := (evtTime_of_getElem hB.1.1).trans e0
  have hcut : EpbsGoldilocks.HonestCut r (r.2.key B.proposer) (i + 1) := ⟨hil, fun hf => hh (r.2.point.faultyAt_mono (le_trans (le_of_eq htick) (time_mono (by omega))) hf)⟩
  refine ⟨fun b j hs hE hbs => ?_, fun y m hy hle => ?_, fun y l hy hl m hlm hm hle => ?_⟩
  · -- who is there is a voter
    set x := r.2.key b.signer
    obtain ⟨q, hq, hqa, -⟩ := emittedAt_iff.1 hE
    have hcast : CastIn (sp := paramsOf r x) (eventLog r x j) (.head b) := (Family.mem_talliesAt hv hq hqa).1
    have hseat : r.2.ownKey x ∈ r.2.sel (.c1 (n + 1)) := by
      obtain ⟨-, -, m3, -⟩ := (event_casts hv x j).own _ hcast
      have h4 : decide (r.2.ownKey x ∈ r.2.sel (.c1 b.slot)) = true := (congrFun (roles_atCut r x j).1 _).symm.trans m3
      rw [hbs, hBs] at h4
      exact of_decide_eq_true h4
    let w := epbsToday r (catchUp r) W 0
    have hK : w.committee (n + 1) = (r.2.sel (.c1 (n + 1))).map r.2.key.toEmbedding := watched_eq (catchUp r) W 0 (time_mono (by omega)) (time_lt (T := 4 * (n + 1) + 2) (by omega))
    have hlate : r.2.point.lookAhead W (time r (4 * (n + 1) + 2)) ≤ T := by
      rcases hT with hT | rfl
      · refine (min_le_left _ _).trans (le_trans ?_ hT)
        have := time_add (r := r) (4 * (n + 1) + 2) 5
        push_cast at this
        rw [show 4 * (n + 1) + 7 = 4 * (n + 1) + 2 + 5 by ring, this]
        linarith
      · exact min_le_right _ _
    have hvoter : x ∈ w.voters (n + 1) := ready_voter hc 0 (by linarith [catchUp_ge (r := r)]) (by linarith) ((time_mono (by omega)).trans hz) (Finset.mem_inter.2 ⟨by
      have hr : (w.view (n + 1)).Ready w.catchUp x (w.time (n + 1) 2) := ⟨fun hf => hs.1 (r.2.point.faultyAt_mono hlate hf), fun _ _ _ => hs.2 _⟩
      simpa [EnvPoint.readyAt] using hr, hK ▸ Finset.mem_map.2 ⟨_, hseat, r.2.key.apply_symm_apply x⟩⟩)
    obtain ⟨k, y, h1, h2, h3, -⟩ := vote_is hc hW (c := catchUp r) (η := 0) hvoter
    obtain rfl := (one_head hv hcast h1 (hbs.trans (hBs.trans h2.symm))).2
    have h4 := h3.symm.trans (votes x hvoter)
    have h5 : b.target.root = B.root := congrArg (fun X : Spot r => X.block.root) h4
    have h8 : payload b.target.status = .open := congrArg (fun X : Spot r => X.payload) h4
    have h9 : b.target.status = .pending := by
      revert h8
      cases b.target.status <;> simp [payload]
    exact (EpbsGoldilocks.Node.mk.injEq ..).mpr ⟨h5, h9⟩
  · rw [e1] at hle
    exact ancestry (x := ⟨(Reads.atCut r y m).node.fg.F.root, .pending⟩) (y := ⟨B.root, .pending⟩) hc hcut ⟨B, Family.accept_tree hv hacc, rfl⟩ (low hy.1 hle)
  · rw [e1] at hle hl hy
    have hll := (List.getElem?_eq_some_iff.1 hl).1
    have hcl : cut r (4 * (n + 1) + 1) ≤ l := by
      by_contra hn
      have := (lt_cut hv hl).1 (not_le.1 hn)
      rcases this with h | ⟨-, h⟩
      · exact absurd h (lt_irrefl _)
      · exact absurd h (by simp [Model.Event.phase])
    have hin := block_arrives (T := 4 * (n + 1)) (w := y) hc P hacc htick.le hg (sub_le_self _ (by norm_num) |>.trans hz1) hz1 hy.1 (fun _ _ _ => hy.2 _)
      (TodayEpbs.block_le (low (y := y) (hcl.trans hll.le) (cutTime_cut hv _)))
    exact (cut_later hc y (hcl.trans hlm.le)).1 hin

end Consensus.Layers.Slots.EpbsRun
end
