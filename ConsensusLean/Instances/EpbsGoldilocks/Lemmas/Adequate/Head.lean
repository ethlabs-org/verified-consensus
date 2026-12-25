module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FullParentSample
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Schedule
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.ProposalReady
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.MergedSplit
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Envelopes
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Retained
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Service
import ConsensusLean.Lemmas.Model.Candidates
import ConsensusLean.Lemmas.Model.Canonical.Events
import ConsensusLean.Lemmas.Model.Laws

public section

namespace Consensus.EpbsGoldilocks

variable {n : Nat}

/-- A FULL endpoint of a walk has a block in its frame, even when the initial
anchor's beacon lookup fell back to the finalized block. -/
private theorem headWalk_full_block {n : Nat} (Φ : Frame n) (a : Node) (s : Nat)
    (heads votes : Declaration n Node) (ptc : Beacon n → PtcCount n) (dom : Node → Prop)
    (signed : Envelope n → Prop) (hdom : ∀ x, dom x → ∃ B ∈ Φ.tree, B.root = x.root)
    (fuel : Nat) (B : Beacon n) (initial : Status)
    (hstart : initial = .full → B ∈ Φ.tree) :
    let x := headWalk Φ a s heads ptc votes dom signed id fuel B initial
    x.status = .full → ∃ C ∈ Φ.tree, C.root = x.root := by
  classical
  have localTip (D : Beacon n) (i : Status) (hD : i = .full → D ∈ Φ.tree) :
      let u := if i = .pending then chooseStatus Φ a s D heads (ptc D) dom signed id votes else i
      u = .full → ∃ C ∈ Φ.tree, C.root = D.root := by
    dsimp only
    split
    · intro he
      exact hdom _ (chooseStatus_full_mem_domain he)
    · exact fun he => ⟨D, hD he, rfl⟩
  induction fuel generalizing B initial with
  | zero => exact localTip B initial hstart
  | succ k ih =>
    rw [headWalk]
    dsimp only
    generalize hu : (if initial = .pending then
      chooseStatus Φ a s B heads (ptc B) dom signed id votes else initial) = u
    split
    · exact ih _ .pending Status.noConfusion
    · exact hu ▸ localTip B initial hstart

private theorem walk_full_block (sp : Goldilocks.AC.ACParams) (A : State sp.n)
    (Φ : Frame sp.n) (t : Time) (h : (AC.walk sp A Φ t false).2.1.status = .full) :
    ∃ B ∈ Φ.tree, B.root = (AC.walk sp A Φ t false).2.1.root := by
  classical
  unfold AC.walk at h ⊢
  dsimp only at h ⊢
  apply headWalk_full_block _ _ _ _ _ _ _ _ ?_ _ _ _ ?_ h
  · intro x hx
    rcases hx.1 with ⟨⟨B, hB, hr, _⟩, -⟩ | ⟨-, -, -, -, hno⟩
    · refine ⟨B, ?_, hr⟩
      have hb := hB.1
      split at hb
      · exact hb
      · exact hb.1
    · exact hno.elim
  · intro hs
    simp only [Bool.false_eq_true, ite_false] at hs ⊢
    generalize AC.unlock sp A Φ t (AC.views sp A Φ t false) = U at hs ⊢
    unfold AC.anchor at hs ⊢
    cases hd : Confirmation.deepest Φ (fun x => ∃ l ∈ AC.live sp U Φ t, l.target = x) with
    | none => rw [hd] at hs; cases hs
    | some x =>
      unfold Confirmation.deepest at hd
      split at hd
      · rename_i hchoice
        obtain ⟨l,hl,hx⟩ := hchoice.choose_spec.1
        have he : x = l.target := (Option.some.inj hd).symm.trans hx.symm
        unfold AC.live at hl
        obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp hl
        split at hk
        · cases hh : Confirmation.deepest Φ
            (fun y => AC.domain sp U Φ Φ.tree y ∧ Extends Φ y k.target) with
          | none => rw [hh] at hk; cases hk
          | some y =>
            rw [hh] at hk
            have hy : y = x := congrArg Lock.target (Option.some.inj hk) |>.trans he.symm
            unfold Confirmation.deepest at hh
            split at hh
            · rename_i hdom
              obtain ⟨B,hB,hbr,_⟩ := hdom.choose_spec.1.1
              have hroot := hbr.trans (congrArg Node.root ((Option.some.inj hh).trans hy))
              unfold AC.beacon
              split
              · rename_i hp; exact hp.choose_spec.1
              · rename_i hn; exact (hn ⟨B,hB.1,hroot⟩).elim
            · cases hh
        · cases hk
      · cases hd

/-- A FULL HEAD names a frame block whose payload is ready. -/
theorem tryHead_full_ready (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (e : AC.Em sp) (he : e ∈ (AC.tryHead sp A Φ t k).2)
    {a : HeadVote sp.n} (ha : e.msg = .head a) (hf : a.target.status = .full) :
    ∃ B ∈ Φ.tree, a.target = ⟨B.root, .full⟩ ∧ ReadyPayload B A.holds A.sampled id := by
  classical
  unfold AC.tryHead at he
  dsimp only at he
  split at he
  · cases he
  split at he
  · cases he
  split at he
  · cases he
  have hm := congrArg (fun z : AC.Em sp => z.msg) (List.mem_singleton.mp he)
  have hx := congrArg Ballot.target (Message.head.inj (hm.symm.trans ha))
  dsimp only at hx
  rw [ite_eq_left (Or.inr trivial)] at hx
  obtain ⟨C, hC, hr, h⟩ := AC.walk_full sp A Φ t false false (hx ▸ hf)
  refine ⟨C, hC, ?_, h⟩
  rw [← hx] at hf ⊢
  rw [hr, ← hf]

/-- A locally emitted FULL vote identifies a header in its sender's frame and a
binding envelope the sender has already received. -/
theorem tryHead_full_source (sp : Goldilocks.AC.ACParams) (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) (k : Fin sp.n) (e : AC.Em sp) (he : e ∈ (AC.tryHead sp A Φ t k).2)
    {a : HeadVote sp.n} (ha : e.msg = .head a) (hf : a.target.status = .full) :
    ∃ B ∈ Φ.tree, a.target = ⟨B.root,.full⟩ ∧ ∃ P, A.holds P ∧ P.Binds B id := by
  classical
  obtain ⟨B, hB, ht, P, h1, h2, -⟩ := tryHead_full_ready sp A Φ t k e he ha hf
  exact ⟨B, hB, ht, P, h1, h2⟩

end Consensus.EpbsGoldilocks

end
