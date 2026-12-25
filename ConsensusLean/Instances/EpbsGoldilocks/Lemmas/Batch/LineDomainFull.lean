module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.CastStepFull
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.NextComparable
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.LockRun
import ConsensusLean.ProtocolBlocks.Lemmas.FG.Store.Invariant

/-! # The voter's walk domain holds a ready, viable line

`AC.walkDomain_of_line` at the erased frame of a store, for a candidate `⟨b, i⟩` of any status. The
viability of `b`'s line and the checks of `CastReady` put the nodes up to `⟨b, PENDING⟩` in the
domain. A resolved `⟨b, i⟩` itself is in it when `b` is viable or has a viable child binding `i`. -/

public section

namespace Consensus.EpbsGoldilocks

open Goldilocks.AC (ACParams ETime)

variable {sp : ACParams} {A : State sp.n} {t : Time}

/-- The blocks a restricted walk at `t` reads: stamped before the freeze, or below a block of the
walk's slot. -/
abbrev AC.walkSet (sp : ACParams) (A : State sp.n) (Φ : Frame sp.n) (t : Time) :
    Set (Beacon sp.n) :=
  {B ∈ Φ.tree | A.targetStamp ⟨B.root, .pending⟩ <
    ETime.of (Goldilocks.AC.freeze sp (sp.slot t)) ∨ ∃ C ∈ Φ.tree, C.slot = sp.slot t ∧ Φ.Anc B C}

/-- **The walk domain holds the line of a ready, viable candidate.** -/
theorem CastReady.lineWalked {st : Goldilocks.Store sp.toParams (Header sp.n)}
    (hr : st.Reachable (epbsAC sp).genesisPayload) {b : Beacon sp.n} {i : Status} (hb : b ∈ st.tree)
    (h : CastReady sp st A t b i)
    (hbV : let Φ := eraseFrame st.toFrame; eraseBlock b ∈ Φ.viableTree (AC.walkSet sp A Φ t))
    (hTop : let Φ := eraseFrame st.toFrame
      i ≠ .pending → eraseBlock b ∈ Φ.viableHeads ∨
        ∃ C ∈ Φ.viableTree (AC.walkSet sp A Φ t), ChildBinds (eraseBlock b) C i) :
    AC.LineWalked sp A (eraseFrame st.toFrame) t ⟨b.root, i⟩ := by
  classical
  have hbΦ : eraseBlock b ∈ (eraseFrame st.toFrame).tree := hbV.1.1
  have hbi := split_extends hbΦ .pending i fun h => (h rfl).elim
  have hV : ∀ B ∈ (eraseFrame st.toFrame).tree,
      (eraseFrame st.toFrame).Anc (eraseFrame st.toFrame).F B →
      (eraseFrame st.toFrame).Anc B (eraseBlock b) →
      B ∈ (eraseFrame st.toFrame).viableTree (AC.walkSet sp A (eraseFrame st.toFrame) t) := by
    rintro _ ⟨B, hB, rfl⟩ hFB hBb
    have hinj := (Goldilocks.Store.accepted_tree _ _ _ st hr).2.1.1
    obtain ⟨b₁, hb₁, hb₁e, hBb₁⟩ :=
      anc_of_anc_erase (hinj.mono fun X (hX : X ∈ st.toFrame.tree) => hX.1) hB hBb
    obtain rfl := hinj hb₁.1 hb (root_of_erase hb₁e)
    obtain ⟨-, -, W, hWS, hWv, hbW⟩ := hbV
    exact ⟨⟨⟨B, hB, rfl⟩, Or.inl (h.line B hB.1 hB.2 (hBb₁.mono fun _ h => h.1))⟩, hFB, W, hWS, hWv,
      hBb.trans hbW⟩
  have hPend := AC.walkDomain_of_line (A := A) (t := t) (AC.erase_finite hr) (AC.erase_injOn hr)
    (AC.erase_F_mem hr) hbΦ hV fun B hB hp =>
      let ⟨h₁, h₂, h₃⟩ := h.full B hB (hp.trans hbi)
      ⟨h₁, Or.inl h₂, h₃⟩
  rw [AC.lineWalked_iff]
  intro a d hd x hFx hxb
  by_cases hx : Extends (eraseFrame st.toFrame) x ⟨b.root, .pending⟩
  · exact hPend a d hd x hFx hx
  obtain rfl := (AC.extends_status_cases (B := eraseBlock b) hxb).resolve_right hx
  have hi : i ≠ .pending := fun h => hx (by rw [h]; exact .refl)
  have hFull (hf : i = .full) := h.full (eraseBlock b) hbΦ (by rw [hf]; exact .refl)
  have hDom {S} (hS : (eraseFrame st.toFrame).viableTree
      (AC.walkSet sp A (eraseFrame st.toFrame) t) ⊆ (eraseFrame st.toFrame).viableTree S) :
      AC.domain sp A (eraseFrame st.toFrame) S ⟨b.root, i⟩ :=
    ⟨_, hS hbV, rfl, Or.inr ⟨fun hf => (hFull hf).1,
      (hTop hi).imp_right fun ⟨C, hC, hbC⟩ => ⟨C, hS hC, hbC⟩⟩⟩
  unfold AC.walk at hd
  simp only [List.head?_cons, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨-, rfl⟩ := hd
  refine ⟨Or.inl ⟨?_, ?_⟩, ?_⟩
  · split
    · exact hDom (viableTree_mono fun _ h => h.1)
    · exact hDom subset_rfl
  · by_cases hf : i = .full
    · exact Or.inr (Or.inr (Or.inl (hf ▸ (hFull hf).2.1)))
    · exact Or.inr (Or.inl hf)
  · by_cases hf : i = .full
    · exact Or.inr (Or.inr (Or.inl (hf ▸ (hFull hf).2.2)))
    · exact Or.inr (Or.inr (Or.inl fun B _ _ hB => (hf (congrArg Node.status hB)).elim))

end Consensus.EpbsGoldilocks

end
