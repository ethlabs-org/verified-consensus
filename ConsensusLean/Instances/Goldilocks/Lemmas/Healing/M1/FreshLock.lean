module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.ResultAnc
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.PreAdvance
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Geo
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AgreeSetting
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.H2Carry
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.AC.Trivial
public import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Steps.Writer
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.SupplierFrames
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.FloorUpdate
public import ConsensusLean.Instances.Goldilocks.Lemmas.Healing.Outcome.Supplier
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ConfirmationScore
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.ConfirmationResult

public section

/-! # Early pools and older-lock compatibility

* `confirmation_of_unanimous_early_pool`: the unique early honest batch of the slot-`u` committee
  forces the raw result and fast selection.
* `older_locks_compatible_after_unlock_branch`: a half-committee supporting a block at an actual
  next-slot unlock makes all older lock labels compatible at every later cut.
-/

namespace Consensus.Goldilocks.AC

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (Blk sp.n FGP)} {tr : GTrace sp FGP}

/-- The unique early honest batch of the slot-`u` committee forces the raw result and fast
selection, when every pool vote is a committee member's and fewer than half of the committee
is faulty. This is a pool calculation, independent of any lock-veto premise. -/
theorem confirmation_of_unanimous_early_pool
    {A : ACState sp.n} {Phi : Frm sp.n FGP} {u : Nat} {P : Blk sp.n FGP}
    (hPhi : FrameOK Phi) (hPt : P ∈ Phi.tree) (hPg : P.root ≠ sp.genesisRoot)
    (K : CommitteeDict sp.n) (hsize : (K.committee u).ncard = sp.committeeSize)
    (hP : ∀ v ∈ A.pool u, v.val ∈ K.committee u)
    (hf : 2 * (K.committee u ∩ Hᶜ).ncard < sp.committeeSize)
    (hslots : ∀ v ∈ A.pool u, v.slot = u)
    (hpool : ∀ x ∈ H, x ∈ K.committee u → ∃ v ∈ A.pool u, v.val = x ∧ v.head = P.root ∧
      resolutionTime A Phi v < ETime.of (sp.ts u + 2 * sp.Δ) ∧
      ∀ v' ∈ A.pool u, v'.val = x → v' = v) :
    getConfirmation sp A Phi u = some P ∧ fastSelect sp A Phi u P = some P := by
  have hHvot : K.committee u ∩ H ⊆ voters {v | v ∈ A.pool u} := fun x hx => by
    obtain ⟨v, hv, hvx, -⟩ := hpool x hx.2 hx.1
    exact ⟨v, hv, hvx⟩
  have hvle : (voters {v | v ∈ A.pool u}).ncard ≤ sp.committeeSize := by
    rw [← hsize]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro x ⟨v, hv, rfl⟩
    exact hP v hv
  have hsplit : (K.committee u ∩ H).ncard + (K.committee u ∩ Hᶜ).ncard =
      (K.committee u).ncard :=
    Set.ncard_inter_add_ncard_sdiff_eq_ncard _ H (Set.toFinite _)
  have hHle := Set.ncard_le_ncard hHvot
  have hscore : (K.committee u ∩ H).ncard ≤ confirmationScore sp A Phi u P := by
    apply le_confirmationScore
    intro x hx
    obtain ⟨v, hv, hvx, hvh, hres, huniq⟩ := hpool x hx.2 hx.1
    refine ⟨?_, v, hv, hvx, hslots v hv, hres, P, hPt, hvh.symm, .refl⟩
    · rintro ⟨v', hv', w, hw, hne, hv'x, hwx⟩
      exact hne ((huniq v' hv' hv'x).trans (huniq w hw hwx).symm)
  have hconf : getConfirmation sp A Phi u = some P := by
    apply getConfirmation_eq_of_upper hPhi hPt (hPhi.rooted.2 P hPt) (by omega)
    intro B _ _ hmaj
    by_contra hBP
    set SB := {w | ∃ v ∈ fastCounted sp A Phi u B, v.val = w}
    have hcount : confirmationScore sp A Phi u B ≤ SB.ncard := confirmationScore_le_fastCounted
    -- the supporters of `B` are faulty voters, disjoint from the honest ones
    have hdisj : Disjoint (K.committee u ∩ H) SB := by
      refine Set.disjoint_left.2 ?_
      rintro _ hx ⟨v, ⟨hv, -, -, R, hR, hRr, hBR⟩, rfl⟩
      obtain ⟨w, -, -, hwh, -, huniq⟩ := hpool _ hx.2 hx.1
      obtain rfl := huniq v hv rfl
      obtain rfl : R = P := hPhi.coherent.1 hR hPt (hRr.trans hwh)
      exact hBP hBR
    have hSBv : SB ⊆ voters {v | v ∈ A.pool u} := fun x ⟨v, hv, hvx⟩ => ⟨v, hv.1, hvx⟩
    have hunion := Set.ncard_le_ncard (Set.union_subset hHvot hSBv) (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)] at hunion
    omega
  exact ⟨hconf, fastSelect_eq_result hPhi hPt hPg (by unfold FastTest; omega)⟩

/-- **A half-committee supporting a block at an actual next-slot unlock makes all older lock
labels compatible at every later cut**, the unlock being the vote branch of slot `u + 1` of the
node, whether or not it may vote in that slot (the read point's locks are the unlock's, and the
branch leaves the read point or the receipt of the node's own vote). Provenance excludes
intervening writes of those old labels; equal-time calls are ordered by their actual cuts. -/
theorem older_locks_compatible_after_unlock_branch {ini : Fin sp.n → ACState sp.n}
    (hr : ACLocalRun (goldilocksAC sp FGP) H U tr ini)
    {y : Fin sp.n} (hy : y ∈ H) {j k u : Nat}
    {ell : ACLabel (goldilocksAC sp FGP)} {R : ACState sp.n}
    (hb : VoteBranchAt tr y j ell R) (hs : sp.slot (tr.time j) = u + 1) (hjk : j < k)
    {P : Blk sp.n FGP} (hPt : P ∈ ell.frame.tree) {S : Set (Fin sp.n)}
    (hS : ∀ x ∈ S, x ∈ equivocators (mergedVoteView sp R ell.frame (u + 1)).votes ∨
      ∃ v ∈ (mergedVoteView sp R ell.frame (u + 1)).support,
        v.val = x ∧ (v.slot : Int) = u ∧ AncR ell.frame P v.head)
    (hhalf : sp.committeeSize ≤ 2 * S.ncard) :
    ∀ l ∈ (tr.state y k).locks, l.slot < u →
      ∀ L ∈ U, L.root = l.block → Compatible U L P := by
  obtain ⟨hPhi, hPhiU⟩ := frameIn_of_callAt hr hy hb.callAt
  have hU := hr.coherent
  have down {X Y : Blk sp.n FGP} (hXY : Anc U X Y) (h : Compatible U Y P) : Compatible U X P :=
    h.elim (fun h => Or.inl (hXY.trans h)) (anc_total hU hXY)
  -- a lock sitting below a compatible one is compatible
  have below {l' l : Lock} (h : SitsBelow U l' l)
      (hl : ∀ L ∈ U, L.root = l.block → Compatible U L P) :
      ∀ L ∈ U, L.root = l'.block → Compatible U L P := by
    rcases sitsBelow_iff.1 h with rfl | ⟨L₁, hL₁, h₁, L₂, hL₂, h₂, hA⟩
    · exact hl
    intro L hL hLr
    obtain rfl : L = L₁ := hU.1 hL hL₁ (hLr.trans h₁.symm)
    exact down hA (hl L₂ hL₂ h₂)
  obtain ⟨L₀, hL₀⟩ := readPoint_locks_branch hr hy hb (by omega)
  rw [hs, show ((u + 1 : Nat) : Int) - 1 = u by omega] at hL₀
  have hR : ∀ l ∈ R.locks, l.slot < u → ∀ L ∈ U, L.root = l.block → Compatible U L P := by
    intro l hl hls L hL hLr
    rw [hL₀] at hl
    obtain ⟨_, _, _, _, _, _, _, _, Y, hY, hYr, _⟩ :=
      ((locks_move_back sp) FGP ell.frame L₀ (tr.time j) hPhi).2.2 _ _ l hl
    obtain rfl : L = Y := hU.1 hL (hPhiU hY) (hLr.trans hYr.symm)
    exact (unlock_compatible hPhi hPt hS hhalf L₀ (tr.time j) l hl
      (by exact_mod_cast hls) L hY hYr).imp (Anc.mono hPhiU) (Anc.mono hPhiU)
  have hpost : ∀ l ∈ (tr.post j).locks, l.slot < u →
      ∀ L ∈ U, L.root = l.block → Compatible U L P := by
    rcases post_of_voteBranchAt hr hy hb with ⟨-, -, hp⟩ | ⟨-, e, -, -, -, -, hp⟩ <;> rw [hp]
    · exact hR
    intro l hl hls
    rcases fromP_iff.1 (FromP.of_optimistic_admit hU hPhi hPhiU R rfl _ _) l hl with
      ⟨l₀, hl₀, -, hsl, h⟩ | ⟨_, ⟨_, -, -, -, hsl, -⟩, -⟩
    · exact below h (hR l₀ hl₀ (hsl ▸ hls))
    · omega
  intro l hl hls
  rcases lock_provenance_from hr hy (Nat.succ_le_of_lt hjk) l hl with
    ⟨l', hl', hsl, h⟩ | ⟨j', hj', _, B, horig, _⟩
  · rw [Nat.succ_eq_add_one, state_succ_of_call hb.callAt] at hl'
    exact below (sitsBelow_iff.2 (h.imp_left Eq.symm)) (hpost l' hl' (hsl ▸ hls))
  · have hmono := hr.time_mono (show j ≤ j' by omega)
    rcases horig with ⟨CV, ell', A', _, hsl', _⟩ | ⟨ell', _, _, ht', _⟩
    · have := slot_mono sp (hr.time_nonneg j) hmono
      omega
    · have htj := (ts_le_iff_le_slot sp (hr.time_nonneg j) (l.slot + 1 + 1 : Nat)).2 (by omega)
      rw [ts_succ, ts_succ] at htj
      linarith only [htj, hmono, ht', sp.toParams.hΔ]

end Consensus.Goldilocks.AC

end
