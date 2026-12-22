module
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.StatusParts
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CarryRun
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.CastStore
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.SameSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.LineDomain
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Batch.Refined
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.RunInvariants
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Adequate.Ptc
import ConsensusLean.Lemmas.Model.Laws
import ConsensusLean.ProtocolBlocks.Lemmas.AC.Schedule
import ConsensusLean.ProtocolBlocks.Lemmas.Common.Tree
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.TargetSlot
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.Healing.Compat.Joint
import ConsensusLean.Lemmas.Tactic.Linarith
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CastInput

/-! # The cover of a carried status (`StatusCoverInput`, after the first successor)

A later honest cast `c` of slot at least two after a FULL or EMPTY source `L` reads the slot
`c.slot − 1` ballots. After the GST the honest seats with one resolved, emitted ballot there are a
strict majority of the read's participants (`HonestViewMajority`, CarryRun.lean). Each such ballot
is of a slot after `L`'s, above `L`'s beacon (the beacon carry) and emitted before `c`, so it
extends `L.target` (the prior carry); in the cast frame it does too, since the frame is an erased
store frame holding `L`'s beacon and the ballot's target. These seats are a cover with no
equivocator (`chooseStatus_of_carried_cover`). The first successor, `c.slot = L.slot + 1`, reads
`L`'s own slot, where not every honest ballot extends `L.target`; it is the named input
`StatusFirstCover`. Stock has no statuses and no analogue of the cover. -/

public section

namespace Consensus.EpbsGoldilocks

variable {V : Type} [Fintype V] [DecidableEq V] {ep : EpbsParams} {r : (epbsSystem ep V).Run}

/-- **Honest refined ancestry moves into an erased store frame of honest blocks** holding both
ends: every block on the honest path lies between them, hence in the store above its root. -/
theorem frame_extends_of_runExtends
    (hinj : Set.InjOn (fun B : Beacon (Fintype.card V) => B.root) (HonestBlocks r)) {v : V}
    {j : Nat}
    {st : Goldilocks.Store (Family.params (Reads.atCut r v j)).toParams (Header (Fintype.card V))}
    (hr : st.Reachable (epbsAC (Family.params (Reads.atCut r v j))).genesisPayload)
    (hsub : st.tree ⊆ HonestBlocks r) {x y : Node}
    (hx : ∃ X ∈ (eraseFrame st.toFrame).tree, X.root = x.root)
    (hy : ∃ Y ∈ (eraseFrame st.toFrame).tree, Y.root = y.root) (h : RunExtends r x y) :
    Extends (eraseFrame st.toFrame) x y := by
  obtain ⟨F0, -, h⟩ := runExtends_iff.mp h
  obtain ⟨_, ⟨X₀, ⟨hX₀, hFX₀⟩, rfl⟩, hX₀r⟩ := hx
  obtain ⟨_, ⟨Y₀, ⟨hY₀, -⟩, rfl⟩, hY₀r⟩ := hy
  let Φ : Frame (Fintype.card V) := ⟨HonestBlocks r, F0, ∅⟩
  -- a block between the ends is in the frame
  have between : ∀ Z ∈ HonestBlocks r, ∀ i k, Extends Φ x ⟨Z.root, i⟩ →
      Extends Φ ⟨Z.root, k⟩ y → eraseBlock Z ∈ (eraseFrame st.toFrame).tree := by
    intro Z hZ i k hxZ hZy
    obtain ⟨Y', hY', hY'r, hZY'⟩ := anc_of_extends (Φ := Φ) hinj hZ hZy
    obtain rfl : Y' = Y₀ := hinj hY' (hsub hY₀) (hY'r.trans hY₀r.symm)
    have hZst := reachable_anc_of_honest_anc hinj hr hsub hZY' hY₀
    have hZin : Z ∈ st.tree := by
      rcases hZst.cases_head with he | ⟨W, hW, -⟩
      · exact he ▸ hY₀
      · exact hW.1
    have hxZ' : Extends Φ ⟨X₀.root, x.status⟩ ⟨Z.root, i⟩ := by
      have hxe : x = ⟨X₀.root, x.status⟩ := by
        cases x; simp only [Node.mk.injEq, and_true]; exact hX₀r.symm
      rw [← hxe]; exact hxZ
    obtain ⟨Z', hZ', hZ'r, hXZ'⟩ := anc_of_extends (Φ := Φ) hinj (hsub hX₀) hxZ'
    obtain rfl : Z = Z' := (hinj hZ' hZ hZ'r).symm
    exact ⟨Z, ⟨hZin, hFX₀.trans (reachable_anc_of_honest_anc hinj hr hsub hXZ' hZin)⟩, rfl⟩
  suffices ∀ w, Extends Φ x w → Extends Φ w y → Extends (eraseFrame st.toFrame) x w from
    this y h .refl
  intro w hxw hwy
  induction hxw with
  | refl => exact .refl
  | @tail w₁ w₂ hxw₁ he ih =>
    have hw₁y : Extends Φ w₁ y := Relation.ReflTransGen.head he hwy
    refine (ih hw₁y).tail ?_
    obtain ⟨A, hA, hAr, he'⟩ := he
    have hAe : eraseBlock A ∈ (eraseFrame st.toFrame).tree :=
      between A hA w₁.status w₁.status (by rw [hAr]; exact hxw₁) (by rw [hAr]; exact hw₁y)
    rcases he' with he' | ⟨hp, C, hC, hCr, hbind⟩
    · exact ⟨eraseBlock A, hAe, hAr, Or.inl he'⟩
    · have hCe : eraseBlock C ∈ (eraseFrame st.toFrame).tree :=
        between C hC w₂.status w₂.status
          (by rw [hCr]; exact hxw₁.tail ⟨A, hA, hAr, Or.inr ⟨hp, C, hC, hCr, hbind⟩⟩)
          (by rw [hCr]; exact hwy)
      exact ⟨eraseBlock A, hAe, hAr, Or.inr ⟨hp, eraseBlock C, hCe, hCr, hbind⟩⟩

/-- The walk records a voter tally of the previous slot with its beacon votes. -/
theorem walk_head_fields {sp : Goldilocks.AC.ACParams} (A : State sp.n) (Φ : Frame sp.n)
    (t : Time) :
    ∃ q', (AC.walk sp A Φ t false).1.tallies.head? = some q' ∧
      q'.heads = AC.views sp A Φ t false ∧ q'.slot = sp.slot t - 1 ∧ q'.kind = .voter := by
  unfold AC.walk
  exact ⟨_, rfl, rfl, rfl, by simp⟩

/-- **Named input: the cover at the first successor.** As `StatusCoverInput`, for the casts of
the slot right after the source's: they read the source's own slot. -/
def StatusFirstCover (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → c.slot = L.slot + 1 → BallotAbove r L.target.root c →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
        (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
          Extends q.frame L.target v.target) ∧
        K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
          2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩

theorem statusFirstCover_iff {Q : Lock → Nat → Prop} {z : Time} : StatusFirstCover r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → c.slot = L.slot + 1 → BallotAbove r L.target.root c →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        (∃ S K : Finset (Fin (Fintype.card V)), S ⊆ K ∧ q.heads.participants ⊆ K ∧
          (∀ i ∈ S, 1 < (q.heads.held.filter fun v => v.signer = i).card ∨
          ∃ v ∈ q.heads.held, v.signer = i ∧ v ∈ q.heads.support ∧
            Extends q.frame L.target v.target) ∧
          K.card + (S.filter fun i => 1 < (q.heads.held.filter fun v => v.signer = i).card).card <
            2 * S.card) ∨ RunExtends r L.target ⟨q.frame.F.root, .pending⟩ := Iff.rfl

/-- **Named input: the first-successor cover in count form**, the form of Joint's
`CastVoterCover` at the status target: a set of participants of the cast's view, each
equivocating or holding a supporting ballot above `L.target` in the cast frame, outnumbering the
participants outside it or equivocating. It allows equivocators in the cover (an optimistic
quorum's faulty members), which `StatusFirstMajority` does not. -/
def StatusFirstCount (r : (epbsSystem ep V).Run) (Q : Lock → Nat → Prop) (z : Time) : Prop :=
  ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
    r.2.cutTime (j + 1) ≤ z → c.slot = L.slot + 1 → BallotAbove r L.target.root c →
    ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
      (∃ B ∈ q.frame.tree, B.root = L.target.root) →
      (∃ S : Finset (Fin (Fintype.card V)),
        (∀ k ∈ S, k ∈ q.heads.participants ∧
          (1 < (q.heads.held.filter fun v => v.signer = k).card ∨
            ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
              Extends q.frame L.target a.target)) ∧
        (q.heads.participants.filter fun k =>
          k ∉ S ∨ 1 < (q.heads.held.filter fun v => v.signer = k).card).card < S.card) ∨
        RunExtends r L.target ⟨q.frame.F.root, .pending⟩

theorem statusFirstCount_iff {Q : Lock → Nat → Prop} {z : Time} : StatusFirstCount r Q z ↔
    ∀ L n, Q L n → L.target.status ≠ .pending → ∀ c j, EmittedAt r c j →
      r.2.cutTime (j + 1) ≤ z → c.slot = L.slot + 1 → BallotAbove r L.target.root c →
      ∀ q ∈ Reads.talliesAt r (r.2.key c.signer) j, q.emittedHead = some c →
        (∃ B ∈ q.frame.tree, B.root = L.target.root) →
        (∃ S : Finset (Fin (Fintype.card V)),
          (∀ k ∈ S, k ∈ q.heads.participants ∧
            (1 < (q.heads.held.filter fun v => v.signer = k).card ∨
              ∃ a ∈ q.heads.held, a.signer = k ∧ a ∈ q.heads.support ∧
                Extends q.frame L.target a.target)) ∧
          (q.heads.participants.filter fun k =>
            k ∉ S ∨ 1 < (q.heads.held.filter fun v => v.signer = k).card).card < S.card) ∨
          RunExtends r L.target ⟨q.frame.F.root, .pending⟩ :=
  Iff.rfl

/-- The count margin: a cover `S` of participants `P` outnumbering the participants outside it
or in `E` bounds `P` and the cover's members in `E` by twice the cover. -/
theorem count_margin {n : Nat} (P S : Finset (Fin n)) (E : Fin n → Prop) [DecidablePred E]
    (h : (P.filter fun k => k ∉ S ∨ E k).card < S.card) :
    P.card + (S.filter E).card < 2 * S.card := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := P) (fun k => k ∉ S ∨ E k)
  have h3 := Finset.card_filter_add_card_filter_not (s := S) E
  have h2 : (P.filter fun k => ¬ (k ∉ S ∨ E k)) ⊆ S.filter fun k => ¬ E k := by
    intro k hk
    obtain ⟨-, hk⟩ := Finset.mem_filter.mp hk
    simp only [not_or, not_not] at hk
    exact Finset.mem_filter.mpr hk
  have := Finset.card_le_card h2
  omega

/-- **The first cover from the count form**: with the participants as `K`, the participants
outside the cover or equivocating, plus the cover, bound the participants and the cover's
equivocators. -/
theorem statusFirstCover_of_count {Q : Lock → Nat → Prop} {z : Time}
    (h : StatusFirstCount r Q z) : StatusFirstCover r Q z := by
  rw [statusFirstCover_iff]
  intro L n hL hst c j hc hjz h1 hab q hq hqe hBf
  rcases statusFirstCount_iff.mp h L n hL hst c j hc hjz h1 hab q hq hqe hBf with
    ⟨S, hSm, hS⟩ | hfin
  · exact Or.inl ⟨S, q.heads.participants, fun k hk => (hSm k hk).1, fun _ h => h,
      fun k hk => (hSm k hk).2, count_margin _ _ _ hS⟩
  · exact Or.inr hfin

end Consensus.EpbsGoldilocks

end
