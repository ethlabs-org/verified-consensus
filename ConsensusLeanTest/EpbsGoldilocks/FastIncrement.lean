module
public import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
public import ConsensusLeanTest.EpbsGoldilocks.G4bRejection.Kit
import ConsensusLean.Instances.Goldilocks.Lemmas.AC.Schedule

@[expose] public section

/-! # The fast-lock increment is `c`, not the FG delay

`EpbsParams` has a fast-lock increment `c` and an FG delay `fgSlots`, and `clock` hands `c` to the
AC. The parameters here keep them apart: `c = 3`, `fgSlots = 2`, `k = 6`. The tests evaluate the
Spec's `AC.fastExpiry` at `clock epC` at the start of slot 4, on a frame that holds only
genesis, for a node whose one live fast lock is from slot 3.

* `renewed_expiry_follows_c`: a lock that expires at 5 is renewed to `5 + c = 8`. With `fgSlots` as
  the increment it would be 7; the cap `4 + k = 10` does not bind.
* `renewed_expiry_capped`: a lock that expires at 9 is renewed to the cap `10`, not to
  `9 + c = 12`. -/

namespace Consensus.EpbsGoldilocks.Test.FastIncrement

/-- Valid parameters with `c ≠ fgSlots`. -/
def epC : EpbsParams where
  k := 6
  two_le_k := by decide
  c := 3
  two_le_c := by decide
  fgSlots := 2
  two_le_fgSlots := le_rfl
  timeout := 6
  genesisRoot := 0
  headSeats := 1
  ptcSeats := 1
  headSeats_pos := one_pos
  ptcSeats_pos := one_pos

section Frame

variable (sp : Goldilocks.AC.ACParams)

def key : Fin sp.n := ⟨0, sp.toParams.hn⟩

/-- The genesis beacon. -/
def gen : Beacon sp.n := ⟨0, none, 0, key sp, 0, [], ⟨none, ⟨0, key sp, 0, 0⟩, ⟨∅, ∅⟩, []⟩⟩

/-- The frame that holds only genesis. -/
def Φ : Frame sp.n := ⟨{gen sp}, gen sp, {gen sp}⟩

/-- The fast lock of slot 3 on genesis with expiry `e`. -/
def lock (e : Nat) : Lock := ⟨⟨0, .pending⟩, 3, true, e⟩

/-- A node whose one lock is `lock e`. -/
def A (e : Nat) : State sp.n :=
  { latestConfirmed := ⟨0, .pending⟩, proposerKey := key sp, locks := [lock e] }

/-- Until it expires, the lock is live on its own target. -/
theorem live_A {e : Nat} {t : Time} (he : sp.slot t ≤ e) :
    AC.live sp (A sp e) (Φ sp) t = [lock e] := by
  have hd : Confirmation.deepest (Φ sp) (fun x =>
      AC.domain sp (A sp e) (Φ sp) (Φ sp).tree x ∧ Extends (Φ sp) x (lock e).target) =
      some (lock e).target :=
    G4bRejection.deepest_eq_top (Set.finite_singleton _) (Set.injOn_singleton _ _)
      ⟨⟨gen sp, ⟨rfl, .refl, gen sp, rfl, rfl, .refl⟩, rfl, Or.inl rfl⟩, .refl⟩ fun _ hy => hy.2
  have hheld : ∃ B ∈ (Φ sp).tree, B.root = (lock e).target.root := ⟨gen sp, rfl, rfl⟩
  have hexp : sp.slot t ≤ (lock e).expiry := he
  unfold AC.live
  rw [show (A sp e).locks = [lock e] from rfl, List.filterMap_cons, List.filterMap_nil]
  simp only [hexp, hheld, and_self, ↓reduceIte, hd, Option.map_some]

end Frame

variable (p : Model.Public) (hn : 0 < p.n)

theorem slot_four : (clock epC p hn).slot ((clock epC p hn).ts 4) = 4 :=
  Goldilocks.AC.slot_of_mem _ 4 le_rfl
    ((clock epC p hn).toParams.slotTime_strictMono (Nat.lt_succ_self 4))

/-- **The increment is `c`.** In slot 4 a live fast lock that expires at 5 is renewed to
`5 + c = 8`, neither `5 + fgSlots = 7` nor the cap `10`. -/
theorem renewed_expiry_follows_c :
    let sp := clock epC p hn
    AC.fastExpiry sp (A sp 5) (Φ sp) (sp.ts 4) 4 = 8 := by
  intro sp
  unfold AC.fastExpiry
  rw [live_A sp (by rw [slot_four]; decide)]
  rfl

/-- **The cap holds.** In slot 4 a live fast lock that expires at 9 is renewed to `4 + k = 10`,
not to `9 + c = 12`. -/
theorem renewed_expiry_capped :
    let sp := clock epC p hn
    AC.fastExpiry sp (A sp 9) (Φ sp) (sp.ts 4) 4 = 10 := by
  intro sp
  unfold AC.fastExpiry
  rw [live_A sp (by rw [slot_four]; decide)]
  rfl

end Consensus.EpbsGoldilocks.Test.FastIncrement

end
