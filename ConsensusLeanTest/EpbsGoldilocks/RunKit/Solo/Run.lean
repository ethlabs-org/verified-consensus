module
public import ConsensusLean.Instances.EpbsGoldilocks.Milestones.Statements.Economics

@[expose] public section

/-! # Runs made only of one node's ticks

`SoloRun`: a run in which one node ticks at every time from `0` to `last` and nothing else happens.
The node holds the seats it needs up to its proposal at time `4` (slot `1`) and proposes nothing
after it. `RunKit/Solo` proves for every such run that the node proposes `B1` at time `4`, releases
the envelope binding it and keeps the invariant `Inv` to the end (`run_facts`, `inv_cut`,
`released_envelope`). The runs of `Singleton/` and `MultiNode/LongRun/` are instances. -/

namespace Consensus.EpbsGoldilocks

open Model

namespace SoloRun

/-- Singleton seats, genesis root `0`. -/
def ep1 : EpbsParams where
  k := 2
  two_le_k := le_rfl
  c := 2
  two_le_c := le_rfl
  fgSlots := 2
  two_le_fgSlots := le_rfl
  timeout := 6
  genesisRoot := 0
  headSeats := 1
  ptcSeats := 1
  headSeats_pos := one_pos
  ptcSeats_pos := one_pos

/-- The duties of a tick at `t` that propose nothing. -/
def Basic (t : Time) (d : Duty) : Prop :=
  d = .tick t ∨ d = .receive t ∨ d = .release ∨ d = .attest ∨ d = .retry ∨ ∃ s, d = .offer s

theorem basic_of_mem {t : Time} (l : List Duty) {l' : List Duty} (h : l' = l)
    {d : Duty} (hd : d ∈ l')
    (hl : ∀ d ∈ l, Basic t d) : Basic t d := hl d (h ▸ hd)

end SoloRun

open SoloRun

structure SoloRun where
  V : Type
  [fintype : Fintype V]
  [decEq : DecidableEq V]
  awake : V → Time → Bool
  /-- The run, with `Δ = 1`. -/
  run : Run (epbsFamily ep1) (⟨1, one_pos, awake⟩ : Env V)
  valid : run.ExecutionValid
  /-- The node that ticks. -/
  me : V
  awake_me : ∀ t, awake me t = true
  last : Nat
  last_ge : 5 ≤ last
  length : run.events.length = last + 1
  tick : ∀ i ≤ last, run.events[i]? = some (.tick me (i : Int))
  key_me : (run.ownKey me).val = 0
  /-- The node holds every seat but the proposals of slots other than `1`. -/
  sel_me : ∀ r, (∀ s ≠ 1, r ≠ .proposer s) → run.ownKey me ∈ run.sel r
  /-- After its proposal the node only runs duties that propose nothing. -/
  late : ∀ t : Nat, 5 ≤ t → t ≤ last → ∀ d ∈
    (protoOf (epbsFamily ep1) ⟨1, one_pos, awake⟩).duties t,
    run.ownKey me ∈ run.sel ((protoOf (epbsFamily ep1) ⟨1, one_pos, awake⟩).role d) → Basic t d

namespace SoloRun

attribute [instance] fintype decEq

variable (S : SoloRun)

abbrev env : Env S.V := ⟨1, one_pos, S.awake⟩

noncomputable abbrev P := protoOf (epbsFamily ep1) S.env

/-- The system run. -/
noncomputable abbrev R : (epbsSystem ep1 S.V).Run := ⟨S.env, S.run⟩

end SoloRun

end Consensus.EpbsGoldilocks
