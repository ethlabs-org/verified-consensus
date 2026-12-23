module
public import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Node.Lift
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Sleepy.Kernel.Transport
import ConsensusLean.Instances.Goldilocks.Lemmas.Growing.Compose.GoldilocksAC

public section

/-! # Goldilocks under `Sleepy` with growing faults: what an origin carries to the next voters

The growing-fault forms of `Compose/Sleepy/Transport`. Each event is read with its node honest at
its own cut: the writer of an origin at its event cut `i₀`, the next voter at its vote cut `i`;
a vote or a head travels from the writer to the voter (`SleepyServiceFrom`, the service from a
start `a` with `a + κ ≤ t_s`) with the writer honest at its send or acceptance, which may be long
before a compromise that comes before the vote; a head the writer accepted before `a` reaches the
voter by the catch-up, before `a + κ`.

* `carryAt_of_writer_at`: `Carry_y` for votes released by a writer while honest in
  `[t_s, t_s + 2Δ)` whose heads, above the voter's `Σ.F`, are genesis or accepted by the writer
  while honest before `t_s + 2Δ`;
* `writer_votes_at`: what either kind of writer did with its counted votes;
* `writer_carry_at`: `Carry_y` for the counted votes of an origin of label
  `s` at a slot-`(s+1)` vote whose `Σ.F` is at or below it;
* `result_writer_pool_at` (A1.8 (d)): every slot-`s` vote of the voter's merged view reaches the
  pool of the result's writer, honest at its update (`t_s + 6Δ`); the voter relays each vote it
  admitted while honest.

The voter's side is the static argument on the prefix through its vote, with the deliveries as
premises (`carryAt_of_delivered`); the deliveries come from the service. -/

namespace Consensus.Goldilocks.Compose.Growing

open AC (ACParams Vote Payload)

/-! ### One honest voter over an AC trace, with the deliveries given -/

section Node

variable {FGP : Type} {sp : ACParams} {H : Set (Fin sp.n)}
  {U : Set (AC.Blk sp.n FGP)} {T : AC.GTrace sp FGP}

/-- **`Carry_y` from deliveries.** For an honest `y` casting its slot-`(s+1)` vote: if each counted
vote is of slot `s`, has a release time `τ ∈ [t_s, t_s + 2Δ)` at which it is served to `y` (once
`y`'s deadline for `τ` is at or before the vote), and has a head that is genesis or is relayed to
`y` from a time before `t_s + 2Δ` (likewise) or that `y` accepted before the freeze `t_s + 3Δ`, then
`Carry_y(s, ·, ·)` holds for the counted votes: `carryAt_of_served`, with the frames closed under
acceptance by `frame_anc_accepted`. This is the voter's side of the carry, without the sender. -/
theorem carryAt_of_delivered {ini} (hr : ACLocalRun (AC.goldilocksAC sp FGP) H U T ini)
    (hini : ∀ y, AC.VoteStart sp.genesisRoot (ini y)) {s : Nat}
    {y : Fin sp.n} (hy : y ∈ H) {i : Nat} {ℓ : ACLabel (AC.goldilocksAC sp FGP)}
    {e : AC.Em sp FGP} (hc : AC.CastAt T y i ℓ e) (hs : e.msg.slot = s + 1)
    {CV : Set (Vote sp.n)}
    (hW : ∀ v ∈ CV, v.slot = s ∧
      (∃ τ, sp.ts s ≤ τ ∧ τ < sp.ts s + 2 * sp.Δ ∧
        (T.deadline y i τ ≤ T.time i → AC.MessageServedBefore T y i τ v)) ∧
      ∃ Hv : AC.Blk sp.n FGP, Hv.root = v.head ∧
        ((∃ τ, τ < sp.ts s + 2 * sp.Δ ∧ (T.deadline y i τ ≤ T.time i →
            ∃ k ≤ i, T.AcceptAt y k Hv ∧ T.time k < T.deadline y k τ)) ∨
          AC.AcceptedBefore T y Hv (sp.ts s + 3 * sp.Δ))) :
    AC.CarryAt T U y i e s CV :=
  SleepyKernel.carryAt_of_delivered hr hini hy hc hs hW

end Node

variable {sp : ACParams}
  {dg : Digest (List (FG.Att sp.n)) (Payload sp.n)} {H : Time → Set (Fin sp.n)}
  {tr : GoldilocksTrace sp} {ΔF : Time} {proposer : Nat → Fin sp.n}

end Consensus.Goldilocks.Compose.Growing

end
