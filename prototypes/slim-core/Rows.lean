import Regimes
/-! # The sleepy and healthy guarantees on the new core

`G` with leaders `L` is a protocol of the new core that reads as one of today's at every second delay
(`hG`). Because `G` does not depend on the delay, a run of `G` may be read at the delay its regime
needs. -/
open Consensus.Model (VoteIO)
namespace Slim.Bridge

variable {O : Consensus.OutputSchema} {F : Consensus.Model.ProtocolFamily O}

/-- The vote authentication given to today's nodes, from the membership of the new core. -/
abbrev IO (F : Consensus.Model.ProtocolFamily O) := (X : Time) → (hX : 0 < X) →
  (pub : Slim.Public) → Fin pub.n → Slim.Membership pub.n (F (pub.at X hX)).Role (F (pub.at X hX)).Body →
    VoteIO (F (pub.at X hX)).Token (F (pub.at X hX)).Role (F (pub.at X hX)).VoteData pub.n

/-- **`G` never reads the second delay**: at every `X` it is today's protocol at `X`. -/
def Reads (G : Slim.ProtocolFamily (schema O)) (L : Slim.Leaders G) (io : IO F)
    (LO : Consensus.Model.Leaders F) : Prop :=
  ∀ (X : Time) (hX : 0 < X), (⟨G, L⟩ : (G : Slim.ProtocolFamily (schema O)) × Slim.Leaders G) =
    ⟨family F X hX (io X hX), lead LO⟩

/-- Every valid run has the vote authentication that today's model asks for. -/
def HasTokens (io : IO F) : Prop :=
  ∀ (X : Time) (hX : 0 < X) (V : Type) [Fintype V] [DecidableEq V] (W : Slim.World V)
    (rho : Slim.Run (family F X hX (io X hX)) W), rho.Valid → Nonempty (Tokens rho)

variable {G : Slim.ProtocolFamily (schema O)} {L : Slim.Leaders G} {io : IO F}
  {LO : Consensus.Model.Leaders F} {K : Consensus.Advert} (hG : Reads G L io LO)
  (hF : ∀ X hX (pub : Slim.Public), Redundant (F (pub.at X hX))) (htok : HasTokens io)
  (hold : Consensus.Correct LO K) {V : Type} [Fintype V] [DecidableEq V] {W : Slim.World V}
  (rho : Slim.Run G W) (hv : rho.Valid)
include hG hF htok hold hv

/-- The two sleepy rows. -/
theorem sleepy_rows (hr : Slim.Sleepy L (advert K) rho) (c : Slim.Capability) (g : O.Id)
    (hc : c ≠ .final) (hg : O.output (cap c) = some g) :
    (Slim.Safe (advert K) rho g 0 ∨ rho.HashCollision) ∧
    ∀ i, Slim.LedOn L (advert K) rho c i 0 W.horizon →
      Slim.Live (advert K) rho g 0 (Slim.delays rho ((advert K).params.latency c i)) ∨
        rho.HashCollision := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨Or.inl ⟨fun v => hV.elim v, fun v => hV.elim v⟩,
      fun _ _ => Or.inl fun _ _ _ _ _ _ v => hV.elim v⟩
  have hX : 0 < W.horizon + 2 := by have := hv.horizon_nonneg; linarith
  cases hG (W.horizon + 2) hX
  obtain ⟨T⟩ := htok _ hX V W rho hv
  have hF' := hF (W.horizon + 2) hX
  have hs := hv.toScheduled
  have hrun := hold.runs V _ T.old (valid_to rho T hF' hv)
  have hsl := sleepy_to rho T hF' hs LO K (by linarith) hr
  have hc' : cap c ≠ .final := by cases c <;> simp_all [cap]
  refine ⟨(hrun.sleepySafe _ g hc' hg hsl).imp (safe_of rho T hF' hs K g 0)
    (collision_of rho T hF' hs), fun i hled => ?_⟩
  exact (hrun.sleepyLive _ g hc' hg i hsl ((ledOn_iff rho T LO K c i _ _).1 hled)).imp
    (live_of rho T hF' hs K g 0 _) (collision_of rho T hF' hs)

/-- The two healthy rows. -/
theorem healthy_rows (c : Slim.Capability) (g : O.Id) (hg : O.output (cap c) = some g) (i : K.Idx)
    (gst : Time) (hr : Slim.Healthy L (advert K) rho gst) :
    (Slim.LedOn L (advert K) rho c i (Slim.readyFrom (advert K) rho gst) W.horizon →
      Slim.Live (advert K) rho g (Slim.healFrom (advert K) rho c i gst)
        (Slim.delays rho ((advert K).params.latency c i)) ∨ rho.HashCollision) ∧
    (c ≠ .final → Slim.LedOn L (advert K) rho c i (Slim.readyFrom (advert K) rho gst)
        (Slim.healFrom (advert K) rho c i gst) →
      Slim.Safe (advert K) rho g (Slim.healFrom (advert K) rho c i gst) ∨ rho.HashCollision) := by
  have hX : 0 < ((K.params.fgDelay : Nat) : Time) * W.Δ :=
    mul_pos (Int.natCast_pos.2 K.params.fgDelay.pos) W.Δ_pos
  cases hG _ hX
  obtain ⟨T⟩ := htok _ hX V W rho hv
  have hF' := hF _ hX
  have hs := hv.toScheduled
  have hrun := hold.runs V _ T.old (valid_to rho T hF' hv)
  have hh := healthy_to rho T hF' hs LO K rfl gst hr
  refine ⟨fun hled => ?_, fun hc hled => ?_⟩
  · exact (hrun.healthyLive _ g hg i gst hh ((ledOn_iff rho T LO K c i _ _).1 hled)).imp
      (live_of rho T hF' hs K g _ _) (collision_of rho T hF' hs)
  · have hc' : cap c ≠ .final := by cases c <;> simp_all [cap]
    exact (hrun.healedSafe _ g hc' hg i gst hh ((ledOn_iff rho T LO K c i _ _).1 hled)).imp
      (safe_of rho T hF' hs K g _) (collision_of rho T hF' hs)

end Slim.Bridge
#print axioms Slim.Bridge.sleepy_rows
#print axioms Slim.Bridge.healthy_rows
