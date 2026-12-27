module
public import ConsensusLeanTest.Layers.Check.EpbsClaims
public import ConsensusLeanTest.Layers.Combined.TodayEpbsMembers

public section

/-! # The payload committee of today's ePBS reports a payload that is out in time

Not part of the design and not measured. -/

set_option linter.style.longLine false

namespace Consensus.Layers.TodayEpbs
open Chain Epbs Finality Framed Run Relation

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {onPayload : B → Prop} {k c : Nat} {committee : Nat → Set V} {slot rank : B → Nat}
  {r : Run V (Place onPayload)} {W : Mail V B} {f : Record V (Place onPayload)} {justified : Place onPayload → Option (Nat × Place onPayload)}
  {K : V → Nat → Known (Place onPayload)} {honest : Set V} {M : Members V B}

section
variable (R : Runs k c committee slot rank r W f justified K honest)
include R

theorem membersAgree (hM : Reports slot rank (lim f K) r W (memberLocks k c committee (lim f K) (lev slot rank k c committee f K r W).ballot r) M) : MembersAgree (outcome (lev slot rank k c committee f K r W) r W) r M :=
  fun s _ _ _ hg hl hQ => (agreed R hg hl hQ).tells R (member_low R hg hl hQ) hM (Nat.succ_pos s)

theorem timelyIn (hM : Reports slot rank (lim f K) r W (memberLocks k c committee (lim f K) (lev slot rank k c committee f K r W).ballot r) M) : TimelyIn (lev slot rank k c committee f K r W) r W M :=
  fun s p Q p' Q' a hg hl hl' hQ hW hhas => payloadIn R s p Q p' Q' a (Nat.zero_le s) hg hl hl' hQ
    ((agreed R (fun i a b => hg i a (by omega)) hl hQ).ready R (member_low R (fun i a b => hg i a (by omega)) hl hQ) hM (Nat.succ_pos s) (R.chain.proposes (s + 1) p' Q' (hl'.1.1 ▸ rfl)).1 hW hhas)

end

theorem memberClaimed (V B : Type) [Finite V] [PartialOrder B] [OrderBot B] (onPayload : B → Prop) (k c : Nat) : MemberClaims V B onPayload k c :=
  fun _ _ _ _ _ _ _ _ _ _ R hM => ⟨membersAgree R hM, timelyIn R hM⟩

end Consensus.Layers.TodayEpbs
end
