module
public import ConsensusLeanLayers.Check.EpbsQuick
public import ConsensusLeanLayers.Check.Highest
public import ConsensusLeanLayers.Check.QuickClaims

public section

/-! # With early confirmation a leader builds on a block where a head may stop

`Framed.leader_stops` takes this from the claims of a level, and those ask that the others are few
in every slot. After a disturbance they are few from slot `g` on only. It holds then too, for
Goldilocks and for ePBS. -/

set_option linter.style.longLine false

namespace Consensus.Layers

open Chain Finality Framed

variable {V : Type} [Finite V] {k c g : Nat} {committee : Nat → Set V} {honest : Set V}

theorem Optimistic.leader_stops {B : Type} [PartialOrder B] [OrderBot B] {rank : B → Nat} {r : Run V B} {f : Record V B} {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {q : Quick V B}
    (R : Runs k c committee rank r f justified K honest q) (some : ∀ s, (committee s).Nonempty) (few : ∀ s ≥ g, 2 * (r.others s).ncard < (committee s).ncard) (off : 3 * {v | f.Offends v}.ncard < Nat.card V)
    {s : Nat} {p : V} {Q : Proposal V B} (hQ : (p, Q) ∈ r.leaders (s + 1)) : Q.parent ∈ ((K p (4 * (s + 1))).limits f).stop := by
  have G := given_from R (fun s => (Set.ncard_pos (Set.toFinite _)).2 (some s)) few
  obtain ⟨-, -, e, H, hH, hb⟩ := R.chain.proposes s p Q hQ
  obtain rfl : Q.parent = H := hb
  rw [e] at hH
  have h := (limitsWork.heads V B (fun _ A => A.ncard) rank ((K p (4 * s + 4)).limits f) Set.univ _ s (r.look p s 4 (4 * s + 4)) R.ranks (G.finite p _) (rootInReach V B f justified K _ r honest R.finality R.tied off p _)
    (fun W hW => hW.2.1) (G.binds_fit p s (r.look p s 4 (4 * s + 4)))).2 Q.parent
  rw [inside_univ] at h
  refine (h ?_).resolve_right fun h => h.1 rfl
  have e' := forHead_propose (Φ := lim f K) (dom := r.domain) (v := p) (s := s)
  change (byScore _ rank (forHead (lim f K) r.domain p s (4 * s + 4)).cross (forHead (lim f K) r.domain p s (4 * s + 4)).stop s _).IsEnd (insert (forHead (lim f K) r.domain p s (4 * s + 4)).root _) Q.parent at hH
  rwa [e'] at hH

theorem TodayEpbsQuick.leader_stops {B : Type} [PartialOrder B] [OrderBot B] {onPayload : B → Prop} {slot rank : B → Nat} {r : Run V (Epbs.Place onPayload)} {W : TodayEpbs.Mail V B} {f : Record V (Epbs.Place onPayload)}
    {justified : Epbs.Place onPayload → Option (Nat × Epbs.Place onPayload)} {K : V → Nat → Known (Epbs.Place onPayload)} {q : Quick V (Epbs.Place onPayload)}
    (R : Runs k c committee slot rank r W f justified K honest q) (some : ∀ s, (committee s).Nonempty) (few : ∀ s ≥ g, 2 * (r.others s).ncard < (committee s).ncard) (off : 3 * {v | f.Offends v}.ncard < Nat.card V)
    {s : Nat} {p : V} {Q : Proposal V (Epbs.Place onPayload)} (hQ : (p, Q) ∈ r.leaders (s + 1)) : Q.parent ∈ ((K p (4 * (s + 1))).limits f).stop := by
  have G := (start_from R (fun s => (Set.ncard_pos (Set.toFinite _)).2 (some s)) few).1
  obtain ⟨-, -, e, H, hH, hb⟩ := R.chain.chain.proposes s p Q hQ
  obtain rfl : Q.parent = H := hb
  rw [e] at hH
  exact ((TodayEpbs.heads_on (core R) off (G.binds_fit p s (r.look p s 4 (4 * s + 4)))).2 _ hH).resolve_right fun h => absurd h.1 (Nat.ne_of_lt (Nat.lt_succ_self _))

end Consensus.Layers
end
