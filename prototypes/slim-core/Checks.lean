import ConsensusLean.Instances.Goldilocks.Statements.Obligations
import ConsensusLean.Instances.EpbsGoldilocks.Statements.Correct
import Mathlib.Tactic.Linarith
open Consensus Consensus.Model

namespace Slim.Checks

/-! ## The release dependency is implied by `releasable` -/

theorem self_mem_parts {n R I B} (o : Obj n R I B) : o ∈ o.parts := by
  cases o; simp [Obj.parts]

mutual
theorem parts_trans {n R I B} : (o : Obj n R I B) → ∀ x ∈ o.parts, ∀ y ∈ x.parts, y ∈ o.parts
  | .mk a m cs => by
    intro x hx y hy
    simp only [Obj.parts, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hy
    · simp only [Obj.parts, List.mem_cons]
      exact Or.inr (partsList_trans cs x hx y hy)
theorem partsList_trans {n R I B} : (cs : List (Obj n R I B)) →
    ∀ x ∈ Obj.parts.partsList cs, ∀ y ∈ x.parts, y ∈ Obj.parts.partsList cs
  | [] => by intro x hx; simp [Obj.parts.partsList] at hx
  | c :: cs => by
    intro x hx y hy
    simp only [Obj.parts.partsList, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (parts_trans c x hx y hy)
    · exact Or.inr (partsList_trans cs x hx y hy)
end

theorem mem_partsList {n R I B} {cs : List (Obj n R I B)} {x : Obj n R I B} :
    x ∈ Obj.parts.partsList cs ↔ ∃ c ∈ cs, x ∈ c.parts := by
  induction cs with
  | nil => simp [Obj.parts.partsList]
  | cons c cs ih => simp [Obj.parts.partsList, ih]

theorem carried_parts {n R I B} (o : Obj n R I B) : ∀ x ∈ o.carried, x ∈ o.parts := by
  intro x hx; cases o
  simp only [Obj.parts, List.mem_cons]
  exact Or.inr (mem_partsList.2 ⟨x, hx, self_mem_parts x⟩)

theorem ready_of_closed {n : Nat} {B : Goldilocks.AsChainShape.VoteBinding}
    (held : List (Goldilocks.AsChainShape.Wire n B))
    (hcl : ∀ x ∈ held, ∀ y ∈ x.parts, y ∈ held) (c : Goldilocks.AsChainShape.Wire n B)
    (hc : ∀ x ∈ c.carried, x ∈ held) :
    (Goldilocks.AsChainShape.dependencies n (binding := B)).ready held c = true := by
  unfold Goldilocks.AsChainShape.dependencies
  simp only [List.all_eq_true]
  intro part hp
  cases hq : Goldilocks.AsChainShape.forwardParent? (binding := B) part with
  | none => rfl
  | some parent =>
    simp only [decide_eq_true_eq]
    have hpar : parent ∈ part.carried := by
      unfold Goldilocks.AsChainShape.forwardParent? at hq
      split at hq
      · simp only [Option.some.injEq] at hq; subst hq; simp [Obj.carried]
      · simp at hq
    cases c with
    | mk a m cs =>
      simp only [Obj.parts, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hc _ hpar
      · obtain ⟨d, hd, hpd⟩ := mem_partsList.1 hp
        exact hcl _ (hcl d (hc d hd) part hpd) parent (carried_parts part parent hpar)

theorem closure_closed {pub : Public} {Out : Type} {P : Protocol pub Out} (seen : List P.Object) :
    ∀ x ∈ closure seen, ∀ y ∈ x.parts, y ∈ closure seen := by
  intro x hx y hy
  simp only [closure, List.mem_flatMap] at hx ⊢
  obtain ⟨o, ho, hx⟩ := hx
  exact ⟨o, ho, parts_trans o x hx y hy⟩

theorem releasable_carried {pub : Public} {Out : Type} {P : Protocol pub Out}
    (seen : List P.Object) (c : P.Object) (h : releasable seen c = true) :
    ∀ x ∈ c.carried, x ∈ closure seen := by simpa [releasable] using h

/-- Whatever `releasable` accepts, the Goldilocks dependency policy accepts: the field
`Protocol.dependencies` never refuses a release that the engine's own check lets through. -/
theorem dependencies_of_releasable (S : Goldilocks.AsChainShape.Setup) (pub : Public)
    (seen : List (Goldilocks.goldilocksFamily S pub).Object)
    (c : (Goldilocks.goldilocksFamily S pub).Object) (h : releasable seen c = true) :
    (Goldilocks.goldilocksFamily S pub).dependencies.ready (closure seen) c = true := by
  exact ready_of_closed _ (closure_closed seen) c (releasable_carried seen c h)

/-! ## The second delay -/

variable {V M : Type} (p : EnvPoint V) (L : CommLog V M)

/-- What a log owes for the messages of class `C`, by the deadline `dl`. -/
def Owed (C : M → Prop) (dl : Time → Time) (cut : Time) : Prop :=
  ∀ v m t, L.sent v m t → p.HonestAt v t → C m → ∀ w a, t ≤ a → dl a ≤ cut → dl a ≤ p.horizon →
    p.HonestAt w (dl a) → p.AwakeOnClosed w a (dl a) → L.Held p w m (dl a)

/-- A later deadline asks less. -/
theorem Owed.mono {C : M → Prop} {dl dl' : Time → Time} {cut : Time} (hle : ∀ a, dl a ≤ dl' a)
    (hge : ∀ a, a ≤ dl a) (h : Owed p L C dl cut) : Owed p L C dl' cut := by
  intro v m t hs hv hC w a hta hcut hhor hw haw
  have hw' : p.HonestAt w (dl a) := fun hf => hw (p.faultyAt_mono (hle a) hf)
  obtain ⟨t', h1, h2, h3⟩ := h v m t hs hv hC w a hta ((hle a).trans hcut) ((hle a).trans hhor) hw'
    (fun u hu hu' => haw u hu (hu'.trans (hle a)))
  refine ⟨t', h1.trans (hle a), h2, fun u hu hu' hwk => ?_⟩
  rcases le_or_gt u (dl a) with hd | hd
  · exact h3 u hu hd hwk
  · have hb := haw (u - 1) (by have := hge a; simp only [Time] at *; omega)
      (by simp only [Time] at *; omega)
    rw [hwk.2] at hb; exact Bool.noConfusion hb

/-- `PSync g` splits into the part owed at `ΔAC` and the part owed at `ΔFG`. -/
theorem psync_iff (g : Time) : L.PSync p g ↔
    (Owed p L (fun m => ¬ L.fgAtt m) (fun a => max a g + p.env.ΔAC - 1) p.horizon ∧
      ∀ u x τ, 0 ≤ τ → p.HonestAt u τ → p.env.awake u τ = true → x ∈ p.submit u τ →
        ∀ w a, τ ≤ a → max a g + p.env.ΔAC - 1 ≤ p.horizon → max a g + p.env.ΔAC - 1 ≤ p.horizon →
          p.HonestAt w (max a g + p.env.ΔAC - 1) →
          p.AwakeOnClosed w a (max a g + p.env.ΔAC - 1) → L.TxHeld w x (max a g + p.env.ΔAC - 1)) ∧
    Owed p L L.fgAtt (fun a => max a g + p.env.ΔFG - 1) p.horizon :=
  ⟨fun h => ⟨⟨h.msgs, h.txs⟩, h.fgAtts⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

/-- Healthy: `ΔFG ≤ r·ΔAC` and delivery by `ΔFG` give delivery by `r·ΔAC`. -/
theorem healthy_slow (g : Time) (r : Nat) (hr : p.env.ΔFG ≤ (r : Time) * p.env.ΔAC)
    (h : Owed p L L.fgAtt (fun a => max a g + p.env.ΔFG - 1) p.horizon) :
    Owed p L L.fgAtt (fun a => max a g + (r : Time) * p.env.ΔAC - 1) p.horizon := by
  refine h.mono p L (fun a => ?_) (fun a => ?_)
  · linarith
  · have := p.env.ΔFG_pos; have := le_max_left a g; simp only [Time] at *; omega

/-- Sleepy and outage: at a `ΔFG` beyond the horizon nothing is owed for the second class. -/
theorem nothing_owed (g cut : Time) (hg : 0 ≤ g) (hs : ∀ v m t, L.sent v m t → 0 ≤ t)
    (h : p.horizon + 1 < p.env.ΔFG) :
    Owed p L L.fgAtt (fun a => max a g + p.env.ΔFG - 1) p.horizon ∧
      Owed p L L.fgAtt (fun a => a + p.env.ΔFG - 1) cut := by
  constructor
  · intro v m t _ _ _ w a _ _ hh
    have := le_max_right a g; simp only [Time] at *; omega
  · intro v m t hsent _ _ w a hta _ hh
    have := hs v m t hsent; simp only [Time] at *; omega

/-! ## One participation bound instead of five definitions -/

variable [Fintype V] [DecidableEq V]

/-- Among `K t`, the validators ready at `t` exceed fraction `θ` of the ready ones, the compromised
ones and, with a look-back `η > 0`, everyone awake in `[t − η, t]`. Faults up to `t + W` count. -/
def Majority (θ : ℚ) (η c W : Time) (K : Time → Finset V) (t : Time) : Prop :=
  (K t).Nonempty →
    let q := p.retain (p.lookAhead W t)
    let recent := if η ≤ 0 then ∅ else q.awakeIn (max 0 (t - η)) t
    θ * (((q.readyAt c t ∪ recent ∪ q.faultyAt t) ∩ K t).card : ℚ) < ((q.readyAt c t ∩ K t).card : ℚ)

theorem ready_disj (q : EnvPoint V) (c t : Time) (K : Finset V) :
    ((q.readyAt c t ∪ q.faultyAt t) ∩ K).card = (q.readyAt c t ∩ K).card + (q.faultyAt t ∩ K).card := by
  rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp only [Finset.mem_inter, EnvPoint.readyAt, Finset.mem_filter] at hv hv'
  exact hv.1.2.1 hv'.1

theorem committee_iff (K : Time → Finset V) (θ : ℚ) (η c W a b : Time) :
    p.CommitteeSleepyOn K θ η c W a b ↔ ∀ t, a ≤ t → t ≤ b → Majority p θ η c W K t := by
  unfold EnvPoint.CommitteeSleepyOn Majority
  refine forall_congr' fun t => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_
  by_cases h : η ≤ 0
  · simp only [h, ite_true, Finset.union_empty]; rw [ready_disj]
  · simp only [h, ite_false]

theorem population_iff [Nonempty V] (θ : ℚ) (η c W a b : Time) :
    p.EtaSleepyOn θ η c W a b ↔ ∀ t, a ≤ t → t ≤ b → Majority p θ η c W (fun _ => Finset.univ) t := by
  unfold EnvPoint.EtaSleepyOn Majority
  refine forall_congr' fun t => forall_congr' fun _ => forall_congr' fun _ => ?_
  simp only [Finset.univ_nonempty, true_imp_iff, Finset.inter_univ]
  by_cases h : η ≤ 0
  · have := ready_disj (p.retain (p.lookAhead W t)) c t Finset.univ
    simp only [Finset.inter_univ] at this
    simp only [EnvPoint.EtaReadyAbove, h, ite_true, EnvPoint.ReadyAbove, Finset.union_empty, this,
      EnvPoint.faultCount, Nat.cast_add]
  · simp only [EnvPoint.EtaReadyAbove, h, ite_false]

theorem sleepy_iff [Nonempty V] (θ : ℚ) (c W a b : Time) :
    p.SleepyOn θ c W a b ↔ ∀ t, a ≤ t → t ≤ b → Majority p θ 0 c W (fun _ => Finset.univ) t := by
  rw [← population_iff]; simp [EnvPoint.SleepyOn, EnvPoint.EtaSleepyOn, EnvPoint.EtaReadyAbove]

end Slim.Checks
#print axioms Slim.Checks.dependencies_of_releasable
#print axioms Slim.Checks.healthy_slow
#print axioms Slim.Checks.nothing_owed
#print axioms Slim.Checks.committee_iff
#print axioms Slim.Checks.population_iff
