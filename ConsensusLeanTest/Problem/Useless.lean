module
public import ConsensusLean.Spec.Occurs
import ConsensusLean.Lemmas.Model.Protocol

public section

/-! # The certified definition rejects useless protocols

`HealthyCorrect` is conditional, so a protocol that does nothing could pass if its conditions were
never met. These two tests are about the certified definition for a fixed validator set
(`Spec/Correct`, `Spec/Occurs`), for any output schema, leaders and numbers:

* `silent_rejected`: a protocol with an output that is always empty is not both live when healthy
  and shown to have healthy runs.
* `inventor_rejected`: a protocol that outputs a transaction from the start is not always correct:
  on a run in which nobody submits it, no node has it from anywhere. -/

namespace Consensus
open Model Blocks

variable {O : OutputSchema} {F : ProtocolFamily O} {cap : Capability} {g : O.Id}

/-- **A silent protocol is rejected.** On the healthy run that `Occurs` gives, a transaction is owed
to a ready node, which reads nothing. -/
theorem silent_rejected (hg : O.output cap = some g) (silent : ∀ pub st, (F pub).out g st = [])
    (L : Leaders F) (K : Advert) (V : Type) [Fintype V] [DecidableEq V] :
    ¬ (HealthyCorrect L K ∧ Occurs L K (regimes L K) V) := by
  rintro ⟨correct, occurs⟩
  obtain ⟨i⟩ := K.idx_nonempty
  obtain ⟨E, rho, ⟨-, hv, hf, hc⟩, -, ⟨-, hh, hl⟩,
    ⟨x, t, t', u, w, h0, hu, ha, hx, -, -, ht, hb, hw⟩, -⟩ :=
    occurs.healthy cap i 2 0 (by decide) le_rfl
  rcases correct V E rho hv with h | h | h
  · have hr := h.healthyLive cap g hg i 0 hh hl x t t' ⟨u, t, h0, le_rfl, hu, ha, hx⟩ ht hb w hw
    have he : (reads rho).readAt g w t' = [] := silent _ _
    rw [he] at hr
    cases hr
  · exact hf h
  · exact hc h

/-- **A protocol that invents a transaction is rejected**, whatever `txs` and `α` its claim names.
The run is the shortest one: its only validator sleeps, and nothing is ever sent. -/
theorem inventor_rejected (hg : O.output cap = some g) {x : Tx}
    (invents : ∀ pub k r, x ∈ (F pub).out g ((F pub).init k r))
    (txs : ∀ pub, (F pub).Object → List Tx) (α : ℚ) :
    ¬ AlwaysCorrect F txs α := by
  intro correct
  let E : Env (Fin 1) := ⟨1, by decide, fun _ _ => false⟩
  choose sel hsel using fun r => ((protoOf F E).selSpec r).admits_exists
  let rho : Run F E := Run.mk (fun _ => ∅) monotone_const 0 [] (Equiv.refl _) sel
    (fun _ _ => []) (fun _ _ => []) fun _ => 0
  have hv : rho.StructuralValid := {
    horizon_nonneg := le_rfl
    sorted := .nil
    nodup := .nil
    in_horizon := fun _ h => absurd h List.not_mem_nil
    honest_only := fun _ h => absurd h List.not_mem_nil
    tick_total := fun _ _ _ _ _ h => absurd h Bool.false_ne_true
    tick_awake := fun _ _ h => absurd h List.not_mem_nil
    deliver_awake := fun _ _ _ h => absurd h List.not_mem_nil
    restart_at_wake := fun _ _ h => absurd h List.not_mem_nil
    wake_restart := fun _ t h0 ht => absurd h0 (not_lt.2 ht)
    selValid := hsel }
  rcases (correct (Fin 1) E rho hv).noneInvented with h | ⟨u, i, w, o, o', t, h, -⟩ |
    ⟨y, z, -, ⟨o, ⟨v, i, hi, -, ho⟩, -⟩, -⟩
  · rcases h cap g hg 0 0 le_rfl (Finset.notMem_empty _) x (invents _ _ _) with
      ⟨_, _, -, -, h⟩ | ⟨_, -, -, _, h, -⟩
    · cases h
    · cases h
  · cases h
  · obtain rfl := Nat.le_zero.1 hi
    exact List.not_mem_nil (show o ∈ [] from ho)

end Consensus
end
