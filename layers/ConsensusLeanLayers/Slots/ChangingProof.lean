module
public import ConsensusLeanLayers.Slots.Changing
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.MassExit
public import ConsensusLean.Instances.Goldilocks.TableRule.View
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Held
import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.View
import ConsensusLean.Lemmas.Model.Mempool
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Requests become final and take effect, for both engines

From `LeadersFinal`, for every rule that hands over and settles, and from `Carries` for the first
part. Between the two are the library's `HealthyRows`: finality is fresh, and as long as nothing
goes wrong requests become final. The runs on which changes occur need the same two facts
(`Lemmas/TableRule/MassExit`). -/

namespace Consensus.Layers.Slots.Changing

open Consensus Consensus.Model Goldilocks Goldilocks.TableRule

variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {L : Leaders F} {K : Advert} {rho : Run F E} {M : Mechanism}

section
variable {N : Host F (pubOf E)} {hn : N.P.n = Fintype.card V} {tr : RunTrace N.A}
  {H : Time → Set (Fin N.P.n)} {U : Set N.A.Blk} {cut : Nat → Nat} {i : K.Idx} {gst : Time}

/-- **A recent leader's block is final** at every ready node, with the transactions that the leader
had. -/
private theorem recent {led : N.A.Blk → Prop} (T : TraceLink N rho hn tr H U cut)
    (hv : rho.ExecutionValid) (h : LeadersFinal K N rho i gst led) (carries : Carries K N rho led)
    {s t' : Time} (hs : healFrom K rho .final i gst ≤ s)
    (hle : s + delays rho (K.params.latency .final i) ≤ t') (hh : t' ≤ rho.horizon) {v : V}
    (hr : rho.point.Ready (delays rho K.params.catchUp) v t') :
    ∃ B ∈ finalChain (nodeAt N rho v ((reads rho).endCut t')), ∃ (k : Fin (Fintype.card V))
      (τ : Time), s < τ ∧ τ ≤ rho.horizon ∧
        rho.point.Ready (delays rho K.params.catchUp) (rho.key k) τ ∧
        Blocks.decodeTxs B.input = mempool rho.inbox (rho.key k) τ := by
  have hΔ := E.ΔAC_pos
  have e : t' - delays rho (K.params.latency .final i) + delays rho (K.params.latency .final i) =
      t' := by linarith
  obtain ⟨u, k, hu, A, hA, B, -, gA, -, -, -, -, hq, h6, -, hread⟩ := finalWindows_iff.1 h.windows
    (t' - delays rho (K.params.latency .final i)) (by linarith) (by rw [e]; exact hh)
    ⟨v, by rw [e]; exact hr⟩
  rw [e] at h6 hread
  have h0 : 0 ≤ healFrom K rho .final i gst := (le_max_right gst 0).trans
    (le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) hΔ.le))
  have hz : N.P.slotTime A.slot ≤ rho.horizon := by linarith
  obtain ⟨p, hp, hin⟩ := carries A gA hz
  obtain ⟨_, -, -, hch⟩ := held_snoc (T.holds hv hu).1 hA fun h => by
    have : A.slot = 0 := congrArg (·.slot) h
    rw [this, N.P.slotTime_zero] at hq
    linarith
  exact ⟨A.fgView, (hread v hr).subset (by rw [hch]; simp), p, N.P.slotTime A.slot, by linarith, hz,
    hp, hin⟩

/-- **Requests become final where leaders carry them**: a request reaches the next leader within a
message delay, so it is in its block. -/
theorem requested {led : N.A.Blk → Prop} (T : TraceLink N rho hn tr H U cut)
    (hv : rho.ExecutionValid) (h : LeadersFinal K N rho i gst led) (carries : Carries K N rho led)
    (hc : 1 ≤ K.params.catchUp) (hs : rho.log.PSync rho.point gst) :
    Requested K N rho i gst := by
  refine requested_iff.2 fun x t t' hx hd hle hh v hv' => ?_
  have hΔ : 0 < E.ΔAC := E.ΔAC_pos
  have hm := le_max_left t (healFrom K rho .final i gst)
  have hm' := le_max_right t (healFrom K rho .final i gst)
  obtain ⟨B, hB, k, τ, hτ, hτh, hr, hin⟩ := recent T hv h carries
    (s := max t (healFrom K rho .final i gst) + E.ΔAC) (by linarith) hle hh hv'
  refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨B, hB, ?_⟩, by rw [hn]; exact hd⟩
  rw [hin]
  obtain ⟨u, τ₀, h0, h1, hu, haw, hx⟩ := hx
  have hg : gst ≤ τ - E.ΔAC := by
    have h2 : gst ≤ healFrom K rho .final i gst := (le_max_left gst 0).trans
      (le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) hΔ.le))
    linarith
  have hd : max (τ - E.ΔAC) gst + E.ΔAC - 1 = τ - 1 := by rw [max_eq_left hg]; linarith
  have hcu : E.ΔAC ≤ delays rho K.params.catchUp :=
    le_mul_of_one_le_left hΔ.le (by exact_mod_cast hc)
  have hτ1 : τ - 1 ≤ rho.horizon := by linarith
  have held := hs.txs u x τ₀ h0 hu haw hx (rho.key k) (τ - E.ΔAC) (by linarith)
    (by change _ + E.ΔAC - 1 ≤ _; rw [hd]; exact hτ1)
    (by change _ + E.ΔAC - 1 ≤ _; rw [hd]; exact hτ1)
    (fun hf => hr.1 (rho.faultyAt_mono (by
      change max _ _ + E.ΔAC - 1 ≤ τ
      rw [hd]; linarith) hf))
    (by
      change rho.point.AwakeOnClosed _ _ (_ + E.ΔAC - 1)
      rw [hd]
      exact fun w h2 h3 => hr.2 w (max_le (by linarith) (by linarith)) (by linarith))
  change CommLog.TxHeld rho.log _ x (_ + E.ΔAC - 1) at held
  rw [hd] at held
  exact rho.txHeld_mem_mempool held (by linarith)

/-- **Finality is fresh**, if leaders' blocks become final. `requested` says what else the library's
`HealthyRows` need. -/
theorem healthyRows {ℓ : K.Idx → Nat} (T : TraceLink N rho hn tr H U cut) (hv : rho.ExecutionValid)
    (counts : N.P.fg.quorum = M.quorum N.P.fg) (hl : 1 ≤ K.params.latency .final i)
    (hheal : readyFrom K rho gst ≤ healFrom K rho .final i gst)
    (grows : HealthyService K rho gst → FaultsBelow K M N rho →
      LedOn L K rho .final i (readyFrom K rho gst) rho.horizon →
        ∃ led, LeadersFinal K N rho i gst led)
    (requested : HealthyService K rho gst → FaultsBelow K M N rho →
      LedOn L K rho .final i (readyFrom K rho gst) rho.horizon →
      rho.log.EagerFrom rho.point 0 → rho.TicksServed → rho.Causal →
      (∀ v t, E.awake v t = true) →
        ∀ x t t', rho.point.SubmittedToSome x t →
          (Valset.Request.decode (Fintype.card V) x).isSome →
          max t (healFrom K rho .final i gst) + E.ΔAC + delays rho (ℓ i) ≤ t' → t' ≤ rho.horizon →
          rho.faultyAt t' = ∅ → ∀ v,
            x ∈ requests (finalChain (nodeAt N rho v ((reads rho).endCut t')))) :
    HealthyRows L K M N ℓ rho i gst where
  requested := requested
  fresh service bound led :=
    let ⟨_, h⟩ := grows service bound led
    ⟨_, _, by omega, by omega,
      T.freshFinal_of_windows hv counts hl hheal service h.chained h.windows⟩
end

variable {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub} {n : Nat}

/-- **Finalized requests take effect**, in the words of the certified statement. `HeadFacts` is
about one node: its head extends what it has finalized, and it finalizes no block before the slot of
the block. -/
theorem takeEffect {ℓ : K.Idx → Nat} (hn : 1 ≤ (pubOf E).n)
    (facts : FinalFacts K M (N (pubOf E) hn) rho) (heads : HeadFacts M (N (pubOf E) hn) rho)
    (hM : M.HandsOver) (one : 1 ≤ n) (settles : M.Settles n) (hc : 1 ≤ K.params.catchUp)
    {i : K.Idx} {gst : Time} (rows : HealthyRows L K M (N (pubOf E) hn) ℓ rho i gst)
    (h : (Dynamic.regimes K (views M N)).healthy rho gst)
    (led : LedOn L K rho .final i (readyFrom K rho gst) rho.horizon) :
    ∀ u k v j, Dynamic.HonestCut rho u k → j ≤ rho.events.length →
      rho.point.Ready (delays rho K.params.catchUp) v (rho.cutTime j) →
      max (rho.cutTime k) (healFrom K rho .final i gst) + delays rho (lag n K i) +
        delays rho K.params.catchUp ≤ rho.cutTime j →
      Dynamic.NextSets (views M N (pubOf E)) (Dynamic.stateAt rho v j) fun H =>
        (views M N (pubOf E)).requests (Dynamic.stateAt rho u k) <+: H := by
  intro u k v j hu hj hr ht
  rw [views_eq hn]
  have h := (regimes_healthy hn).1 h
  obtain ⟨_, _, hD, hR, row⟩ := rows.fresh h.1 (h.2 hn) led
  exact (fun e => nextSets_view e.1 e.2) (effective_of_freshFinal one hM settles hc hD hR row facts
    (h.2 hn) heads hu hj hr ht)

/-- **Requests become final and take effect**, for a protocol whose requests become final by the
final latency. -/
theorem requestsRun (hn : 1 ≤ (pubOf E).n) (facts : FinalFacts K M (N (pubOf E) hn) rho)
    (heads : HeadFacts M (N (pubOf E) hn) rho) (hM : M.HandsOver) (one : 1 ≤ n)
    (settles : M.Settles n) (hc : 1 ≤ K.params.catchUp)
    (requested : ∀ i gst, HealthyService K rho gst → FaultsBelow K M (N (pubOf E) hn) rho →
      LedOn L K rho .final i (readyFrom K rho gst) rho.horizon →
        Requested K (N (pubOf E) hn) rho i gst)
    (rows : ∀ i gst, HealthyRows L K M (N (pubOf E) hn) (K.params.latency .final) rho i gst) :
    Dynamic.RequestsRun L K (views M N) (lag n K) rho where
  finalized i gst h led := by
    rw [views_eq hn]
    have h := (regimes_healthy hn).1 h
    exact requested_iff.1 (requested i gst h.1 (h.2 hn) led)
  effective i gst h led := takeEffect hn facts heads hM one settles hc (rows i gst) h led

end Consensus.Layers.Slots.Changing

set_option linter.style.whitespace false

/-- info: 'Consensus.Layers.Slots.Changing.healthyRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.Changing.healthyRows

/-- info: 'Consensus.Layers.Slots.Changing.requestsRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Consensus.Layers.Slots.Changing.requestsRun
end
