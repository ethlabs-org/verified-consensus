module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Split
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.MassExit
public import ConsensusLean.Proofs.RegimesRealizable.Main
import ConsensusLean.Lemmas.Problem.Facts.Network
import ConsensusLean.Lemmas.Model.OneRun
import ConsensusLean.Lemmas.Tactic.Linarith

public section

/-! # Changes happen: a deposit and a mass exit

`changesOccur_of`: `ChangesOccur` holds at every host, for every policy that hands over and settles.
Two runs show it. Everybody is awake on both, and messages arrive at once (`Shape.AwakeRun`).

* **The deposit.** One validator proposes every block, and deposits one unit at time zero. Another
  turns faulty once the deposit is applied. This run gives `deposit`, `sleepy` and `outage`. In the
  outage no message is late.
* **The mass exit.** A third of the validators exit at time zero. They stay honest until their exits
  are applied everywhere, and then all turn faulty. This run gives `exit` and `beyond`.

What is used of the protocol: the facts about its node (`NodeFacts`), the healthy rows
(`HealthyRows`), and that its chains carry only submitted transactions on these runs. The rows are
proved for every valid run and do not use the examples, so nothing here is circular. In the final
theorem they are proved, not assumed. -/

namespace Consensus.Goldilocks.TableRule
open Model FG DynastyRule Shape

/-- A deposit of one unit by validator `o`. -/
def depositTx {n : Nat} (o : Fin n) : Tx := Nat.pair (o.val + 1) (Nat.pair 2 0)

theorem decode_depositTx {n : Nat} (o : Fin n) :
    Valset.Request.decode n (depositTx o) = some ⟨o, .deposit 1, 0⟩ := by
  have h : 0 < o.val + 1 ∧ o.val + 1 - 1 < n := ⟨by omega, by omega⟩
  simp only [Valset.Request.decode, depositTx, Nat.unpair_pair, h, and_self, ↓reduceDIte]
  rfl

/-- **A table that holds only this deposit**, however often, applies it once. -/
theorem weightsOf_deposit {n : Nat} {p : Fin n} (H : List Tx) (h : ∀ x ∈ H, x = depositTx p)
    (o : Fin n) : Valset.weightsOf n H o = if o = p ∧ H ≠ [] then 2 else 1 := by
  let st := fun H : List Tx => H.foldl (fun s x => match Valset.Request.decode n x with
    | some q => Valset.applyRequest s q
    | none => s) (Valset.genesis n, [])
  have key : H ≠ [] → st H = (Function.update (Valset.genesis n) p 2, [(p, 0)]) := by
    induction H using List.reverseRecOn with
    | nil => exact fun h => absurd rfl h
    | append_singleton H x ih =>
      intro _
      obtain rfl := h x (by simp)
      have e : st (H ++ [depositTx p]) = Valset.applyRequest (st H) ⟨p, .deposit 1, 0⟩ := by
        simp only [st, List.foldl_append, List.foldl_cons, List.foldl_nil, decode_depositTx]
      rw [e]
      by_cases hH : H = []
      · subst hH; rfl
      · rw [ih (fun y hy => h y (List.mem_append_left _ hy)) hH]
        unfold Valset.applyRequest
        rw [ite_eq_left (by simp)]
  by_cases hH : H = []
  · subst hH; simp; rfl
  · change (st H).1 o = _
    rw [key hH]
    by_cases ho : o = p
    · subst ho; simp [hH]
    · simp [ho, Valset.genesis]

section Run
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]
  {E : Env V} {L : Leaders F} {K : Advert} {M : Mechanism} {r : Nat} {N : Host F (pubOf E)}
  {rho : Run F E} {ℓ : K.Idx → Nat}

theorem service_of_awake {X : Finset V} {κ : Time} (R : AwakeRun L K rho X κ)
    (hΔ : 1 < E.ΔAC) : HealthyService K rho 0 :=
  ⟨R.eager.psync le_rfl hΔ, fun v t _ _ _ => R.awake v t, R.eager.slowWithin le_rfl hΔ,
    R.committee _ _⟩

private theorem noFaultyQuorum_of_below (hβ : K.params.β = 1 / 3)
    (h : FaultsBelow K M N rho) : NoFaultyQuorum M N rho := by
  intro v i c b hf
  rcases h0 : tablesOf M N c with _ | ⟨H, Ts⟩
  · exact Or.inl rfl
  refine Or.inr ⟨H, List.mem_cons_self, Or.inr ?_⟩
  obtain ⟨h1, h2⟩ := h v i c b hf H (h0 ▸ List.mem_cons_self)
  rw [hβ] at h2
  have h3 : 3 * (weightIn rho H (rho.faultyAt (rho.cutTime (i + 1))) : ℚ) <
    weightIn rho H Finset.univ := by linarith
  have : 3 * weightIn rho H (rho.faultyAt (rho.cutTime (i + 1))) < weightIn rho H Finset.univ := by
    exact_mod_cast h3
  omega

/-- Finality goes on: a node that is honest long enough after `t` has finalized a block of slot
time `t` or later. -/
private theorem fresh_block (awake : ∀ v t, E.awake v t = true) {i : K.Idx}
    (rows : HealthyRows L K M N ℓ rho i 0) (service : HealthyService K rho 0)
    (bound : FaultsBelow K M N rho)
    (led : LedOn L K rho .final i (readyFrom K rho 0) rho.horizon) {t : Time}
    (ht : healFrom K rho .final i 0 ≤ t) (h0 : 0 < t) {v : V} {j : Nat} (hv : HonestCut rho v j)
    (hj : t + delays rho (4 * (K.params.latency .final i + 1)) ≤ rho.cutTime j) :
    ∃ c b, c ++ [b] <+: finalChain (nodeAt N rho v j) ∧ t ≤ N.P.slotTime b.slot := by
  obtain ⟨D, R, -, hR, row⟩ := rows.fresh service bound led
  have hle : delays rho (D + R) ≤ delays rho (4 * (K.params.latency .final i + 1)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hR) E.ΔAC_pos.le
  obtain ⟨a, Z, p, q, hp, -, -, -, -, hs, -⟩ := freshFinal_iff.1 row v j t hv.1
    ⟨hv.2, fun _ _ _ => awake _ _⟩ ht (by linarith)
  unfold slotOf at hs
  cases hfd : (a ++ [Z]).reverse.find? fun B => B.root = q.1.F with
  | none =>
    rw [hfd] at hs
    change t ≤ N.P.slotTime 0 at hs
    rw [N.P.slotTime_zero] at hs
    exact absurd hs (not_le.2 h0)
  | some B =>
    rw [hfd] at hs
    obtain ⟨c, d, e⟩ := List.append_of_mem (List.mem_reverse.1 (List.mem_of_find?_eq_some hfd))
    refine ⟨c, B, List.IsPrefix.trans ⟨d, ?_⟩ hp, hs⟩
    exact (List.append_assoc c [B] d).trans e.symm

omit [DecidableEq V] in
/-- By `appliedBy` the run has healed. -/
theorem healed_by (rho : Run F E) (i : K.Idx) : healFrom K rho .final i 0 ≤
    appliedBy r K ℓ E i := by
  have nn : ∀ n, 0 ≤ delays rho n := fun n => mul_nonneg (Int.natCast_nonneg n) E.ΔAC_pos.le
  have h1 := nn (ℓ i)
  have h2 := nn (settleBy r K i 0)
  have h3 := nn K.params.catchUp
  have h4 := E.ΔAC_pos
  rw [appliedBy_eq rho]
  linarith

/-- **What a node has finalized at `t` is continued**: four final latencies later it has accepted a
block right after it. -/
theorem next_accepted (awake : ∀ v t, E.awake v t = true) {i : K.Idx}
    (rows : HealthyRows L K M N ℓ rho i 0) (facts : NodeFacts K M N rho) (hv : rho.ExecutionValid)
    (service : HealthyService K rho 0) (bound : FaultsBelow K M N rho)
    (led : LedOn L K rho .final i (readyFrom K rho 0) rho.horizon) {t : Time}
    (ht : healFrom K rho .final i 0 ≤ t) (h0 : 0 ≤ t) {v : V} {j l : Nat} (hj : HonestCut rho v j)
    (hl : HonestCut rho v l) (hjt : rho.cutTime j ≤ t)
    (hlt : t + 1 + delays rho (4 * (K.params.latency .final i + 1)) ≤ rho.cutTime l) :
    ∃ b, Accepted (nodeAt N rho v l) (finalChain (nodeAt N rho v j) ++ [b]) := by
  have hW : 0 ≤ delays rho (4 * (K.params.latency .final i + 1)) :=
    mul_nonneg (Int.natCast_nonneg _) E.ΔAC_pos.le
  obtain ⟨c, b, hp, hb⟩ := fresh_block awake rows service bound led
    (t := t + 1) (by linarith) (by linarith) hl hlt
  have hjl : j ≤ l := by
    by_contra h
    have : rho.cutTime l ≤ rho.cutTime j :=
      ((sysOf_laws O F V).trace ⟨E, rho⟩ hv).cutTime_mono l j (not_le.1 h).le hj.1
    linarith
  obtain ⟨d, hd⟩ := facts.grows v j l hjl hl
  have hbl : b ∈ finalChain (nodeAt N rho v l) := hp.subset (by simp)
  have hbj : b ∉ finalChain (nodeAt N rho v j) := fun h => by
    have := facts.head.slots v j hj b h
    linarith
  obtain ⟨b', d', rfl⟩ : ∃ b' d', d = b' :: d' := by
    cases d with
    | nil => rw [← hd, List.append_nil] at hbl; exact absurd hbl hbj
    | cons b' d' => exact ⟨b', d', rfl⟩
  exact ⟨b', facts.prefixes v l _ b' hl ⟨d', by rw [← hd]; simp⟩⟩

/-- `TakesEffect` for a request `x` that `w` has finalized, from the tables of its head. -/
private theorem takesEffect_of {P : Valset.RequestKind → Prop} {i : K.Idx}
    (service : HealthyService K rho 0) (bound : FaultsBelow K M N rho)
    (led : LedOn L K rho .final i (readyFrom K rho 0) rho.horizon) {w : V} {k j : Nat}
    (hk : HonestCut rho w k) (hj : j ≤ rho.events.length)
    (hr : rho.point.Ready (delays rho K.params.catchUp) w (rho.cutTime j))
    (ht : takesEffect K M (settleBy r K) N rho i 0 w k ≤ rho.cutTime j)
    (head : tablesOf M N (headAt N rho w j) ≠ [] ∧
      ∀ H ∈ tablesOf M N (headAt N rho w j),
        requests (finalChain (nodeAt N rho w k)) <+: H) {x : Tx}
    (hx : x ∈ requests (finalChain (nodeAt N rho w k))) {o : Valset.Request (Fintype.card V)}
    (hd : Valset.Request.decode (Fintype.card V) x = some o) (hP : P o.kind)
    (fresh : ∀ y ∈ requests (finalChain (nodeAt N rho w k)), ∀ p,
      Valset.Request.decode (Fintype.card V) y = some p →
        (p.owner, p.nonce) = (o.owner, o.nonce) → y = x)
    (pos : ∀ pre, (∀ y ∈ pre, y ∈ requests (finalChain (nodeAt N rho w k))) → x ∉ pre →
      0 < Valset.weightsOf (Fintype.card V) pre o.owner)
    (same : ∀ H ∈ tablesOf M N (headAt N rho w j), ∀ H' : List Tx, H' <+: H → x ∈ H' →
      Valset.weightsOf (Fintype.card V) H o.owner = Valset.weightsOf (Fintype.card V) H' o.owner) :
    TakesEffect L K M (settleBy r K) N rho P := by
  obtain ⟨pre, post, e, hpre⟩ := List.eq_append_cons_of_mem hx
  have sub : ∀ y ∈ pre, y ∈ requests (finalChain (nodeAt N rho w k)) := fun y hy => by
    rw [e]; exact List.mem_append_left _ hy
  refine ⟨i, 0, w, k, w, j, pre, x, post, o, service, bound, led, hk, e, hd, hP,
    fun y hy p hp h => hpre (fresh y (sub y hy) p hp h ▸ hy), pos pre sub hpre, hj, hr, ht, head.1,
    fun H hH => ?_⟩
  have h : pre ++ [x] <+: H := List.IsPrefix.trans ⟨post, by rw [e]; simp⟩ (head.2 H hH)
  exact ⟨h, same H hH _ h (by simp)⟩

end Run

section Occur
variable {O : OutputSchema} {F : ProtocolFamily O} {V : Type} [Fintype V] [DecidableEq V]

/-- What the examples use of a protocol on the runs of one environment. -/
structure ExampleFacts (L : Leaders F) (K : Advert) (M : Mechanism) {E : Env V}
    (N : Host F (pubOf E)) (ℓ : K.Idx → Nat) : Prop where
  node : ∀ rho : Run F E, rho.ExecutionValid → ¬ rho.HashCollision → NodeFacts K M N rho
  rows : ∀ rho : Run F E, rho.ExecutionValid → ¬ rho.HashCollision → ∀ i,
    HealthyRows L K M N ℓ rho i 0
  /-- A run exists for every group size below half of the validators. -/
  runs : ∀ m, 2 * m < Fintype.card V → ∃ (key : Fin (Fintype.card V) ≃ V) (q : V) (X : Finset V),
    X.card = m ∧ q ∉ X ∧ ∀ (κ H : Time) (submit : V → Time → List Tx), 0 ≤ H →
      ∃ rho : Run F E, AwakeRun L K rho X κ ∧ rho.key = key ∧ rho.horizon = H ∧
        rho.submit = submit
  /-- Accepted chains carry only transactions submitted by then, if nothing arrives but what
  validators release and submit. -/
  sent : ∀ rho : Run F E, rho.ExecutionValid → rho.Causal →
    rho.relay = eagerRelay E rho.faultyAt rho.submit → ∀ v i c, HonestCut rho v i →
      Accepted (nodeAt N rho v i) c → ∀ x ∈ txs c, ∃ w t, t ≤ rho.cutTime i ∧ x ∈ rho.submit w t

variable {L : Leaders F} {K : Advert} {M : Mechanism} {r : Nat} {E : Env V} {N : Host F (pubOf E)}
  {ℓ : K.Idx → Nat}

/-- The numbers that the examples need. -/
private structure Numbers (K : Advert) (E : Env V) : Prop where
  catchUp : 1 ≤ K.params.catchUp
  β : K.params.β = 1 / 3
  βK : 0 < K.params.βK
  budget : 1 ≤ K.params.budget
  Δ : 1 < E.ΔAC
  size : 5 ≤ Fintype.card V

theorem mem_txs_of_requests {n : Nat} {c : List (FGBlock n)} {x : Tx}
    (h : x ∈ requests c) : x ∈ txs c := (List.mem_filter.1 h).1

/-- The requests of a node's head were submitted by then. -/
theorem head_sent (A : ExampleFacts L K M N ℓ) {rho : Run F E} {X : Finset V} {κ : Time}
    (R : AwakeRun L K rho X κ) {v : V} {j : Nat} (h : HonestCut rho v j) :
    ∀ x ∈ requests (headAt N rho v j), ∃ w t, t ≤ rho.cutTime j ∧ x ∈ rho.submit w t := by
  intro x hx
  rcases (A.node rho R.valid R.clean).heads v j h with e | ha
  · rw [e] at hx; cases hx
  · exact A.sent rho R.valid R.causal R.relay v j _ h ha x (mem_txs_of_requests hx)

/-- The requests of what a node has finalized were submitted by then. -/
theorem final_sent (A : ExampleFacts L K M N ℓ) {rho : Run F E} {X : Finset V} {κ : Time}
    (R : AwakeRun L K rho X κ) {v : V} {j : Nat} (h : HonestCut rho v j) :
    ∀ x ∈ requests (finalChain (nodeAt N rho v j)), ∃ w t, t ≤ rho.cutTime j ∧
      x ∈ rho.submit w t := by
  intro x hx
  obtain ⟨d, e⟩ := (A.node rho R.valid R.clean).head.extends_ v j h
  exact head_sent A R h x (e ▸ requests_append hx)

/-- **The deposit run.** -/
private theorem deposit_run (one : 1 ≤ r) (hM : M.HandsOver) (settles : M.Settles r)
    (A : ExampleFacts L K M N ℓ) (B : Numbers K E) (i : K.Idx) :
    ∃ rho : Run F E, rho.ExecutionValid ∧ ¬ rho.HashCollision ∧
      TakesEffect L K M (settleBy r K) N rho (fun k => ∃ a, 0 < a ∧ k = .deposit a) ∧
      Sleepy K rho ∧ NoFaultyQuorum M N rho ∧ TablesUsed M N rho rho.horizon ∧
      ∃ T b₀ b₁, Outage K rho T b₀ b₁ ∧ TablesUsed M N rho T := by
  have hsize := B.size
  obtain ⟨key, q, X, hXm, hq, run⟩ := A.runs 1 (by omega)
  have hΔ := E.ΔAC_pos
  set T₀ := appliedBy r K ℓ E i with hT₀
  have h0 : 0 ≤ T₀ := appliedBy_nonneg i
  have nn : ∀ n : Nat, 0 ≤ (n : Time) * E.ΔAC := fun n => mul_nonneg (Int.natCast_nonneg n) hΔ.le
  set T := T₀ + 1 + ((4 * (K.params.latency .final i + 1) : Nat) : Time) * E.ΔAC with hT
  have hTT := nn (4 * (K.params.latency .final i + 1))
  set H := T + (K.params.lag : Time) * E.ΔAC + E.ΔAC + (K.params.recovery : Time) * E.ΔAC with hH
  have hlag := nn K.params.lag
  have hrec := nn K.params.recovery
  have hTH : T ≤ H := by linarith
  let x : Tx := depositTx (key.symm q)
  obtain ⟨rho, R, hkey, hhor, hsub⟩ := run (T₀ + 1) H (fun v t => if v = q ∧ t = 0 then [x] else [])
    (by linarith)
  have hown : rho.ownKey q = key.symm q := congrArg (fun k => k.symm q) hkey
  have facts := A.node rho R.valid R.clean
  have rows := A.rows rho R.valid R.clean i
  have onlyx : ∀ w t, ∀ y ∈ rho.submit w t, y = x := by
    intro w t y hy
    rw [hsub] at hy
    dsimp only at hy
    split_ifs at hy
    · exact List.mem_singleton.1 hy
    · cases hy
  have hX : ∀ t, rho.faultyAt t ⊆ X := fun t => by
    rw [R.faulty]; split_ifs
    · exact Finset.Subset.refl _
    · exact Finset.empty_subset _
  have honest : ∀ t, q ∉ rho.faultyAt t := fun t h => hq (hX t h)
  -- the deposit leaves every weight at least one, and the faulty validator at one
  have bound : FaultsBelow K M N rho := by
    intro v k c b hf H hH
    have hall : ∀ y ∈ H, y = x := fun y hy => by
      obtain ⟨w, t, -, h⟩ := A.sent rho R.valid R.causal R.relay v (k + 1) _ hf.1 hf.2.1 y
        (mem_txs_of_requests (requests_append (mem_requests_of_table hH hy)))
      exact onlyx w t y h
    have hw : ∀ u, Valset.weightsOf (Fintype.card V) H (rho.ownKey u) =
        if rho.ownKey u = key.symm q ∧ H ≠ [] then 2 else 1 := fun u =>
      weightsOf_deposit H hall _
    have total : Fintype.card V ≤ weightIn rho H Finset.univ := by
      unfold weightIn mass
      refine (Finset.card_eq_sum_ones (Finset.univ : Finset V)).le.trans
        (Finset.sum_le_sum fun u _ => ?_)
      refine le_trans ?_ (hw u).ge
      split_ifs <;> omega
    have small : weightIn rho H (rho.faultyAt (rho.cutTime (k + 1))) ≤ 1 := by
      have : weightIn rho H (rho.faultyAt (rho.cutTime (k + 1))) =
          (rho.faultyAt (rho.cutTime (k + 1))).card := by
        unfold weightIn mass
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun u hu => (hw u).trans (ite_eq_right fun h => ?_)
        have e : u = q := rho.key.symm.injective (h.1.trans hown.symm)
        exact honest _ (e ▸ hu)
      rw [this, ← hXm]
      exact Finset.card_le_card (hX _)
    refine ⟨by omega, ?_⟩
    rw [B.β]
    have h1 : (weightIn rho H (rho.faultyAt (rho.cutTime (k + 1))) : ℚ) ≤ 1 := by
      exact_mod_cast small
    have h2 : (5 : ℚ) ≤ weightIn rho H Finset.univ := by exact_mod_cast B.size.trans total
    linarith
  have service := service_of_awake R B.Δ
  have led := R.led i (readyFrom K rho 0) rho.horizon
  have hT₀H : T₀ ≤ rho.horizon := by rw [hhor]; linarith
  have hTr : T ≤ rho.horizon := by rw [hhor]; exact hTH
  obtain
    ⟨k, hk, hkt, hreq, happ⟩ := applied one hM settles B.catchUp R.awake rows facts service bound
      led R.eager R.served R.causal hT₀H (by rw [R.faulty, ite_eq_right (by linarith)]) q
  obtain ⟨j, hj, hjt⟩ := cut_at R.valid h0 hT₀H (honest _) (R.awake q _)
  have hqj : HonestCut rho q j := ⟨hj, honest _⟩
  have hsome : (Valset.Request.decode (Fintype.card V) x).isSome := by
    rw [decode_depositTx]; rfl
  have hxk := hreq x ⟨q, 0, le_rfl, le_rfl, honest 0, R.awake q 0, by
    change x ∈ rho.submit q 0
    rw [hsub]; simp⟩ hsome
  have effect : TakesEffect L K M (settleBy r K) N rho
      (fun k => ∃ a, 0 < a ∧ k = .deposit a) := by
    have hall : ∀ H ∈ tablesOf M N (headAt N rho q j), ∀ y ∈ H, y = x := fun H hH y hy => by
      obtain ⟨w, t, -, h⟩ := head_sent A R hqj y (mem_requests_of_table hH hy)
      exact onlyx w t y h
    refine takesEffect_of service bound led hk hj ⟨honest _, fun _ _ _ => R.awake _ _⟩
      (hkt.trans hjt.ge) (happ q j hqj hjt.ge _ (facts.head.extends_ q j hqj)
        (facts.head.accepted q j hqj)) hxk (decode_depositTx _) ⟨1, Nat.one_pos, rfl⟩
      (fun y hy _ _ _ => ?_) (fun pre hpre hx => ?_) fun H hH H' hp hx => ?_
    · obtain ⟨w, t, -, h⟩ := final_sent A R hk y hy
      exact onlyx w t y h
    · rw [weightsOf_deposit pre (p := key.symm q) fun y hy => ?_]
      · split_ifs <;> omega
      · obtain ⟨w, t, -, h⟩ := final_sent A R hk y (hpre y hy)
        exact onlyx w t y h
    · rw [weightsOf_deposit H (hall H hH),
        weightsOf_deposit H' fun y hy => hall H hH y (hp.subset hy)]
      have h1 : H' ≠ [] := List.ne_nil_of_mem hx
      have h2 : H ≠ [] := List.ne_nil_of_mem (hp.subset hx)
      simp [h1, h2]
  -- a block finalized later is tested with the changed tables
  have used : TablesUsed M N rho T := by
    obtain ⟨l, hl, hlt⟩ := cut_at R.valid (by linarith) hTr (honest _) (R.awake q _)
    have hql : HonestCut rho q l := ⟨hl, honest _⟩
    obtain ⟨b', hac⟩ := next_accepted R.awake rows facts R.valid service bound led
      (healed_by rho i) h0 hqj
      hql hjt.le (hlt.ge.trans' (by rw [hT]; rfl))
    obtain ⟨hne, htab⟩ := happ q j hqj hjt.ge _ List.prefix_rfl
      (facts.final.accepted q j hqj)
    refine ⟨q, l, _, b', hql, hlt.le, hac, hne, fun H hH he => ?_⟩
    have hall : ∀ y ∈ H, y = x := fun y hy => by
      obtain ⟨w, t, -, h⟩ := final_sent A R hqj y (mem_requests_of_table hH hy)
      exact onlyx w t y h
    have h1 := weightsOf_deposit H hall (key.symm q)
    rw [he, ite_eq_left ⟨rfl, List.ne_nil_of_mem ((htab H hH).subset hxk)⟩] at h1
    exact absurd h1 (by change ¬ (1 : Nat) = 2; decide)
  refine ⟨rho, R.valid, R.clean, effect, R.sleepy, noFaultyQuorum_of_below B.β bound, ?_, T,
    T + (K.params.lag : Time) * E.ΔAC, T + (K.params.lag : Time) * E.ΔAC + E.ΔAC,
    R.outage _ _ _ ⟨by linarith, le_rfl, by linarith, ?_⟩, used⟩
  · obtain ⟨v, l, c, b, h1, h2, h3⟩ := used
    exact ⟨v, l, c, b, h1, h2.trans hTr, h3⟩
  · have : (1 : Time) * E.ΔAC ≤ (K.params.budget : Time) * E.ΔAC :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast B.budget) hΔ.le
    linarith

/-- **The mass exit.** -/
private theorem exit_run (one : 1 ≤ r) (hM : M.HandsOver) (settles : M.Settles r)
    (A : ExampleFacts L K M N ℓ) (B : Numbers K E) (i : K.Idx) :
    ∃ (rho : Run F E) (v : V) (j : Nat), rho.ExecutionValid ∧ ¬ rho.HashCollision ∧
      TakesEffect L K M (settleBy r K) N rho (· = .exit) ∧ HealthyService K rho 0 ∧
      FaultsBelow K M N rho ∧ LedOn L K rho .final i (readyFrom K rho 0) rho.horizon ∧
      (∃ c b, FirstAccepts N rho v j c b) ∧ healFrom K rho .final i 0 ≤ rho.cutTime (j + 1) ∧
      K.params.β * Fintype.card V ≤ ((rho.faultyAt (rho.cutTime (j + 1))).card : ℚ) := by
  have hsize := B.size
  obtain ⟨key, q, X, hXm, hq, run⟩ := A.runs ((Fintype.card V + 2) / 3) (by omega)
  have hΔ := E.ΔAC_pos
  set T₀ := appliedBy r K ℓ E i with hT₀
  have h0 : 0 ≤ T₀ := appliedBy_nonneg i
  have nn : ∀ n : Nat, 0 ≤ (n : Time) * E.ΔAC := fun n => mul_nonneg (Int.natCast_nonneg n) hΔ.le
  set T := T₀ + 1 + ((4 * (K.params.latency .final i + 1) : Nat) : Time) * E.ΔAC with hT
  have hTT := nn (4 * (K.params.latency .final i + 1))
  obtain ⟨rho, R, hkey, hhor, hsub⟩ := run (T₀ + 1) T
    (fun v t => if v = q ∧ t = 0 then X.toList.map fun u => exitTx (key.symm u) else [])
    (by linarith)
  have hown : ∀ u, rho.ownKey u = key.symm u := fun u => congrArg (fun k => k.symm u) hkey
  have facts := A.node rho R.valid R.clean
  have rows := A.rows rho R.valid R.clean i
  have onlyx : ∀ w t, ∀ y ∈ rho.submit w t, ∃ u ∈ X, y = exitTx (rho.ownKey u) := by
    intro w t y hy
    rw [hsub] at hy
    dsimp only at hy
    split_ifs at hy
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hy
      exact ⟨u, Finset.mem_toList.1 hu, by rw [hown]⟩
    · cases hy
  have honest : ∀ t, q ∉ rho.faultyAt t := fun t h => by
    rw [R.faulty] at h
    split_ifs at h
    · exact hq h
    · cases h
  have submitted : ∀ u ∈ X, rho.point.SubmittedToSome (exitTx (rho.ownKey u)) 0 := fun u hu =>
    ⟨q, 0, le_rfl, le_rfl, honest 0, R.awake q 0, by
      change _ ∈ rho.submit q 0
      rw [hsub, hown]
      simp only [and_self, ↓reduceIte]
      exact List.mem_map.2 ⟨u, Finset.mem_toList.2 hu, rfl⟩⟩
  have hTh : T ≤ rho.horizon := hhor.ge
  have hκh : T₀ + 1 ≤ rho.horizon := by linarith
  have bound : FaultsBelow K M N rho :=
    faultsBelow_of_massExit one hM settles (X := X) B.catchUp
      (by rw [B.β]; norm_num) B.βK R.valid R.clean R.awake
      (fun r h1 h2 => A.rows r h1 h2 i) A.node R.eager R.served R.causal B.Δ
      (fun h => hq (by rw [h]; exact Finset.mem_univ q)) R.faulty (Int.lt_add_one_iff.2 le_rfl) hκh
      (R.led_until _ i _ _) submitted fun v k c hk hc y hy => by
        obtain ⟨w, t, -, h⟩ := A.sent rho R.valid R.causal R.relay v k c hk hc y
          (mem_txs_of_requests hy)
        exact onlyx w t y h
  have service := service_of_awake R B.Δ
  have led := R.led i (readyFrom K rho 0) rho.horizon
  have hT₀H : T₀ ≤ rho.horizon := by linarith
  obtain
    ⟨k, hk, hkt, hreq, happ⟩ := applied one hM settles B.catchUp R.awake rows facts service bound
      led R.eager R.served R.causal hT₀H (by rw [R.faulty, ite_eq_right (by linarith)]) q
  obtain ⟨j, hj, hjt⟩ := cut_at R.valid h0 hT₀H (honest _) (R.awake q _)
  have hqj : HonestCut rho q j := ⟨hj, honest _⟩
  obtain ⟨u, hu⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
  have effect : TakesEffect L K M (settleBy r K) N rho (· = .exit) := by
    have hall : ∀ H ∈ tablesOf M N (headAt N rho q j), ∀ y ∈ H, ∃ o, y = exitTx o :=
      fun H hH y hy => by
        obtain ⟨w, t, -, h⟩ := head_sent A R hqj y (mem_requests_of_table hH hy)
        obtain ⟨u, -, e⟩ := onlyx w t y h
        exact ⟨_, e⟩
    have hfin : ∀ y ∈ requests (finalChain (nodeAt N rho q k)), ∃ o, y = exitTx o :=
      fun y hy => by
        obtain ⟨w, t, -, h⟩ := final_sent A R hk y hy
        obtain ⟨u, -, e⟩ := onlyx w t y h
        exact ⟨_, e⟩
    refine takesEffect_of service bound led hk hj ⟨honest _, fun _ _ _ => R.awake _ _⟩
      (hkt.trans hjt.ge) (happ q j hqj hjt.ge _ (facts.head.extends_ q j hqj)
        (facts.head.accepted q j hqj))
      (hreq _ (submitted u hu) (by rw [decode_exitTx]; rfl)) (decode_exitTx _) rfl
      (fun y hy p hp he => ?_) (fun pre hpre hx => ?_) fun H hH H' hp hx => ?_
    · obtain ⟨o, rfl⟩ := hfin y hy
      rw [decode_exitTx] at hp
      cases hp
      exact congrArg exitTx (Prod.ext_iff.1 he).1
    · rw [weightsOf_exits pre fun y hy => hfin y (hpre y hy), ite_eq_right hx]
      exact Nat.one_pos
    · rw [weightsOf_exits H (hall H hH), weightsOf_exits H' fun y hy => hall H hH y (hp.subset hy),
        ite_eq_left hx, ite_eq_left (hp.subset hx)]
  have hheal : healFrom K rho .final i 0 ≤ T₀ := by
    have h1 := nn (ℓ i)
    have h2 := nn (settleBy r K i 0)
    have h3 := nn K.params.catchUp
    rw [hT₀, appliedBy_eq rho]
    unfold delays
    linarith
  -- a block proposed after the exited have turned faulty, and the first honest node to accept it
  obtain ⟨l, hl, hlt⟩ := cut_at R.valid (by linarith) hTh (honest _) (R.awake q _)
  have hql : HonestCut rho q l := ⟨hl, honest _⟩
  obtain ⟨c, b, hp, hb⟩ := fresh_block (N := N) R.awake rows service bound led
    (t := T₀ + 1) (by linarith) (by linarith) hql hlt.ge
  have some_ : ∃ n v, HonestCut rho v n ∧ Accepted (nodeAt N rho v n) (c ++ [b]) :=
    ⟨l, q, hql, facts.prefixes q l c b hql hp⟩
  classical
  obtain ⟨v, hv, hacc⟩ := Nat.find_spec some_
  have hstart := hb.trans (facts.starts v _ c b hv hacc)
  obtain ⟨n, hn⟩ : ∃ n, Nat.find some_ = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    rw [h] at hstart
    change _ ≤ (0 : Time) at hstart
    linarith
  rw [hn] at hv hacc hstart
  refine ⟨rho, v, n, R.valid, R.clean, effect, service, bound, led, ⟨c, b, hv, hacc,
    fun w m hm hw ha => ?_⟩, by linarith, ?_⟩
  · exact Nat.find_min some_ (by omega) ⟨w, hw, ha⟩
  · rw [R.faulty, ite_eq_left hstart, hXm, B.β]
    have : Fintype.card V ≤ 3 * ((Fintype.card V + 2) / 3) := by omega
    have : (Fintype.card V : ℚ) ≤ 3 * (((Fintype.card V + 2) / 3 : Nat) : ℚ) := by
      exact_mod_cast this
    linarith

end Occur

/-- **Changes happen**, at every host with the facts of `ExampleFacts`, for five
validators or more. -/
theorem changesOccur_of {M : Mechanism} {r : Nat} (one : 1 ≤ r) (hM : M.HandsOver)
    (settles : M.Settles r) {O : OutputSchema} {F : ProtocolFamily O} {L : Leaders F} {K : Advert}
    {N : ∀ pub : Public, 1 ≤ pub.n → Host F pub} {V : Type} [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) (hc : 1 ≤ K.params.catchUp) (hb : 1 ≤ K.params.budget)
    (hK : K.params.OptimalFaultTolerance) (h5 : 5 ≤ Fintype.card V)
    {ℓ : K.Idx → Nat} (A : ∀ E : Env V, (∀ v t, E.awake v t = true) → 1 < E.ΔAC →
      ExampleFacts L K M (N (pubOf E) hn) ℓ) : Split.ChangesOccur L K M (settleBy r K) N V hn := by
  obtain ⟨i⟩ := K.idx_nonempty
  let E : Env V := ⟨2, by norm_num, fun _ _ => true⟩
  have h12 : (1 : Time) < 2 := by decide
  have B : Numbers K E := ⟨hc, hK.β_eq, by rw [hK.βK_eq]; norm_num, hb, h12, h5⟩
  have A' := A E (fun _ _ => rfl) h12
  obtain ⟨rho, hv, hx, hd, hs, hq, hu, T, b₀, b₁, ho, hT⟩ := deposit_run one hM settles A' B i
  obtain ⟨rho', v, j, hv', hx', he, hh, hf, hl, hfa, hheal, hbig⟩ := exit_run one hM settles A' B i
  have c : Split.Clean rho := ⟨hv.toStructuralValid, hv.unforged, hx⟩
  have c' : Split.Clean rho' := ⟨hv'.toStructuralValid, hv'.unforged, hx'⟩
  exact ⟨⟨E, rho, c, hd⟩, ⟨E, rho', c', he⟩, ⟨E, rho, c, ⟨hs, fun _ => hq⟩, hu⟩,
    ⟨E, rho, T, b₀, b₁, c, ⟨ho, fun _ => hq⟩, hT⟩,
    ⟨E, rho', i, 0, v, j, c', ⟨hh, fun _ => hf⟩, hl, hfa, hheal, hbig⟩⟩

end Consensus.Goldilocks.TableRule
end
