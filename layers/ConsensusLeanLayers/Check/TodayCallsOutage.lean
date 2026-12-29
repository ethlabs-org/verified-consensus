module
public import ConsensusLeanLayers.Check.TodayCallsStart
import ConsensusLeanLayers.Check.All
import ConsensusLeanLayers.Check.TodayOutput

public section

/-! # An outage in a run that ends

Not part of the design and not measured.

`Claims` asks for few others in every slot. A run of an engine ends, and nothing is known of the
others in slots that it never reaches. So the run is cut off (`Run.cut`): after slot `N` nobody
votes and no vote arrives. This is again a run of the level if no block arrives later either
(`cut_runs`), and nothing changes up to slot `N`.

`outage_slot` says what holds in a slot after the outage for a block `C` that all voted for early
enough: every node is on one chain with it. -/

namespace Consensus.Layers.Chain

variable {V B : Type}

/-- What a node holds in slot `s` depends only on what it did in the slots before. -/
theorem Locks.held_congr (Λ : Locks V B) (v : V) {D D' : Diary V B} : ∀ s,
    (∀ i < s, D.notes i = D'.notes i ∧ D.used i = D'.used i ∧ (D.settles i ↔ D'.settles i)) →
      Λ.held v D s = Λ.held v D' s
  | 0, _ => rfl
  | s + 1, h => by
    classical
    have ih := Λ.held_congr v s fun i hi => h i (hi.trans s.lt_succ_self)
    obtain ⟨h1, h2, h3⟩ := h s s.lt_succ_self
    have e : (fun i (_ : i ≤ s) => D.notes i) = fun i _ => D'.notes i :=
      funext fun i => funext fun hi => (h i (Nat.lt_succ_of_le hi)).1
    have hn : Λ.next v D s (Λ.held v D s) = Λ.next v D' s (Λ.held v D' s) := by
      unfold next
      rw [ih, h2]
      simp only [h3]
    unfold held stored
    dsimp only
    rw [hn, e, h1]

open Classical in
/-- **The run without votes after slot `N`.** -/
@[expose] noncomputable def Run.cut (r : Run V B) (N : Nat) : Run V B :=
  { r with
    voters := fun s => {x ∈ r.voters s | s ≤ N}
    others := fun s => {x ∈ r.others s | s ≤ N}
    seen := fun v s d => {x ∈ r.seen v s d | s ≤ N}
    result := fun v s => if s ≤ N then r.result v s else none
    leaders := fun s => {x ∈ r.leaders s | s ≤ N} }

variable {r : Run V B} {N : Nat}

theorem cut_seen {v : V} {s d : Nat} (h : s ≤ N) : (r.cut N).seen v s d = r.seen v s d :=
  Set.ext fun _ => and_iff_left h

theorem cut_voters {s : Nat} (h : s ≤ N) : (r.cut N).voters s = r.voters s :=
  Set.ext fun _ => and_iff_left h

theorem cut_others {s : Nat} (h : s ≤ N) : (r.cut N).others s = r.others s :=
  Set.ext fun _ => and_iff_left h

theorem cut_result {v : V} {s : Nat} (h : s ≤ N) : (r.cut N).result v s = r.result v s :=
  ite_eq_left h

variable [PartialOrder B]

theorem cut_look {v : V} {s d t : Nat} (h : s ≤ N) : (r.cut N).look v s d t = r.look v s d t := by
  unfold Run.look
  rw [cut_seen h]
  rfl

theorem cut_view {b : Ballot V B} {v : V} {s : Nat} (h : s ≤ N) :
    (r.cut N).view b v s = r.view b v s := by
  have : (r.cut N).taken b v s = r.taken b v s := by
    unfold Run.taken
    rw [cut_seen h]
    rfl
  unfold Run.view
  rw [cut_look h, this]
  rfl

theorem cut_used {b : Ballot V B} {v : V} {s : Nat} (h : s ≤ N) :
    (r.cut N).used b v s = r.used b v s := by
  unfold Run.used
  rw [cut_view h]
  rfl

/-- Up to slot `N + 1` a node holds the same locks. -/
theorem cut_held (Λ : Locks V B) (b : Ballot V B) (v : V) {s : Nat} (h : s ≤ N + 1) :
    Λ.held v ((r.cut N).diary b v) s = Λ.held v (r.diary b v) s := by
  refine Λ.held_congr v s fun i hi => ⟨?_, cut_used (by omega), Iff.rfl⟩
  change (r.cut N).notes v i = r.notes v i
  unfold Run.notes
  rw [cut_look (by omega), cut_seen (by omega), cut_result (by omega)]

section Parts
variable {c : Count V B} {Λ : Locks V B} {b : Ballot V B}

theorem cut_onTime {s : Nat} (hs : r.OnTime c s) (h : s ≤ N) : (r.cut N).OnTime c s where
  arrive x hx v hv := by
    rw [cut_seen h]
    exact hs.arrive x hx.1 v hv
  blocks x hx := hs.blocks x hx.1
  majority := by
    rw [cut_voters h, cut_others h]
    exact hs.majority

theorem cut_good {s : Nat} (hs : r.Good c s) (h : s ≤ N) : (r.cut N).Good c s where
  toOnTime := cut_onTime hs.toOnTime h
  relay d h2 h5 v hv w hw he := by
    rw [cut_seen h, cut_seen h]
    exact hs.relay d h2 h5 v hv w hw he
  earlier i hi x hx := hs.earlier i hi x hx.1
  proposal x hx := hs.proposal x hx.1

theorem cut_confirms {v : V} {s : Nat} {C : B} (h : s ≤ N) :
    (r.cut N).Confirms (c.with Λ b) v s C ↔ r.Confirms (c.with Λ b) v s C := by
  unfold Run.Confirms Run.Outputs Count.with
  dsimp only
  rw [cut_result h, cut_held Λ b v (h.trans N.le_succ), cut_used h]
  rfl

variable [OrderBot B]

/-- **The run without these votes follows the rules**, if nobody finds a result without a vote. -/
theorem cut_follows (hr : r.Follows (c.with Λ b))
    (hn : ∀ v s, N < s → ∀ C, C ∉ c.finds v s ∅ ∅) : (r.cut N).Follows (c.with Λ b) where
  tree := hr.tree
  start v hv := hr.start v hv.1
  genuine v s d x X hx := by
    obtain ⟨h1, h2⟩ := hr.genuine v s d x X hx.1
    exact ⟨h1.imp (⟨·, hx.2⟩) (⟨·, hx.2⟩), fun h => h2 h.1⟩
  before := hr.before
  keeps s d' h6 v hv d hd := fun _ hx => ⟨hr.keeps s d' h6 v hv d hd hx.1, hx.2⟩
  stores := hr.stores
  roots := hr.roots
  climbs := hr.climbs
  joined s v hv := hr.joined s hv.1
  results s v hv C := by
    by_cases h : s ≤ N
    · rw [cut_look h, cut_seen h, cut_result h]
      exact hr.results s v hv C
    · have e : (r.cut N).seen v s 6 = ∅ := Set.eq_empty_iff_forall_notMem.2 fun _ hx => h hx.2
      have e' : ((r.cut N).look v s 2 (4 * s + 6)).resolved = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun _ hx => h hx.1.2
      rw [e, e']
      refine iff_of_false (hn v s (not_le.1 h) C) ?_
      rintro ⟨R, hR, -⟩
      exact Option.some_ne_none R (hR.symm.trans (ite_eq_right h))
  asleep s v hv := by
    change (if s ≤ N then _ else _) = _
    split
    · exact hr.asleep s v hv
    · rfl
  onParent := hr.onParent
  votes s v hv := by
    have h : s + 1 ≤ N := hv.2
    obtain ⟨H, h1, h2, h3⟩ := hr.votes s v hv.1
    refine ⟨H, ?_, h2, h3⟩
    unfold Run.Head Count.with at h1 ⊢
    dsimp only at h1 ⊢
    rwa [cut_view (by omega), cut_held Λ b v (by omega)]
  proposes s p Q hp := by
    have h : s + 1 ≤ N := hp.2
    obtain ⟨h1, h2, h3, H, h4, h5⟩ := hr.proposes s p Q hp.1
    refine ⟨h1, h2, by rw [cut_look (by omega)]; exact h3, H, ?_, h5⟩
    unfold Run.Head Count.with at h4 ⊢
    dsimp only at h4 ⊢
    rwa [cut_held Λ b p (by omega)]

end Parts

end Consensus.Layers.Chain

namespace Consensus.Layers.Today

open Chain Finality Framed

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat}
  {committee : Nat → Set V} {rank : B → Nat} {r : Run V B} {f : Record V B}
  {justified : B → Option (Nat × B)} {K : V → Nat → Known B}
  {enough : B → Set V → Prop}

omit [Finite V] in
/-- **The run without votes after slot `N` is a run of the level**, if no node gets a block after
slot `N` was counted. -/
theorem cut_runs (hr : BackedRuns k c committee rank r f justified K enough) {N : Nat}
    (hstop : ∀ v, ∀ t ≥ 4 * N + 6, r.has v t ⊆ r.has v (4 * N + 6)) :
    BackedRuns k c committee rank (r.cut N) f justified K enough where
  ranks := hr.ranks
  chain := by
    refine cut_follows hr.chain fun v s _ C => ?_
    rintro ⟨D, -, -, hD⟩
    have h : ∀ C : B, support (∅ : Votes V B) ∅ C = ∅ := fun C =>
      Set.eq_empty_iff_forall_notMem.2 fun _ ⟨⟨_, h, _⟩, _⟩ => h
    unfold Majority at hD
    dsimp only at hD
    rw [h, Set.ncard_empty] at hD
    exact absurd hD (Nat.not_lt_zero _)
  finality := hr.finality
  tied :=
    { hr.tied with
      signed := fun _ _ _ _ _ _ _ hu => hu.elim
      backed := fun v t b hb p hp => by
        have sign : ∀ t ≤ 4 * N + 6, b ∈ r.has v t → ∃ t' < t, ∃ w,
            (goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain).locked
              (r.cut N) w t' p.2 ∨ p.2 ≤ (K w t').root := fun t ht hb => by
          obtain ⟨t', h1, w, h2⟩ := hr.tied.backed v t b hb p hp
          refine ⟨t', h1, w, h2.imp_left fun ⟨h3, X, hX, h4⟩ => ⟨h3, X, ?_, h4⟩⟩
          change X ∈ Lock.block '' _
          rwa [cut_held _ _ w (by omega)]
        rcases Nat.le_total t (4 * N + 6) with ht | ht
        · exact sign t ht hb
        · obtain ⟨t', h1, h2⟩ := sign _ le_rfl (hstop v t ht hb)
          exact ⟨t', h1.trans_le ht, h2⟩ }

/-- **What holds in slot `j` of `C`** for every node, after an outage. -/
structure OutageSlot (P : Parts V B) (r : Run V B) (f : Record V B)
    (justified : B → Option (Nat × B)) (enough : B → Set V → Prop) (j : Nat) (C : B) : Prop where
  /-- All voters vote for it. -/
  all : (r.outcome P).AllVoteFor j C
  /-- No lock is against it. -/
  locks : ∀ u, ∀ t ≤ j, ∀ X ∈ P.holds r u t, OneChain C X
  /-- And no root. -/
  roots : ∀ v, ∀ t ≤ 4 * j + 6, OneChain C (P.root v t)
  /-- And no block on which enough votes decided. -/
  passed : ∀ v, ∀ t ≤ 4 * j + 6, ∀ b ∈ r.has v t, ∀ p, f.Decided justified enough b p →
    OneChain C p.2
  /-- Every node that counts the slot confirms it. -/
  counts : r.OnTime P.toCount j → ∀ v ∈ r.awake j, r.Confirms P v j C

/-- **A block that all voted for early enough survives an outage.** The others need to be few only
up to slot `N`, the last slot of the run. -/
theorem outage_slot (hr : BackedRuns k c committee rank r f justified K enough) {N : Nat}
    (hstop : ∀ v, ∀ t ≥ 4 * N + 6, r.has v t ⊆ r.has v (4 * N + 6))
    (few : ∀ s ≤ N, 2 * (r.others s).ncard < (committee s).ncard)
    (some : ∀ s, 0 < (committee s).ncard) :
    let P := goldilocks k c committee rank (fun v t => (K v t).limits f) r.domain
    ∀ {m e s : Nat} {C : B}, (r.outcome P).Outage k k m e → s + k + 1 ≤ m →
      (∀ i, s < i → i ≤ m → (r.outcome P).AllVoteFor i C) → ∀ j > s, j ≤ N → m ≤ N →
        (∀ i, e ≤ i → i < j → r.Good P.toCount i) →
          OutageSlot P r f justified enough j C := by
  intro P m e s C O hsm early j hj hjN hmN hg
  have hr' := cut_runs hr hstop
  have size := Paper.numbersCount V
  have h : (r.cut N).Follows P := hr'.chain
  have hk := hr'.tied.knows
  set Φ := fun v t => (K v t).limits f
  have hf : ∀ v t, (Φ v t).cross.Finite := fun v t => (hk.finite v t).subset
    fun _ ⟨_, _, hW, hC⟩ => hk.below v t _ (hr'.tied.same v t ▸ hW.1) _ hC
  have law : Lawful Φ P (r.cut N) := fromEnough V B f justified K P _ enough hr'.finality
    hr'.tied h.stores (by rintro v _ ⟨L, hL, -⟩; exact hL.elim)
  have hc : (r.cut N).Counted P := countingWorks V B P _ size h
  have hb := (TwoProposers.twoProposalsOk V B).1
  obtain ⟨q, -⟩ := framedReads V B _ rank Φ r.domain _ twoProposals (r.cut N) size
    (domains V B P _ h hk).1 hk hf h law
  obtain ⟨-, -, l3, l4⟩ := todayLocks_ok (k := k) (c := c) _ committee size (B := B)
  have few' : Today.FewOthers committee (r.cut N) := fun s _ => by
    beta_reduce
    by_cases hs : s ≤ N
    · rw [cut_others hs]
      exact few s hs
    · rw [show (r.cut N).others s = ∅ from Set.eq_empty_iff_forall_notMem.2 fun _ hx => hs hx.2,
        Set.ncard_empty]
      exact some s
  obtain ⟨k1, k2⟩ := l4 P (r.cut N) rfl h few' q
  have hold := holdingWorks V B (byWalkIn (fun _ A => A.ncard) rank Φ r.domain) _ twoProposals
    (r.cut N) k h.tree (today_sound (k := k) (c := c) (committee := committee) (Φ := Φ))
      today_lowers
  have steady := hold.steady k k1
  have covered := hold.covered k k l3
    ((limitsMove V B _ rank _ Φ r.domain twoProposals _ size).keeps h hk law k2)
  have good : ∀ {i}, i ≤ N → r.Good P.toCount i → (r.cut N).Good P.toCount i :=
    fun hi hs => cut_good hs hi
  have vote : ∀ {i C}, i ≤ N → ((r.outcome P).AllVoteFor i C ↔
      ((r.cut N).outcome P).AllVoteFor i C) := fun hi => by
    change (∀ v ∈ r.voters _, _) ↔ ∀ v ∈ (r.cut N).voters _, _
    rw [cut_voters hi]
    rfl
  have O' : ((r.cut N).outcome P).Outage k k m e :=
    ⟨fun i hi => good (by omega) (O.before i hi), cut_onTime O.last hmN, O.short, O.binds,
      fun s h1 h2 v hv => O.stayed s h1 h2 v hv.1⟩
  have hg' : ∀ n ≤ j, ∀ i, e ≤ i → i < n → (r.cut N).Good P.toCount i :=
    fun n hn i h1 h2 => good (by omega) (hg i h1 (by omega))
  obtain ⟨t1, t2, -⟩ := outage_core h hc q hb le_rfl steady covered O' hsm
    fun i h1 h2 => (vote (by omega)).1 (early i h1 h2)
  have all := t1 j hj (hg' j le_rfl)
  have locks : ∀ u, ∀ t ≤ j, ∀ X ∈ P.holds (r.cut N) u t, OneChain C X := fun u t ht X hX =>
    t2 j (hg' j le_rfl) t ht u X (.inl hX)
  have roots : ∀ v, ∀ t ≤ 4 * j + 6, OneChain C (P.root v t) := fun v t ht => by
    rcases q.fromLock v (j + 1) with h0 | ⟨u, i, hi, X, hX, h2⟩
    · exact .inr (((h.climbs v t _ (by omega)).trans h0.le).trans bot_le)
    · exact one_down h.tree (locks u i (by omega) X hX) le_rfl
        ((h.climbs v t _ (by omega)).trans h2)
  have holds : ∀ u, ∀ t ≤ j, P.holds (r.cut N) u t = P.holds r u t := fun u t ht =>
    congrArg (Lock.block '' ·) (cut_held _ _ u (by omega))
  refine ⟨(vote hjN).2 all, fun u t ht X hX => locks u t ht X (holds u t ht ▸ hX), roots,
    fun v t ht b hb' p hp => ?_, fun on v hv => (cut_confirms hjN).1 ?_⟩
  · obtain ⟨t', h1, w, ⟨h2, X, hX, h3⟩ | h3⟩ := hr'.tied.backed v t b hb' p hp
    · exact one_down h.tree (locks w _ (by omega) X hX) le_rfl h3
    · exact one_down h.tree (roots w t' (by omega)) le_rfl h3
  · have hu : (r.cut N).Uncontested P (j + 1) C := fun u t ht X hX => locks u t (by omega) X hX
    exact ⟨in_output h hc q (cut_onTime on hjN) all (q.isClear _ _ hu) (roots v _ le_rfl) hv,
      fun X hX => t2 j (hg' j le_rfl) j le_rfl v X (.inr (.inr hX))⟩

end Consensus.Layers.Today

namespace Consensus.Layers.TodayCalls

open Chain Finality Framed Node

variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat}
  {committee : Nat → Set V} {x : Text V B} {r : Run (goldilocks k c committee x)}

/-- **What all voted for before an outage, nodes see after it**: in every slot `j` up to the last
slot `N` of the run, if the slots since the outage were good. -/
theorem outage_reads (hk : 2 ≤ k) (hc : 2 ≤ c) {enough : B → Set V → Prop} (hx : x.Valid enough)
    (h : r.Follows) {honest : Nat → Set V} (hq : r.Backed honest enough) {N : Nat}
    (hstop : ∀ v, ∀ t ≥ 4 * N + 6,
      (r.at v t).known.chains ⊆ (r.at v (4 * N + 6)).known.chains)
    (few : ∀ s ≤ N, 2 * (r.others s).ncard < (committee s).ncard)
    (some : ∀ s, 0 < (committee s).ncard) {m e s : Nat} {C : B} (O : r.outcome.Outage k k m e)
    (hsm : s + k + 1 ≤ m) (hC : r.outcome.AllVoteFor s C) {j : Nat} (hj : s < j) (hjN : j ≤ N)
    (hmN : m ≤ N) (hg : ∀ i, e ≤ i → i < j → r.outcome.good i) :
    r.outcome.AllVoteFor j C ∧ (r.outcome.onTime j → Seen r j C) := by
  obtain ⟨runs, ref, -⟩ := nodesRun V B k c committee x r _ _ hk hc hx h hq
  have early : ∀ i, s ≤ i → i ≤ m → r.outcome.AllVoteFor i C := fun i h1 => by
    induction i, h1 using Nat.le_induction with
    | base => exact fun _ => hC
    | succ i _ ih => exact fun h2 => ((start_reads hk hc hx h hq fun i' h3 =>
        O.before i' (by omega)).2 C (ih (by omega))).2 (O.before i (by omega))
  have O' : (r.paper.outcome (Pp k c committee x r)).Outage k k m e :=
    ⟨fun i hi => ref.good i (O.before i hi), ref.onTime m O.last, O.short, O.binds,
      ref.voters ▸ ref.awake ▸ O.stayed⟩
  have S := Today.outage_slot runs hstop few some O' hsm
    (fun i h1 h2 => ref.all.2 (early i h1.le h2)) j hj hjN hmN hg
  exact ⟨S.all, fun on => ⟨fun v t i R => fits_from hk hc hx h R.slot.1 R.slot.2 S.locks
    (S.roots v) (S.passed v), fun v hv => (ref.confirms ..).2 (S.counts on v ((awake_eq j).ge hv))⟩⟩

end Consensus.Layers.TodayCalls
end
