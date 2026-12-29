module
public import ConsensusLeanLayers.Check.TodayFinalityProof

public section

/-! # One round of the reset: the chain leaves a height below the old ones

Not part of the design and not measured.

`Check/TodayFinalityProof` has this round for heights above `H`, after the renewal: `Ground.voted`
and `Ground.leaves`. There "above `H`" says that no older vote of a validator speaks against the
block. Before the renewal this has to come from the *frame*: from slot `lo` to slot `n` no node
knows a chain above height `M`, and a pair that is justified right below `M` is `top`.

The proof is for any level that gives what `FrameGround` says, as `Ground` is. A level with early
confirmation or with payloads gives the same record, so the round is proved once.

Three things are asked here that `Ground` does not ask:

* `just`: a pair that a chain has justified right below `M` is `top`. This says that no two blocks
  are justified at this height on chains that nodes know. It follows from `Settling.agree`, which
  the links prove from the library's `CertsAgree.justified`. It is used once, for a validator that
  voted to finalize a block of this height long ago: it may not vote to leave the height with
  another block.

* `sourced`: a validator signs for a block at or below one that is carried. `SignedByRules.only`
  says only that it holds *or held* a lock on the block that it names, and an old lock can be on
  another chain. Today's engine has the stronger fact: a lock that it holds *then*.
* Of the block `D` for which all vote, three things, as premises of `voted` and `leaves` and not
  of the record, because they hold of a sole leader's block and not of the blocks below it: it is at
  the greatest height or one behind (`hM`), then it extends `top` (`hbe`), and no root has passed it
  (`hr`). The head rule (`Known.limits`) gives the first two of the block on which a leader
  builds. -/

/-! **Nothing here counts validators.** The round is for any quorum rule, as `BackedGrowing` is, and
who is honest depends on time. It uses two facts about the rule and no more:

* `bot_none` uses `BackedGrowing.first`: when enough votes decide, one is honest and was signed
  before;
* `leaves` uses `BackedGrowing.most`: when a leader proposes, those then honest are enough.

`tolerated` counts members of a committee, which is the chain's rule and not finality's. -/

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace Consensus.Layers.Today
open Chain Finality Framed

section Frame
variable {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {committee : Nat → Set V} {locks : SignerLocks V B} {r : Run V B} {f : Record V B}
  {justified : B → Option (Nat × B)} {K : V → Nat → Known B} {honest : Nat → Set V} {e : FinalityRun V B} {enough tested : B → Set V → Prop} {o : Outcome V B} {Car : Nat → B → Prop} {g lo n z M : Nat} {top : Option B}

/-- Genesis has justified nothing: when enough votes decide on a chain, one was signed before a node had the chain, and every node has genesis from the start. -/
theorem bot_none (grow : BackedGrowing committee locks r f justified K honest e enough tested g z) (tied : Backed f justified K locks.holds r enough) (v : V) : justified ⊥ = none := by
  cases hJ : justified ⊥ with
  | none => rfl
  | some p =>
    exfalso
    obtain ⟨t', ht, -⟩ := grow.first v 0 ⊥ (tied.genesis v 0) p (tied.toTied.decided hJ)
    omega

/-- **A chain has left the height of the block that it justified**, and this block is the first of its height. -/
theorem justified_left (grow : BackedGrowing committee locks r f justified K honest e enough tested g z) (tied : Backed f justified K locks.holds r enough) (v : V) :
    ∀ m b, ({x | x ≤ b} : Set B).ncard ≤ m → ∀ h J, justified b = some (h, J) → h < f.height b ∧ f.Enters J J := by
  intro m
  induction m with
  | zero =>
    intro b hb h J hJ
    rcases (bot_le : ⊥ ≤ b).eq_or_lt with rfl | hl
    · rw [bot_none grow tied v] at hJ; cases hJ
    · exact absurd (fewer grow.moves hl) (by omega)
  | succ m ih =>
    intro b hb h J hJ
    rcases (bot_le : ⊥ ≤ b).eq_or_lt with rfl | hl
    · rw [bot_none grow tied v] at hJ; cases hJ
    obtain ⟨a, -, h2⟩ := parent_of grow.moves hl
    have := fewer grow.moves h2.1
    obtain ⟨T, hT⟩ := enters_some grow.moves tied.grows a
    rcases grow.moves.step a b h2 T hT with ⟨e1, e2⟩ | ⟨e1, ⟨e2, -⟩ | ⟨e2, -⟩⟩
    · obtain ⟨h3, h4⟩ := ih a (by omega) h J (e2.symm.trans hJ)
      exact ⟨by omega, h4⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (e2.symm.trans hJ))
      exact ⟨by omega, hT.first⟩
    · obtain ⟨h3, h4⟩ := ih a (by omega) h J (e2.symm.trans hJ)
      exact ⟨by omega, h4⟩

/-- **What the round needs to know of a level**, in a frame that stays from slot `lo` until slot `n`. `Car i X`: block `X` is carried in slot `i`. `M` is
the greatest height that nodes know, and `top` the block that is justified right below it, if any. -/
structure FrameGround (committee : Nat → Set V) (locks : SignerLocks V B) (r : Run V B) (f : Record V B) (justified : B → Option (Nat × B)) (K : V → Nat → Known B)
    (honest : Nat → Set V) (e : FinalityRun V B) (enough tested : B → Set V → Prop) (o : Outcome V B) (Car : Nat → B → Prop) (g lo n z M : Nat) (top : Option B) : Prop where
  grow : BackedGrowing committee locks r f justified K honest e enough tested g z
  rules : f.Rules enough
  tied : Backed f justified K locks.holds r enough
  stores : ∀ v t t', t ≤ t' → r.has v t ⊆ r.has v t'
  time : 4 * (n + 1) ≤ z
  start : g ≤ lo
  /-- The frame: no validator that is honest when the next leader proposes knows a chain above height `M`. Of other nodes nothing is asked: a node that
  is not up may have any block. Nor is anything asked of what comes less than a delay before the leader proposes: who signs in time has signed by then,
  and one that is honest now may turn faulty next. -/
  greatest : ∀ w ∈ honest (4 * n + 4), ∀ t, 4 * lo ≤ t → t ≤ 4 * n + 3 → ∀ b ∈ r.has w t, f.height b ≤ M
  /-- A pair that a chain has justified right below `M` is `top`. -/
  just : ∀ w ∈ honest (4 * n + 4), ∀ t, 4 * lo ≤ t → t ≤ 4 * n + 3 → ∀ b ∈ r.has w t, ∀ h J, justified b = some (h, J) → h + 1 = M → top = some J
  all : ∀ i D, o.AllVoteFor i D → Car i D
  leads : ∀ i, lo ≤ i → i ≤ n → ∀ p Q, o.onlyLeader i p Q → ∀ X, Car i X → X ≤ Q.block
  /-- **A validator signs for a block at or below one that is carried**, once it has counted the slot after `lo`, and until shortly before the next leader
  proposes. -/
  sourced : ∀ t, 4 * lo + 10 ≤ t → t ≤ 4 * n + 2 → ∀ u ∈ honest (4 * n + 4), ∀ X, e.source u t = some X → ∃ Y, X ≤ Y ∧ Car n Y
  /-- What all vote for a node has in time, and it writes a new lock there. -/
  there : ∀ i, lo ≤ i → i ≤ n → ∀ v ∈ honest (4 * i + 4), ∀ D, o.AllVoteFor i D → ∃ W ∈ r.has v (4 * i + 3), D ≤ W
  writes : ∀ i, lo ≤ i → i < n → ∀ u ∈ honest (4 * i + 6), ∀ D ≠ ⊥, o.AllVoteFor i D → o.AllVoteFor (i + 1) D → (K u (4 * i + 6)).root ≤ D → locks.writes u i D
  tolerated : ∀ i, lo ≤ i → i < n → ∀ u ∈ honest (4 * i + 6), ∀ D, o.AllVoteFor i D → Tolerated (fun _ A => A.ncard) committee i (r.view locks.ballot u i) D
  /-- What a node knows when it confirms a block early. -/
  early : ∀ i u, ∀ l ∈ locks.early u i, ∃ N : Known B, l = N.limits f ∧ (r.has u (4 * i) ⊆ N.chains ∧ N.chains ⊆ r.has u (4 * i + 2)) ∧ (∀ b ∈ N.chains, ∀ a ≤ b, a ∈ N.chains) ∧
    N.root ≤ (K u (4 * i + 2)).root ∧ ∀ p, N.justified = some p → ∃ b ∈ N.chains, justified b = some p

namespace FrameGround
variable (G : FrameGround committee locks r f justified K honest e enough tested o Car g lo n z M top)
include G

theorem moves : Moves f justified e tested := G.grow.moves
theorem grows : ∀ a b, a ≤ b → f.height a ≤ f.height b := G.tied.grows
theorem tree : Tree B := G.rules.tree
theorem signing : Signing committee locks r f justified K honest e (4 * g) z := G.grow.signing

theorem justified_left (v : V) : ∀ m b, ({x | x ≤ b} : Set B).ncard ≤ m → ∀ h J, justified b = some (h, J) → h < f.height b ∧ f.Enters J J := Today.justified_left G.grow G.tied v

/-- **Every honest validator votes** with the block that brought the chain of `D` to its height, once all have voted for `D`. `A` is above all that
is carried, and of the same height still. No older vote of its own speaks against that block: it would have justified another block right below `M`,
and what all vote for extends the one such block. -/
theorem voted {i u D A} (hD0 : D ≠ ⊥) (hu : u ∈ honest (4 * n + 4)) (ha : lo ≤ i) (hin : 4 * i + 12 + e.wait ≤ 4 * (n + 1)) (hD : ∀ j, i < j → j ≤ n → o.AllVoteFor j D)
    (hM : M ≤ f.height D + 1) (hbe : f.height D + 1 = M → ∀ J, top = some J → J ≤ D) (hr : ∀ w ∈ honest (4 * n + 4), ∀ t ≤ 4 * n + 3, (K w t).root ≤ D)
    (hA : ∀ X, Car n X → X ≤ A) (he : f.height A = f.height D) : ∃ t ≤ 4 * i + 10 + e.wait, ∃ x ∈ e.sends u t, x.height = f.height A ∧ f.Enters A x.block := by
  have hz := G.time
  have hg := G.start
  have hn : lo ≤ n := by omega
  have hon : ∀ t ≤ 4 * n + 4, u ∈ honest t := fun t ht => G.grow.less t _ ht hu
  have aN := hD n (by omega) le_rfl
  have hDA : D ≤ A := hA D (G.all n D aN)
  obtain ⟨t, h1, h2, h3⟩ := G.signing.turns (4 * i + 10) (by omega) (by omega) u (hon _ (by omega))
  obtain ⟨j, hj1, hj2⟩ : ∃ j, 4 * j + 6 ≤ t ∧ t ≤ 4 * j + 9 := ⟨(t - 6) / 4, by omega, by omega⟩
  have low := hr u hu
  have aD := hD j (by omega) (by omega)
  have aD' := hD (j + 1) (by omega) (by omega)
  have hL := G.writes j (by omega) (by omega) u (hon _ (by omega)) D hD0 aD aD' (low (4 * j + 6) (by omega))
  obtain ⟨k1, k2, -, k4⟩ := G.signing.knows u t
  obtain ⟨W, hW, hDW⟩ := G.there j (by omega) (by omega) u (hon _ (by omega)) D aD
  have hMD := hM
  have hDWh := G.grows _ _ hDW
  -- finality lets it cross `D`: a block above `D` is of the greatest height, or one behind and above `top`
  have cross : ∀ {N : Known B} {t'}, 4 * lo ≤ t' → t' ≤ 4 * n + 3 → N.chains ⊆ r.has u t' → (∀ p, N.justified = some p → ∃ b ∈ N.chains, justified b = some p) →
      N.root ≤ D → W ∈ N.chains → D ∈ (N.limits f).cross := fun {N t'} hlo ht c1 c3 c4 c5 => by
    have hWM := G.greatest u hu t' hlo ht W (c1 c5)
    refine ⟨c4, W, ⟨c5, c4.trans hDW, ?_⟩, hDW⟩
    by_cases hW' : f.height W = M
    · exact Or.inl fun c hc => (G.greatest u hu t' hlo ht c (c1 hc)).trans hW'.ge
    · refine Or.inr ⟨fun c hc => (G.greatest u hu t' hlo ht c (c1 hc)).trans (by omega), fun J hJ => ?_⟩
      obtain ⟨b, hb, hbJ⟩ := c3 _ hJ
      exact (hbe (by omega) J (G.just u hu t' hlo ht b (c1 hb) _ J hbJ (by omega))).trans hDW
  have hC : D ∈ ((e.knows u t).limits f).cross := cross (t' := t + 1) (by omega) (by omega) k2 (G.signing.pair u t) (k4.trans (low (t + 1) (by omega))) (k1 (G.stores u _ _ (by omega) hW))
  have fits : ∀ t', 4 * j + 6 ≤ t' → t' ≤ t → D ∈ ((K u t').limits f).cross := fun t' h5 h6 => by
    have same := G.tied.same u t'
    exact cross (t' := t') (by omega) (by omega) same.le (same ▸ G.tied.pair u t') (low t' (by omega)) (same ▸ G.stores u _ _ (by omega) hW)
  obtain ⟨X, hX, hDX⟩ := G.signing.highest t (by omega) (by omega) u (hon _ (by omega)) h3 j hj1 hj2 D hL fits hC fun ht => ⟨fun l hl => by
    obtain ⟨N, rfl, ⟨n1, n2⟩, -, n4, n5⟩ := G.early (j + 2) u l hl
    exact cross (t' := 4 * (j + 2) + 2) (by omega) (by omega) n2 n5 (n4.trans (low (4 * (j + 2) + 2) (by omega))) (n1 (G.stores u _ _ (by omega) hW)), G.tolerated (j + 1) (by omega) (by omega) u (hon _ (by omega)) D aD'⟩
  obtain ⟨T, hT⟩ := enters_some G.moves G.grows X
  have up := G.grows _ _ hDX
  -- its source is not higher than `A`, since it is below something carried
  obtain ⟨Y, hXY, hY⟩ := G.sourced t (by omega) (by omega) u hu X hX
  have hXA := G.grows _ _ (hXY.trans (hA Y hY))
  have hs : f.height D = f.height X := by omega
  have hTD := enters_down G.tree hDX hs hT
  have hTA := enters_up hDA he.symm hTD
  rcases G.signing.speaks t u (hon _ (by omega)) X hX T hT with ⟨t', ht, x, hx, e1, rfl⟩ | ⟨t', ht, x, hx, F, hne, hF⟩
  · exact ⟨t', by omega, x, hx, by omega, hTA⟩
  · exfalso
    -- an older vote to finalize another block of this height: its source had justified that block
    obtain ⟨X', hX', b, hb, hJ⟩ := G.signing.pending t' u (hon _ (by omega)) x hx _ hF
    obtain ⟨X'', s1, s2, -⟩ := G.signing.only t' u (hon _ (by omega)) x hx
    obtain rfl := Option.some.inj (hX'.symm.trans s2)
    have hbt : b ∈ r.has u t := G.stores u _ _ (by omega) ((G.signing.knows u t').2.1 (G.signing.below u t' _ s1 b hb))
    obtain ⟨hlt, hF1⟩ := G.justified_left u _ b le_rfl _ F hJ
    have hbM := G.greatest u hu t (by omega) (by omega) b hbt
    have hFD := hbe (by omega) F (G.just u hu t (by omega) (by omega) b hbt _ F hJ (by omega))
    have hFh : f.height F = f.height X := (G.tied.justifies b _ F hJ).2.1
    exact hne (first_one hF1 hT.first (hFh.trans hT.2.1.symm) (G.tree _ _ _ (hFD.trans hDX) hT.1))

/-- **The chain leaves the height of `D`** with the block of the next leader, once the height has timed out. This is one round of the reset. -/
theorem leaves {i D p Q} (hD0 : D ≠ ⊥) (ha : lo ≤ i) (hw : 8 + e.wait + 4 * i ≤ 4 * n) (hin : 4 * i + 10 + e.wait + e.way ≤ 4 * (n + 1)) (hD : ∀ j, i < j → j ≤ n → o.AllVoteFor j D)
    (hM : M ≤ f.height D + 1) (hbe : f.height D + 1 = M → ∀ J, top = some J → J ≤ D) (hr : ∀ w ∈ honest (4 * n + 4), ∀ t ≤ 4 * n + 3, (K w t).root ≤ D)
    (hQ : (p, Q) ∈ r.leaders (n + 1)) (hQ' : o.onlyLeader n p Q) (hlt : e.slot D < e.slot Q.block) (hs : e.slot D + e.timeout ≤ e.slot Q.block) :
    f.height D < f.height Q.block := by
  have hz := G.time
  have hg := G.start
  have hn : lo ≤ n := by omega
  have hA := G.leads n hn le_rfl p Q hQ'
  obtain ⟨hAB, hAB'⟩ := G.signing.proposes n p Q hQ
  have aN := hD n (by omega) le_rfl
  have hDQ : D < Q.block := lt_of_le_of_ne (hA D (G.all n D aN)) fun e => by rw [e] at hlt; omega
  have hDA : D ≤ Q.parent := (G.tree _ _ _ hDQ.le hAB.1.le).elim id fun h => h.eq_or_lt.elim (·.ge) fun h => absurd hDQ (hAB.2 h)
  have h1 := G.grows _ _ hDA
  have h2 := G.grows _ _ hAB.1.le
  by_contra hne
  have he : f.height Q.parent = f.height D := by omega
  have he' : f.height Q.block = f.height D := by omega
  obtain ⟨T, hT⟩ := enters_some G.moves G.grows Q.parent
  have hTD := (enters_down G.tree hDA he.symm hT).1
  -- all honest votes are on the chain
  have votes : ∀ u ∈ honest (4 * (n + 1)), ∃ t ≤ 4 * i + 10 + e.wait, ∃ x ∈ e.sends u t, (u, x) ∈ e.votes Q.block ∧ x.height = f.height Q.parent ∧ x.block = T := fun u hu => by
    obtain ⟨t, h3, x, hx, h4, h5⟩ := G.voted hD0 hu ha (by omega) hD hM hbe hr hA he'
    have h5 := enters_down G.tree hAB.1.le (he.trans he'.symm) h5
    exact ⟨t, h3, x, hx, G.signing.carried n hz p Q hQ u hu t (by omega) x hx (by omega) h5, by omega, first_one h5.first hT.first (h5.2.1.trans hT.2.1.symm) (G.tree _ _ _ h5.1 hT.1)⟩
  have two : ∀ {S : Set V}, honest (4 * (n + 1)) ⊆ S → tested Q.parent S := fun hS => G.grow.most n hz p Q hQ _ hS
  have h5 : e.slot T ≤ e.slot D := hTD.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => G.moves.later _ _ h
  have := G.moves.timesOut _ _ hAB hAB' T hT (by omega) (two fun u hu => let ⟨_, _, x, _, h3, h4, h5⟩ := votes u hu; (G.moves.leaving _ _ _ _).2 ⟨x, h3, h4, h5⟩)
  omega
end FrameGround
end Frame

end Consensus.Layers.Today
end
