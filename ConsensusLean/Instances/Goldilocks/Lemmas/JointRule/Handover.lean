module
public import ConsensusLean.Instances.Goldilocks.Milestones.JointRule.Spec
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Policy

public section

/-! # The joint handover hands over, and settles in three rounds

* `joint_handsOver`: two chains that agree below a height share a table. A handover ends because the
  chain finalized a block of it. The other chain contains that block too, so it is in the same
  handover or further, and the new table is still in use on the chain that is behind. If neither
  chain has ended a handover, both still use the genesis table, whatever they are changing to.
* `joint_settles`: three rounds of fresh finality apply a request. In the worst case it comes just
  after a handover started: one round ends that handover, one starts the next, one ends it. -/

namespace Consensus.Goldilocks.JointRule
open FG TableRule DynastyRule

variable {gp : FGParams}

/-- A step does nothing, starts a handover or ends one. When the height advances it does nothing
only for two reasons: nothing is left to apply, or the handover is not final yet. -/
private theorem step_cases {n : Nat} (T : Handover) (σ σ' : ChainState n) :
    (T.step σ σ' = T ∧ (σ.h < σ'.h → T.old = T.new ∧ (requests σ'.chain).length ≤ T.new ∨
      T.old ≠ T.new ∧ ¬ (0 < σ'.hF ∧ T.start ≤ slotOf σ'.chain σ'.F))) ∨
    (σ.h < σ'.h ∧ T.old = T.new ∧ T.new < (requests σ'.chain).length ∧
      T.step σ σ' = ⟨T.new, (requests σ'.chain).length, σ'.s⟩) ∨
    (σ.h < σ'.h ∧ T.old ≠ T.new ∧ (0 < σ'.hF ∧ T.start ≤ slotOf σ'.chain σ'.F) ∧
      T.step σ σ' = ⟨T.new, T.new, σ'.s⟩) := by
  unfold Handover.step
  split_ifs with h1 h2 h3 h3
  · exact Or.inr (Or.inl ⟨h1, h2, h3, rfl⟩)
  · exact Or.inl ⟨rfl, fun _ => Or.inl ⟨h2, not_lt.mp h3⟩⟩
  · exact Or.inr (Or.inr ⟨h1, h2, h3, rfl⟩)
  · exact Or.inl ⟨rfl, fun _ => Or.inr ⟨h2, h3⟩⟩
  · exact Or.inl ⟨rfl, fun h => absurd h h1⟩

theorem joint_marked : joint.Marked Handover.start where
  start := rfl
  step s σ σ' := (step_cases s σ σ').imp And.left (Or.elim ·
    (fun h => ⟨h.1, congrArg Handover.start h.2.2.2⟩)
    fun h => ⟨h.1, congrArg Handover.start h.2.2.2⟩)

private theorem order {c : List (FGBlock gp.n)} : ∀ {p : ChainState gp.n × Handover},
    joint.run gp c = some p → p.2.old ≤ p.2.new ∧ p.2.new ≤ (requests c).length := by
  induction c using List.reverseRecOn with
  | nil => intro p h; cases h; exact ⟨le_rfl, le_rfl⟩
  | append_singleton c B ih =>
    intro q h
    obtain ⟨p, hp, -, he⟩ := run_snoc h
    obtain ⟨h1, h2⟩ := ih hp
    have hl := (requests_prefix (List.prefix_append c [B])).length_le
    change q.2 = p.2.step p.1 q.1 at he
    rcases step_cases p.2 p.1 q.1 with ⟨e, -⟩ | ⟨-, -, hlt, e⟩ | ⟨-, -, -, e⟩ <;> rw [he, e]
    · exact ⟨h1, h2.trans hl⟩
    · rw [joint.run_chain gp _ q h] at hlt ⊢
      exact ⟨hlt.le, le_rfl⟩
    · exact ⟨le_rfl, h2.trans hl⟩

private theorem mem_applied {k : Nat} {T : Handover} :
    k ∈ joint.applied T ↔ k = T.old ∨ k = T.new := by
  change k ∈ (if T.old = T.new then [T.new] else [T.old, T.new]) ↔ _
  split_ifs with h
  · simp [h]
  · simp

private theorem counts : joint.Counts := Mechanism.counts_iff.mpr fun gp c p hp k hk => by
  obtain ⟨h1, h2⟩ := order hp
  rcases mem_applied.mp hk with rfl | rfl <;> omega

/-- **A handover takes nothing back.** -/
theorem joint_forward : joint.Forward := by
  intro gp c s hs
  refine ⟨List.ne_nil_of_mem (mem_applied.mpr (Or.inl rfl)), fun B s' hs' k' hk' =>
    ⟨s.2.old, mem_applied.mpr (Or.inl rfl), ?_⟩⟩
  obtain ⟨p, hp, -, he⟩ := run_snoc hs'
  obtain rfl := Option.some.inj (hs.symm.trans hp)
  obtain ⟨h1, h2⟩ := order hs
  change s'.2 = s.2.step s.1 s'.1 at he
  rw [he] at hk'
  have hk := mem_applied.mp hk'
  rcases step_cases s.2 s.1 s'.1 with ⟨e, -⟩ | ⟨-, -, hlt, e⟩ | ⟨-, -, -, e⟩ <;> rw [e] at hk <;>
    rcases hk with rfl | rfl
  exacts [le_rfl, h1, h1, h1.trans hlt.le, h1, h1]

/-- **The new table stays for one change**: it is the old one after it. -/
private theorem new_kept {n : Nat} {T T' : Handover} {σ σ' : ChainState n} (h : T' = T.step σ σ')
    (hne : T' ≠ T) : T'.old = T.new := by
  rcases step_cases T σ σ' with ⟨e, -⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩
  · exact absurd (h.trans e) hne
  · rw [h, e]
  · rw [h, e]

/-- **The new table of a handover stays for two changes**: the end of this handover, and the start
of the next. -/
private theorem new_used {e d : List (FGBlock gp.n)} {q u : ChainState gp.n × Handover}
    (hd : e <+: d) (hq : joint.run gp e = some q) (hu : joint.run gp d = some u)
    (hne : q.2.old ≠ q.2.new) (h : turns joint gp d ≤ turns joint gp e + 2) :
    (requests e).take q.2.new ∈ joint.tables gp d := by
  refine table_mem hd hu (mem_applied.mpr ?_) (order hq).2
  rcases joint_marked.within_two hd hq hu h with h | ⟨s, σ, σ', h1, h2, h3⟩
  · exact Or.inr (by rw [h])
  · refine Or.inl ((new_kept h1 h2).trans ?_).symm
    rcases h3 with rfl | ⟨τ, τ', h3, h4⟩
    · rfl
    rcases step_cases q.2 τ τ' with ⟨e, -⟩ | ⟨-, e, -⟩ | ⟨-, -, -, e⟩
    · exact absurd (h3.trans e) h4
    · exact absurd e hne
    · rw [h3]; exact (congrArg Handover.new e).trans rfl

/-- **The joint handover hands over.** -/
theorem joint_handsOver : joint.HandsOver := by
  refine joint_marked.handsOver joint_forward counts fun gp c p hp hu => ?_
  have empty : joint.run gp [] = some (ChainState.init gp, joint.start) := rfl
  -- while no handover has ended, the genesis table is in use
  have low (hc : turns joint gp c ≤ turns joint gp [] + 1) :
      ∃ e, e <+: c ∧ (e = [] ∨ FinalIn joint gp c e (p.1.hF + 1)) ∧
        ∃ H, ∀ d, e <+: d → joint.run gp d ≠ none → turns joint gp d ≤ turns joint gp c →
          H ∈ joint.tables gp d := by
    refine ⟨[], List.nil_prefix, Or.inl rfl, (requests (n := gp.n) []).take 0,
      fun d _ hd hle => ?_⟩
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hd
    refine table_mem (k := 0) List.nil_prefix hq (mem_applied.mpr (Or.inl ?_)) (Nat.zero_le _)
    rcases joint_marked.within_one List.nil_prefix empty hq (hle.trans hc) with
      h | ⟨σ, σ', h, hne⟩
    · rw [h]; rfl
    · exact (new_kept h hne).symm
  -- the end of a handover rests on a finalized block of it
  have ended {a : List (FGBlock gp.n)} {B} {r t : ChainState gp.n × Handover} (hB : a ++ [B] <+: c)
      (hr : joint.run gp a = some r) (hq : joint.run gp (a ++ [B]) = some t)
      (hne : r.2.old ≠ r.2.new) (hs : 0 < t.1.hF ∧ r.2.start ≤ slotOf t.1.chain t.1.F)
      (hc : turns joint gp c ≤ turns joint gp a + 2) :
      ∃ e, e <+: c ∧ (e = [] ∨ FinalIn joint gp c e (p.1.hF + 1)) ∧
        ∃ H, ∀ d, e <+: d → joint.run gp d ≠ none → turns joint gp d ≤ turns joint gp c →
          H ∈ joint.tables gp d := by
    rw [joint.run_chain gp _ t hq] at hs
    obtain ⟨e, q, hea, heq, hsame, hte, hfin⟩ :=
      joint_marked.gate (hu.mono hB hB) hq hr hs.1 hs.2
    refine ⟨e, hea.trans ((List.prefix_append a [B]).trans hB),
      Or.inr (hfin.mono hB (Nat.succ_le_succ (run_between hB hq hp).2.1)),
      (requests e).take q.2.new, fun d hd hd' hle => ?_⟩
    obtain ⟨u, hu'⟩ := Option.ne_none_iff_exists'.mp hd'
    exact new_used hd heq hu' (by rwa [hsame]) (by omega)
  rcases joint_marked.between List.nil_prefix empty hp with
    ⟨ht, -⟩ | ⟨-, a, B, r, t, ha, hB, hr, hq,
    -, he, hne, ht⟩
  · exact low (by omega)
  rcases step_cases r.2 r.1 t.1 with ⟨h, -⟩ | ⟨-, hst, -⟩ | ⟨-, hst, hs, -⟩
  · exact absurd (he.trans h) hne
  · -- a handover started last: look at the change before it
    rcases joint_marked.between ha empty hr with
      ⟨ht', -⟩ | ⟨-, a', B', r', t', -, hB', hr', hq', h1,
      he', hne', ht'⟩
    · exact low (by omega)
    have hB'' := hB'.trans ((List.prefix_append a [B]).trans hB)
    rcases step_cases r'.2 r'.1 t'.1 with ⟨h, -⟩ | ⟨-, -, hlt, h⟩ | ⟨-, hst', hs, -⟩
    · exact absurd (he'.trans h) hne'
    · have e : r.2 = _ := h1.symm.trans (he'.trans h)
      rw [e] at hst
      exact absurd hst hlt.ne
    · exact ended hB'' hr' hq' hst' hs (by omega)
  · exact ended hB hr hq hst hs (by omega)

/-- What the counts have reached `k` rounds after a chain with `R` requests: no handover that
leaves some of them out is under way, then the new table applies them, then the old one too. -/
private def Reached (R : Nat) (T : Handover) (k : Nat) : Prop :=
  (1 ≤ k → T.old = T.new ∨ R ≤ T.new) ∧ (2 ≤ k → R ≤ T.new) ∧ (3 ≤ k → R ≤ T.old)

private theorem Reached.step {c d : List (FGBlock gp.n)} {B : FGBlock gp.n} {k : Nat}
    {p q : ChainState gp.n × Handover} (hc : c <+: d) (hp : joint.run gp d = some p)
    (hq : joint.run gp (d ++ [B]) = some q) (H : Reached (requests c).length p.2 k) :
    Reached (requests c).length q.2 k := by
  obtain ⟨p', hp', -, he⟩ := run_snoc hq
  obtain rfl := Option.some.inj (hp.symm.trans hp')
  obtain ⟨h1, h2, h3⟩ := H
  obtain ⟨o1, o2⟩ := order hp
  have hl := (requests_prefix (hc.trans (List.prefix_append d [B]))).length_le
  change q.2 = p.2.step p.1 q.1 at he
  rcases step_cases p.2 p.1 q.1 with ⟨e, -⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;> rw [he, e]
  · exact ⟨h1, h2, h3⟩
  · rw [joint.run_chain gp _ q hq]
    exact ⟨fun _ => Or.inr hl, fun _ => hl, fun h => h2 (by omega)⟩
  · exact ⟨fun _ => Or.inl rfl, h2, fun h => h2 (by omega)⟩

private theorem Reached.extend {c d h : List (FGBlock gp.n)} (hc : c <+: d) (hd : d <+: h) {k : Nat}
    {p q : ChainState gp.n × Handover} (hp : joint.run gp d = some p) (hq : joint.run gp h = some q)
    (H : Reached (requests c).length p.2 k) : Reached (requests c).length q.2 k := by
  obtain ⟨t, rfl⟩ := hd
  induction t using List.reverseRecOn generalizing q with
  | nil => rw [List.append_nil, hp] at hq; exact Option.some.inj hq ▸ H
  | append_singleton t B ih =>
    rw [← List.append_assoc] at hq
    obtain ⟨r, hr, -⟩ := run_snoc hq
    exact (ih hr).step (hc.trans (List.prefix_append d t)) hr hq

private theorem reached {c d : List (FGBlock gp.n)} {k : Nat} (h : Handoffs joint gp c k d) :
    ∀ {p : ChainState gp.n × Handover}, joint.run gp d = some p →
      Reached (requests c).length p.2 k := by
  induction h with
  | zero => exact fun _ => ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
  | @round k d a Z s p q hH hs hda hp hq hh hF hslot ih =>
    intro p' hp'
    obtain rfl := Option.some.inj (hq.symm.trans hp')
    have hca := hH.prefix.trans hda
    have hl := (requests_prefix (hca.trans (List.prefix_append a [Z]))).length_le
    obtain ⟨i1, i2, i3⟩ := (ih hs).extend hH.prefix hda hs hp
    obtain ⟨p', hp', -, he⟩ := run_snoc hq
    obtain rfl := Option.some.inj (hp.symm.trans hp')
    change q.2 = p.2.step p.1 q.1 at he
    have hch := joint.run_chain gp _ q hq
    rcases step_cases p.2 p.1 q.1 with ⟨e, h⟩ | ⟨-, -, -, e⟩ | ⟨-, hj, -, e⟩ <;> rw [he, e]
    · rcases h hh with ⟨hj, h⟩ | ⟨hj, h⟩
      · -- nothing is left to apply
        rw [hch] at h
        exact ⟨fun _ => Or.inl hj, fun _ => hl.trans h, fun _ => hj ▸ hl.trans h⟩
      · -- the handover under way is not final, so it started after `d`, with all requests
        rcases joint_marked.between hda hs hp with ⟨-, h1⟩ | ⟨-, b, B, r, t, h1, h2, h3, h4, h5, h6,
          h7, -⟩
        · refine absurd ⟨hF, ?_⟩ h
          have := joint_marked.mark_le hs
          rw [hch, h1]
          omega
        change t.2 = r.2.step r.1 t.1 at h6
        have hr := ((ih hs).extend hH.prefix h1 hs h3).2.1
        rcases step_cases r.2 r.1 t.1 with ⟨h, -⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
        · exact absurd (h6.trans h) h7
        · have hb := (requests_prefix ((hH.prefix.trans h1).trans
            (List.prefix_append b [B]))).length_le
          rw [← h5, h6, h, joint.run_chain gp _ t h4]
          exact ⟨fun _ => Or.inr hb, fun _ => hb, fun h => hr (by omega)⟩
        · refine absurd ?_ hj
          rw [← h5, h6, h]
    · rw [hch]
      exact ⟨fun _ => Or.inr hl, fun _ => hl, fun h => i2 (by omega)⟩
    · have h2 : 1 ≤ k → (requests c).length ≤ p.2.new := fun h => (i1 h).resolve_left hj
      exact ⟨fun _ => Or.inl rfl, fun h => h2 (by omega), fun h => h2 (by omega)⟩

/-- **The joint handover settles in three rounds.** -/
theorem joint_settles : joint.Settles 3 := by
  refine Mechanism.settles_iff.mpr fun gp c d h hH hd hh H hT => ?_
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hh
  obtain ⟨p, hp⟩ := run_prefix hd hq
  obtain ⟨-, h2, h3⟩ := (reached hH hp).extend hH.prefix hd hp hq
  rw [tables_of_run hq] at hT
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hT
  refine List.prefix_of_prefix_length_le (requests_prefix (hH.prefix.trans hd))
    (List.take_prefix _ _) ?_
  have := (requests_prefix (hH.prefix.trans hd)).length_le
  have := h2 (by omega)
  have := h3 le_rfl
  rw [List.length_take]
  rcases mem_applied.mp hk with rfl | rfl <;> omega

end Consensus.Goldilocks.JointRule
end
