module
public import ConsensusLean.Instances.Goldilocks.Lemmas.TableRule.Policy

public section

/-! # Dynasties hand over, and settle in three rounds

Two chains that agree below a height share a table (`dynasty_handsOver`): a rotation needs a block
that the chain finalized since the rotation before, and the table that was current at that block is
in use until the second rotation after it. Three rounds of fresh finality give three rotations, and
three rotations install every earlier request (`dynasty_settles`). -/

namespace Consensus.Goldilocks.DynastyRule
open FG TableRule

variable {gp : FGParams}

private theorem rotate_cases {n : Nat} (T : Counts) (σ σ' : ChainState n) :
    T.rotate σ σ' = T ∧ ¬ (σ.h < σ'.h ∧ 0 < σ'.hF ∧ T.start ≤ slotOf σ'.chain σ'.F) ∨
    (σ.h < σ'.h ∧ 0 < σ'.hF ∧ T.start ≤ slotOf σ'.chain σ'.F) ∧
      T.rotate σ σ' = ⟨T.current, T.next, (requests σ'.chain).length, σ'.s⟩ := by
  unfold Counts.rotate
  by_cases h : σ.h < σ'.h ∧ 0 < σ'.hF ∧ T.start ≤ slotOf σ'.chain σ'.F
  · exact Or.inr ⟨h, ite_eq_left h⟩
  · exact Or.inl ⟨ite_eq_right h, h⟩

theorem dynasty_marked : dynasty.Marked Counts.start where
  start := rfl
  step s σ σ' := (rotate_cases s σ σ').imp And.left fun h => ⟨h.1.1, congrArg Counts.start h.2⟩

private theorem order {c : List (FGBlock gp.n)} : ∀ {p : ChainState gp.n × Counts},
    dynasty.run gp c = some p → p.2.previous ≤ p.2.current ∧ p.2.current ≤ p.2.next ∧
      p.2.next ≤ (requests c).length := by
  induction c using List.reverseRecOn with
  | nil => intro p h; cases h; exact ⟨le_rfl, le_rfl, le_rfl⟩
  | append_singleton c B ih =>
    intro q h
    obtain ⟨p, hp, -, he⟩ := run_snoc h
    obtain ⟨h1, h2, h3⟩ := ih hp
    have hl := (requests_prefix (List.prefix_append c [B])).length_le
    change q.2 = p.2.rotate p.1 q.1 at he
    rcases rotate_cases p.2 p.1 q.1 with ⟨e, -⟩ | ⟨-, e⟩ <;> rw [he, e]
    · exact ⟨h1, h2, h3.trans hl⟩
    · rw [dynasty.run_chain gp _ q h]
      exact ⟨h2, h3.trans hl, le_rfl⟩

private theorem mem_applied {k : Nat} {T : Counts} :
    k ∈ dynasty.applied T ↔ k = T.previous ∨ k = T.current := by
  change k ∈ [T.previous, T.current] ↔ _
  simp

private theorem counts : dynasty.Counts := Mechanism.counts_iff.mpr fun gp c p hp k hk => by
  obtain ⟨h1, h2, h3⟩ := order hp
  rcases mem_applied.mp hk with rfl | rfl <;> omega

/-- **Dynasties take nothing back.** -/
theorem dynasty_forward : dynasty.Forward := by
  intro gp c s hs
  refine ⟨by simp [dynasty], fun B s' hs' k' hk' =>
    ⟨s.2.previous, mem_applied.mpr (Or.inl rfl), ?_⟩⟩
  obtain ⟨p, hp, -, he⟩ := run_snoc hs'
  obtain rfl := Option.some.inj (hs.symm.trans hp)
  obtain ⟨h1, h2, -⟩ := order hs
  change s'.2 = s.2.rotate s.1 s'.1 at he
  rw [he] at hk'
  have hk := mem_applied.mp hk'
  rcases rotate_cases s.2 s.1 s'.1 with ⟨e, -⟩ | ⟨-, e⟩ <;> rw [e] at hk <;>
    rcases hk with rfl | rfl
  exacts [le_rfl, h1, h1, h1.trans h2]

/-- **Dynasties hand over.** -/
theorem dynasty_handsOver : dynasty.HandsOver := by
  refine dynasty_marked.handsOver dynasty_forward counts fun gp c p hp hu => ?_
  have empty : dynasty.run gp [] = some (ChainState.init gp, dynasty.start) := rfl
  rcases dynasty_marked.between List.nil_prefix empty hp with ⟨ht, -⟩ | ⟨-, a, B, r, t, -, hB, hr,
      hq, -, he, hne, ht⟩
  · -- no rotation yet: the tables are those of genesis
    refine ⟨[], List.nil_prefix, Or.inl rfl, (requests (n := gp.n) []).take 0, fun d _ hd hle => ?_⟩
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hd
    refine table_mem (k := 0) List.nil_prefix hq (mem_applied.mpr ?_) (Nat.zero_le _)
    rcases dynasty_marked.within_one List.nil_prefix empty hq (by omega) with h | ⟨σ, σ', h, hne⟩
    · exact Or.inr (by rw [h]; rfl)
    · have h' := ((rotate_cases dynasty.start σ σ').resolve_left fun e => hne (h.trans e.1)).2
      exact Or.inl (by rw [h]; exact (congrArg Counts.previous h').symm)
  -- the last rotation rests on a finalized block, at which the tables were as before it
  change t.2 = r.2.rotate r.1 t.1 at he
  obtain ⟨⟨-, hF, hs⟩, -⟩ := (rotate_cases r.2 r.1 t.1).resolve_left fun h => hne (he.trans h.1)
  rw [dynasty.run_chain gp _ t hq] at hs
  obtain ⟨e, q, hea, heq, -, hte, hfin⟩ := dynasty_marked.gate (hu.mono hB hB) hq hr hF hs
  refine ⟨e, hea.trans ((List.prefix_append a [B]).trans hB),
    Or.inr (hfin.mono hB (Nat.succ_le_succ (run_between hB hq hp).2.1)),
    (requests e).take q.2.current, fun d hd hd' hle => ?_⟩
  obtain ⟨u, hu'⟩ := Option.ne_none_iff_exists'.mp hd'
  refine table_mem hd hu' (mem_applied.mpr ?_) ((order heq).2.1.trans (order heq).2.2)
  rcases dynasty_marked.within_one hd heq hu' (by omega) with h | ⟨σ, σ', h, hne⟩
  · exact Or.inr (by rw [h])
  · -- one rotation later the table is the previous one
    have h' := ((rotate_cases q.2 σ σ').resolve_left fun e => hne (h.trans e.1)).2
    exact Or.inl (by rw [h]; exact (congrArg Counts.previous h').symm)

/-- What the counts have reached `k` rounds after a chain with `R` requests. -/
private def Reached (R : Nat) (T : Counts) (k : Nat) : Prop :=
  (1 ≤ k → R ≤ T.next) ∧ (2 ≤ k → R ≤ T.current) ∧ (3 ≤ k → R ≤ T.previous)

private theorem Reached.extend {c d h : List (FGBlock gp.n)} (hc : c <+: d) (hd : d <+: h) {k : Nat}
    {p q : ChainState gp.n × Counts} (hp : dynasty.run gp d = some p)
    (hq : dynasty.run gp h = some q) (H : Reached (requests c).length p.2 k) :
    Reached (requests c).length q.2 k := by
  obtain ⟨t, rfl⟩ := hd
  induction t using List.reverseRecOn generalizing q with
  | nil => rw [List.append_nil, hp] at hq; exact Option.some.inj hq ▸ H
  | append_singleton t B ih =>
    rw [← List.append_assoc] at hq
    obtain ⟨r, hr, -, he⟩ := run_snoc hq
    obtain ⟨h1, h2, h3⟩ := ih hr
    obtain ⟨o1, o2, o3⟩ := order hr
    have hl := (requests_prefix (hc.trans ((List.prefix_append d t).trans
      (List.prefix_append _ [B])))).length_le
    change q.2 = r.2.rotate r.1 q.1 at he
    rcases rotate_cases r.2 r.1 q.1 with ⟨e, -⟩ | ⟨-, e⟩ <;> rw [he, e]
    · exact ⟨h1, h2, h3⟩
    · rw [dynasty.run_chain gp _ q hq]
      exact ⟨fun _ => hl, fun h => h1 (by omega), fun h => h2 (by omega)⟩

private theorem reached {c d : List (FGBlock gp.n)} {k : Nat} (h : Handoffs dynasty gp c k d) :
    ∀ {p : ChainState gp.n × Counts}, dynasty.run gp d = some p →
      Reached (requests c).length p.2 k := by
  induction h with
  | zero => exact fun _ => ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
  | @round k d a Z s p q hH hs hda hp hq hh hF hslot ih =>
    intro p' hp'
    obtain rfl := Option.some.inj (hq.symm.trans hp')
    have hZ : a <+: a ++ [Z] := List.prefix_append a [Z]
    have h0 := ih hs
    -- a rotation after `d` moves everything on by one
    have key : ∃ b B r t, d <+: b ∧ b ++ [B] <+: a ++ [Z] ∧ dynasty.run gp b = some r ∧
        dynasty.run gp (b ++ [B]) = some t ∧
        t.2 = ⟨r.2.current, r.2.next, (requests t.1.chain).length, t.1.s⟩ := by
      obtain ⟨p', hp', -, he⟩ := run_snoc hq
      obtain rfl := Option.some.inj (hp.symm.trans hp')
      change q.2 = p.2.rotate p.1 q.1 at he
      rcases rotate_cases p.2 p.1 q.1 with ⟨-, h⟩ | ⟨-, h⟩
      · -- no rotation at `Z`: then the last one came after the finalized block
        rcases dynasty_marked.between hda hs hp with
          ⟨-, h1⟩ | ⟨-, b, B, r, t, h1, h2, h3, h4, -, h5, h6, -⟩
        · refine absurd ⟨hh, hF, ?_⟩ h
          have := dynasty_marked.mark_le hs
          rw [dynasty.run_chain gp _ q hq, h1]
          omega
        · change t.2 = r.2.rotate r.1 t.1 at h5
          exact ⟨b, B, r, t, h1, h2.trans hZ, h3, h4, h5.trans
            ((rotate_cases r.2 r.1 t.1).resolve_left fun h => h6 (h5.trans h.1)).2⟩
      · exact ⟨a, Z, p, q, hda, List.prefix_rfl, hp, hq, he.trans h⟩
    obtain ⟨b, B, r, t, h1, h2, h3, h4, h5⟩ := key
    obtain ⟨i1, i2, i3⟩ := h0.extend hH.prefix h1 hs h3
    have hcb := hH.prefix.trans h1
    refine Reached.extend (hcb.trans (List.prefix_append b [B])) h2 h4 hq ?_
    rw [h5, dynasty.run_chain gp _ t h4]
    exact ⟨fun _ => (requests_prefix (hcb.trans (List.prefix_append b [B]))).length_le,
      fun h => i1 (by omega), fun h => i2 (by omega)⟩

/-- **Dynasties settle in three rounds.** -/
theorem dynasty_settles : dynasty.Settles 3 := by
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

end Consensus.Goldilocks.DynastyRule
end
