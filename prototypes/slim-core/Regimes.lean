import Slim.Occurs
import Checks
import Bridge
import ConsensusLean.Spec.Correct
/-! # The regimes and the guarantees, carried to the new core

`rho` is a run of the new core and `old` is the same run read as one of today's, at the second delay
`X`. If `rho` is sleepy in the new sense, `old` is sleepy in today's at any `X` past the horizon; if
`rho` is healthy, `old` is healthy at `X = slowDelay · Δ`. Today's guarantees for `old` are then the new
ones for `rho`. `Tokens` isolates what the vote authentication must supply. -/
open Consensus.Model (VoteIO Obj Msg)
namespace Slim.Bridge

variable {V : Type} [Fintype V] [DecidableEq V] {O : Consensus.OutputSchema} {W : Slim.World V}
  {F : Consensus.Model.ProtocolFamily O} {X : Time} {hX : 0 < X}
  {io : (pub : Slim.Public) → Fin pub.n → Slim.Membership pub.n (F (pub.at X hX)).Role (F (pub.at X hX)).Body →
    VoteIO (F (pub.at X hX)).Token (F (pub.at X hX)).Role (F (pub.at X hX)).VoteData pub.n}

/-- Vote authentication for today's reading of `rho`: what each node is given, and today's binding. -/
structure Tokens (rho : Slim.Run (family F X hX io) W) where
  issue : Fin (Fintype.card V) × (F (W.pub.at X hX)).Role × (F (W.pub.at X hX)).VoteData →
    (F (W.pub.at X hX)).Token
  verify : Fin (Fintype.card V) × (F (W.pub.at X hX)).Role × (F (W.pub.at X hX)).VoteData →
    (F (W.pub.at X hX)).Token → Bool
  io_eq : ∀ v, (run rho issue verify).voteIO v = io W.pub (rho.key.symm v) (rho.membership v)
  sound : (run rho issue verify).VoteVerification

variable (rho : Slim.Run (family F X hX io) W) (T : Tokens rho)

/-- `rho`, read as one of today's runs. -/
abbrev Tokens.old {rho : Slim.Run (family F X hX io) W} (T : Tokens rho) :
    Consensus.Model.Run F (env W X hX) := run rho T.issue T.verify

variable (hF : ∀ pub : Slim.Public, Redundant (F (pub.at X hX))) (hs : rho.Scheduled)

section Reads
include hF hs

theorem nodes_eq (i : Nat) (v : V) : rho.nodes i v = node (T.old.stateBefore i v) :=
  (engines_agree rho T.issue T.verify hF T.io_eq (fun e he => (hs.inside e he).1) hs.awake i).1 v

theorem sentAt_eq (i : Nat) : rho.sentAt i = T.old.releasesAt i :=
  (engines_agree rho T.issue T.verify hF T.io_eq (fun e he => (hs.inside e he).1) hs.awake i).2

theorem read_eq (g : O.Id) (v : V) (i : Nat) : rho.read g v i = T.old.readIdx g v i :=
  congrArg (fun n : Slim.Node (family F X hX io W.pub) => (F (W.pub.at X hX)).out g n.st)
    (nodes_eq rho T hF hs i v)

theorem view_eq (v : V) (i : Nat) : rho.View v i = T.old.ViewIdx v i :=
  congrArg (fun n : Slim.Node (family F X hX io W.pub) =>
    {o | o ∈ Slim.closure (P := family F X hX io W.pub) n.seen}) (nodes_eq rho T hF hs i v)

end Reads

theorem event_get (i : Nat) : T.old.events[i]? = rho.events[i]?.map event := List.getElem?_map ..

theorem cutTime_eq (i : Nat) : rho.cutTime i = T.old.cutTime i := by
  cases i with
  | zero => rfl
  | succ i =>
    unfold Slim.Run.cutTime Consensus.Model.Run.cutTime
    simp only [event_get rho T]
    cases rho.events[i]? with
    | none => rfl
    | some e => cases e <;> rfl

theorem received_iff (w : V) (o : rho.Object) (t : Time) :
    rho.Received w o t ↔ T.old.receives w o t := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := List.getElem?_of_mem h
    exact ⟨i, by rw [event_get rho T, hi]; rfl⟩
  · rintro ⟨i, hi⟩
    rw [event_get rho T] at hi
    cases he : rho.events[i]? with
    | none => rw [he] at hi; cases hi
    | some e =>
      rw [he] at hi
      cases e with
      | deliver v o' t' => cases hi; exact List.mem_of_getElem? he
      | tick v t' => cases hi
      | restart v t' => cases hi

include hF hs in
theorem sent_iff (v : V) (o : rho.Object) (t : Time) : rho.Sent v o t ↔ T.old.releases v o t := by
  constructor
  · rintro ⟨i, e, he, rfl, rfl, ho⟩
    rw [sentAt_eq rho T hF hs] at ho
    refine ⟨i, ?_, ho⟩
    have hi : T.old.events[i]? = some (event e) := by rw [event_get rho T, he]; rfl
    cases e with
    | tick v t => exact Or.inl hi
    | deliver v o' t => exact Or.inr ⟨o', hi⟩
    | restart v t =>
      have : T.old.releasesAt i = [] := by
        unfold Consensus.Model.Run.releasesAt; rw [hi]; rfl
      rw [this] at ho; cases ho
  · rintro ⟨i, hi, ho⟩
    rw [← sentAt_eq rho T hF hs] at ho
    rcases hi with hi | ⟨o', hi⟩ <;>
    · rw [event_get rho T] at hi
      cases he : rho.events[i]? with
      | none => rw [he] at hi; cases hi
      | some e =>
        rw [he] at hi
        cases e <;> cases hi
        exact ⟨i, _, he, rfl, rfl, ho⟩

include hF hs in
theorem holds_iff (w : V) (o : rho.Object) (d : Time) :
    rho.Holds w o d ↔ Consensus.CommLog.Held T.old.point T.old.log w o d := by
  unfold Slim.Run.Holds Consensus.CommLog.Held
  refine exists_congr fun t => and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  exact or_congr (sent_iff rho T hF hs w o t) (received_iff rho T w o t)

include hF hs in
theorem sent_nonneg {v : V} {o : rho.Object} {t : Time} (h : T.old.releases v o t) : 0 ≤ t := by
  obtain ⟨i, e, he, -, rfl, -⟩ := (sent_iff rho T hF hs v o t).2 h
  exact (hs.inside e (List.mem_of_getElem? he)).1

/-! ## Validity -/

include hF in
/-- A valid run of the new core is a valid execution of today's. -/
theorem valid_to (hv : rho.Valid) : T.old.ExecutionValid := by
  have hs := hv.toScheduled
  have mem : ∀ {e}, e ∈ T.old.events ↔ ∃ e' ∈ rho.events, event e' = e := by
    intro e; exact List.mem_map
  have inj : Function.Injective (event (V := V) (X := rho.Object)) := by
    intro a b h; cases a <;> cases b <;> cases h <;> rfl
  refine ⟨hs.horizon_nonneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, T.sound, ?_⟩
  · refine List.pairwise_map.2 (hs.sorted.imp ?_)
    intro a b h; cases a <;> cases b <;> exact h
  · exact hs.nodup.map inj
  · intro e he; obtain ⟨e', he', rfl⟩ := mem.1 he
    have := hs.inside e' he'; cases e' <;> exact this
  · intro e he; obtain ⟨e', he', rfl⟩ := mem.1 he
    have := hs.honest e' he'; cases e' <;> exact this
  · intro v t h0 h1 h2 h3
    exact mem.2 ⟨_, hs.ticks v t h0 h1 h2 h3, rfl⟩
  · intro v t he; obtain ⟨e', he', h⟩ := mem.1 he
    have := hs.awake e' he'; cases e' <;> cases h; exact this
  · intro v o t he; obtain ⟨e', he', h⟩ := mem.1 he
    have := hs.awake e' he'; cases e' <;> cases h; exact this
  · intro v t he; obtain ⟨e', he', h⟩ := mem.1 he
    have h1 := hs.inside e' he'; have h2 := hs.honest e' he'
    cases e' <;> cases h; exact (hs.restarts v t h1.1 h1.2 h2).1 he'
  · intro v t h0 h1 h2 h3
    exact mem.2 ⟨_, (hs.restarts v t h0.le h1 h2).2 ⟨h0, h3⟩, rfl⟩
  · intro i w o t hi o' ho' u hu hh
    rw [event_get rho T] at hi
    cases he : rho.events[i]? with
    | none => rw [he] at hi; cases hi
    | some e =>
      rw [he] at hi
      cases e with
      | tick v t' => cases hi
      | restart v t' => cases hi
      | deliver v o₁ t' =>
        cases hi
        obtain ⟨j, e, hj, hej, hn, hsent⟩ := hv.unforgeable i _ _ _ he o' ho' u hu hh
        rw [sentAt_eq rho T hF hs] at hsent
        have hje : T.old.events[j]? = some (event e) := by rw [event_get rho T, hej]; rfl
        subst hn
        cases e with
        | tick v s => exact ⟨j, s, hj, Or.inl hje, hsent⟩
        | deliver v o₂ s => exact ⟨j, s, hj, Or.inr ⟨o₂, hje⟩, hsent⟩
        | restart v s =>
          have : T.old.releasesAt j = [] := by
            unfold Consensus.Model.Run.releasesAt; rw [hje]; rfl
          rw [this] at hsent; cases hsent
  · intro r
    have key : ∀ q : Consensus.Model.SelSpec (Fintype.card V),
        (selSpec q).Admits (rho.sel r) → q.Admits (rho.sel r) := by
      intro q; cases q <;> exact id
    exact key _ (hv.selected r)
  · intro i w o t hi o' ho' k r ha hb
    exact hv.credentials w o t ((received_iff rho T w o t).2 ⟨i, hi⟩) o' ho' hb k r ha

/-! ## The network -/

include hF hs in
/-- One class of messages, at one bound. -/
theorem arrives_to {C : rho.Object → Prop} {D g cut : Time} (h : rho.Arrives C D g cut) :
    Slim.Checks.Owed T.old.point T.old.log C (fun a => max a g + D - 1) cut := by
  intro v m t hsent hv hC w a hta hcut hhor hw haw
  exact (holds_iff rho T hF hs w m _).1
    (h v m t ((sent_iff rho T hF hs v m t).2 hsent) hv hC w a hta hcut hhor hw haw)

include hF hs in
/-- Synchrony after `g`, with anything at all known of the slow messages. -/
theorem sync_to {g cut : Time} (h : rho.SyncAfter g cut) {dl : Time → Time}
    (hslow : Slim.Checks.Owed T.old.point T.old.log T.old.log.fgAtt dl cut) :
    T.old.log.Delivers T.old.point (fun a => max a g + W.Δ - 1) dl cut :=
  ⟨arrives_to rho T hF hs h.1, hslow, fun u x τ h0 h1 h2 h3 w a h4 h5 h6 h7 h8 =>
    h.2 u x τ h0 h1 h2 h3 w a h4 h5 h6 h7 h8⟩

include hF hs in
/-- **Nothing is owed for slow messages** when the second delay is past the horizon. -/
theorem nothing_owed (h : W.horizon + 1 < X) {g : Time} (hg : 0 ≤ g) (cut : Time) :
    Slim.Checks.Owed T.old.point T.old.log T.old.log.fgAtt (fun a => max a g + X - 1) cut := by
  intro v m t hsent _ _ w a hta _ hh
  exfalso
  have h1 : max a g + X - 1 ≤ W.horizon := hh
  have h2 : g ≤ max a g := le_max_right a g
  linarith

include hF hs in
theorem psync_to (h : W.horizon + 1 < X) {g : Time} (hg : 0 ≤ g) (hsync : rho.SyncAfter g W.horizon) :
    T.old.log.PSync T.old.point g :=
  sync_to rho T hF hs hsync (nothing_owed rho T hF hs h hg W.horizon)

include hF hs in
theorem syncUntil_to (h : W.horizon + 1 < X) {b : Time} (hsync : rho.SyncAfter 0 b) :
    T.old.log.SyncUntil T.old.point b := by
  have hd := sync_to rho T hF hs hsync (nothing_owed rho T hF hs h le_rfl b)
  have hm : ∀ a : Time, 0 ≤ a → max a 0 = a := fun a ha => max_eq_left ha
  refine ⟨fun v m t h1 h2 h3 w a h4 => ?_, fun v m t h1 h2 h3 w a h4 => ?_,
    fun u x τ h0 h1 h2 h3 w a h4 => ?_⟩
  · have := hd.msgs v m t h1 h2 h3 w a h4
    simp only [hm a ((sent_nonneg rho T hF hs h1).trans h4)] at this; exact this
  · have := hd.fgAtts v m t h1 h2 h3 w a h4
    simp only [hm a ((sent_nonneg rho T hF hs h1).trans h4)] at this; exact this
  · have := hd.txs u x τ h0 h1 h2 h3 w a h4
    simp only [hm a (h0.trans h4)] at this; exact this

/-! ## Leaders, numbers and participation -/

/-- Today's leaders, for the new core. -/
abbrev lead (LO : Consensus.Model.Leaders F) : Slim.Leaders (family F X hX io) where
  slotLen pub := (LO.grid (pub.at X hX)).slotLen
  slotLen_pos pub := (LO.grid (pub.at X hX)).slotLen_pos
  role pub s := LO.role (pub.at X hX) s
  committee pub t := LO.committee (pub.at X hX) t

/-- Today's numbers, for the new core. -/
abbrev params {Idx : Type} (P : Consensus.Params Idx) : Slim.Params Idx where
  catchUp := P.catchUp
  θ := P.θ
  β := P.β
  βK := P.βK
  α := P.α
  lag := P.lag
  budget := P.budget
  η := P.η
  recovery := P.recovery
  heal c i := P.heal (cap c) i
  latency c i := P.latency (cap c) i
  slowDelay := P.fgDelay
  ahead := P.ahead
  committeeAhead := P.committeeAhead

/-- Today's advertised contract, for the new core. -/
abbrev advert (K : Consensus.Advert) : Slim.Advert where
  Idx := K.Idx
  idx_nonempty := K.idx_nonempty
  params := params K.params
  leaders c i :=
    let ρ := K.progress (cap c) i
    ⟨ρ.pattern.offsets, ρ.pattern.nonempty, ρ.gap, ρ.hold⟩

variable (LO : Consensus.Model.Leaders F) (K : Consensus.Advert)

section Committee
omit [DecidableEq V]
theorem new_none {O : Slim.OutputSchema} {F : Slim.ProtocolFamily O} (rho : Slim.Run F W)
    (L : Slim.Leaders F) {t : Time} (h : L.committee W.pub t = none) :
    Slim.committee L rho t = Finset.univ := by unfold Slim.committee; rw [h]
theorem new_some {O : Slim.OutputSchema} {F : Slim.ProtocolFamily O} (rho : Slim.Run F W)
    (L : Slim.Leaders F) {t : Time} {r : (F W.pub).Role} (h : L.committee W.pub t = some r) :
    Slim.committee L rho t = (rho.sel r).map rho.key.toEmbedding := by unfold Slim.committee; rw [h]
theorem old_none {E : Consensus.Env V} (rho : Consensus.Model.Run F E)
    (L : Consensus.Model.Leaders F) {t : Time}
    (h : L.committee (Consensus.Model.pubOf E) t = none) :
    Consensus.committee L rho t = Finset.univ := by unfold Consensus.committee; rw [h]
theorem old_some {E : Consensus.Env V} (rho : Consensus.Model.Run F E)
    (L : Consensus.Model.Leaders F) {t : Time} {r : (F (Consensus.Model.pubOf E)).Role}
    (h : L.committee (Consensus.Model.pubOf E) t = some r) :
    Consensus.committee L rho t = (rho.sel r).map rho.key.toEmbedding := by
  unfold Consensus.committee; rw [h]
end Committee

theorem committee_eq (t : Time) :
    Slim.committee (lead LO) rho t = Consensus.committee LO T.old t := by
  cases h : LO.committee (W.pub.at X hX) t with
  | none => exact (new_none rho _ h).trans (old_none T.old LO h).symm
  | some r => exact (new_some rho _ h).trans (old_some T.old LO h).symm

/-- The participation bound of the new core is today's. -/
theorem majority_iff (θ : ℚ) (η c d : Time) (K : Time → Finset V) (t : Time) :
    W.Majority θ η c d (K t) t ↔ Slim.Checks.Majority T.old.point θ η c d K t := by
  classical
  have hready : ({v ∈ K t | v ∉ W.faulty (W.ahead d t) ∧ W.AwakeOn v (max 0 (t - c - 1)) t} : Finset V) =
      (T.old.point.retain (T.old.point.lookAhead d t)).readyAt c t ∩ K t := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_inter, Consensus.EnvPoint.readyAt, Finset.mem_univ,
      true_and]
    exact and_comm
  have hbad : K t ∩ W.faulty (W.ahead d t) =
      (T.old.point.retain (T.old.point.lookAhead d t)).faultyAt t ∩ K t := Finset.inter_comm _ _
  have hrecent : ({v ∈ K t | v ∉ W.faulty (W.ahead d t) ∧ 0 < η ∧
        ∃ u, max 0 (t - η) ≤ u ∧ u ≤ t ∧ W.awake v u = true} : Finset V) =
      (if η ≤ 0 then ∅ else
        (T.old.point.retain (T.old.point.lookAhead d t)).awakeIn (max 0 (t - η)) t) ∩ K t := by
    by_cases h : η ≤ 0
    · rw [ite_eq_left h]
      ext v; simp [not_lt.2 h]
    · rw [ite_eq_right h]
      ext v
      simp only [Finset.mem_filter, Finset.mem_inter, Consensus.EnvPoint.awakeIn, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨h1, h2, -, u, h3, h4, h5⟩; exact ⟨⟨u, h3, h4, h2, h5⟩, h1⟩
      · rintro ⟨⟨u, h3, h4, h2, h5⟩, h1⟩; exact ⟨h1, h2, not_le.1 h, u, h3, h4, h5⟩
  unfold Slim.World.Majority Slim.Checks.Majority
  simp only [hready, hbad, hrecent]
  rw [← Finset.union_inter_distrib_right, ← Finset.union_inter_distrib_right]

/-- The leaders of the new core are today's. -/
theorem ledOn_iff (c : Slim.Capability) (i : K.Idx) (a b : Time) :
    Slim.LedOn (lead LO) (advert K) rho c i a b ↔ Consensus.LedOn LO K T.old (cap c) i a b := by
  unfold Slim.LedOn Consensus.LedOn Consensus.Blocks.PatternRecurrence
  simp only [le_min_iff]
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  constructor
  · intro h h1 h2
    obtain ⟨s, h3, h4, h5⟩ := h ⟨h1, h2⟩
    refine ⟨s, h3, h4, fun j hj => ?_⟩
    obtain ⟨hne, hv⟩ := h5 j hj
    exact ⟨Finset.map_nonempty.1 hne, fun k hk => hv _ (Finset.mem_map_of_mem _ hk)⟩
  · rintro h ⟨h1, h2⟩
    obtain ⟨s, h3, h4, h5⟩ := h h1 h2
    refine ⟨s, h3, h4, fun j hj => ?_⟩
    obtain ⟨hne, hv⟩ := h5 j hj
    refine ⟨Finset.map_nonempty.2 hne, fun v hv' => ?_⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hv'
    exact hv k hk

/-! ## The regimes -/

include hF hs in
/-- **Sleepy**, at any second delay past the horizon. -/
theorem sleepy_to [Nonempty V] (h : W.horizon + 1 < X)
    (hr : Slim.Sleepy (lead LO) (advert K) rho) : Consensus.Sleepy LO K T.old := by
  refine ⟨psync_to rho T hF hs h le_rfl hr.1, ?_, ?_⟩
  · rw [Slim.Checks.sleepy_iff]
    exact fun t h0 h1 => (majority_iff rho T _ _ _ _ (fun _ => Finset.univ) t).1 (hr.2 t h0 h1).1
  · rw [Slim.Checks.committee_iff]
    intro t h0 h1
    refine (majority_iff rho T _ _ _ _ (Consensus.committee LO T.old) t).1 ?_
    rw [← committee_eq rho T LO]
    exact (hr.2 t h0 h1).2

include hF hs in
/-- **Healthy**, at the second delay `slowDelay · Δ`. -/
theorem healthy_to (h : X = ((K.params.fgDelay : Nat) : Time) * W.Δ) (g : Time)
    (hr : Slim.Healthy (lead LO) (advert K) rho g) : Consensus.Healthy LO K T.old g := by
  obtain ⟨hsync, hslow, hfew, hall⟩ := hr
  refine ⟨?_, ⟨hfew, fun v t h0 h1 h2 => (hall t h0 h1).1 v h2⟩, h.le, fun t h0 h1 h2 => ?_⟩
  · have hslow' := arrives_to rho T hF hs hslow
    have hD : Slim.delays rho ((K.params.fgDelay : Nat)) = X := h.symm
    refine sync_to rho T hF hs hsync ?_
    change Slim.Checks.Owed _ _ _ (fun a => max a g + Slim.delays rho (K.params.fgDelay : Nat) - 1) _
      at hslow'
    rw [hD] at hslow'
    exact hslow'
  · rw [← committee_eq rho T LO] at h2 ⊢
    exact (hall t h0 h1).2 h2

include hF hs in
/-- **Outage**, at any second delay past the horizon. -/
theorem outage_to [Nonempty V] (h : W.horizon + 1 < X) (A b₀ b₁ : Time)
    (hr : Slim.Outage (lead LO) (advert K) rho A b₀ b₁) : Consensus.Outage LO K T.old A b₀ b₁ := by
  obtain ⟨htimes, h0, h1, hpart⟩ := hr
  have hb : 0 ≤ b₁ := by
    obtain ⟨h2, h3, h4, -⟩ := htimes
    have : 0 ≤ Slim.delays rho K.params.lag := mul_nonneg (Int.natCast_nonneg _) W.Δ_pos.le
    have h3' : A + Slim.delays rho K.params.lag ≤ b₀ := h3
    linarith
  refine ⟨htimes, ⟨syncUntil_to rho T hF hs h h0, psync_to rho T hF hs h hb h1⟩, ?_, ?_⟩
  · rw [Slim.Checks.population_iff]
    exact fun t h2 h3 =>
      (majority_iff rho T _ _ _ _ (fun _ => Finset.univ) t).1 (hpart t h2 h3).1
  · intro δ h2 h3
    rw [Slim.Checks.committee_iff]
    intro t h4 h5
    refine (majority_iff rho T _ _ _ _
      (fun t => Consensus.committee LO T.old (max 0 (t - δ))) t).1 ?_
    rw [← committee_eq rho T LO]
    exact (hpart t h4 h5).2 δ h2 h3

/-! ## The guarantees -/

theorem lastCut_eq (t : Time) : rho.lastCut t = (Consensus.reads T.old).endCut t := by
  unfold Slim.Run.lastCut Consensus.Trace.endCut
  have h : rho.events.length = T.old.events.length := (List.length_map ..).symm
  rw [h]
  simp only [cutTime_eq rho T]
  rfl

theorem cutFrom_iff (a : Time) (i : Nat) :
    Slim.CutFrom rho a i ↔ (Consensus.reads T.old).InCuts a i := by
  unfold Slim.CutFrom Consensus.Trace.InCuts
  rw [cutTime_eq rho T]
  exact and_congr (by rw [show (Consensus.reads T.old).cuts = rho.events.length from
    List.length_map ..]) Iff.rfl

include hF hs in
theorem safe_of (g : O.Id) (a : Time)
    (h : (Consensus.reads T.old).ReadySafe (Consensus.delays T.old K.params.catchUp) g a) :
    Slim.Safe (advert K) rho g a := by
  constructor
  · intro v i j hij h1 h2 h3 h4
    rw [cutTime_eq rho T] at h3 h4
    rw [read_eq rho T hF hs, read_eq rho T hF hs]
    exact h.2 v i j ((cutFrom_iff rho T a i).1 h1) hij ((cutFrom_iff rho T a j).1 h2) h3 h4
  · intro u v i j h1 h2 h3 h4
    rw [cutTime_eq rho T] at h3 h4
    rw [read_eq rho T hF hs, read_eq rho T hF hs]
    exact h.1 u v i j ((cutFrom_iff rho T a i).1 h1) ((cutFrom_iff rho T a j).1 h2) h3 h4

include hF hs in
theorem live_of (g : O.Id) (a D : Time)
    (h : (Consensus.reads T.old).TxLive (Consensus.delays T.old K.params.catchUp) g a D) :
    Slim.Live (advert K) rho g a D := by
  intro x t t' h1 h2 h3 v h4
  rw [read_eq rho T hF hs, lastCut_eq rho T]
  exact h x t t' h1 h2 h3 v h4

include hF hs in
theorem collision_of (h : T.old.HashCollision) : rho.HashCollision := by
  obtain ⟨x, y, hne, ⟨o, ⟨v, i, h1, h2, h3⟩, hx⟩, ⟨o', ⟨v', i', h1', h2', h3'⟩, hy⟩, hh⟩ := h
  have hlen : T.old.events.length = rho.events.length := List.length_map ..
  have hcut : ∀ i, i ≤ rho.events.length → rho.cutTime i ≤ W.horizon := by
    intro i hi
    cases i with
    | zero => exact hs.horizon_nonneg
    | succ i =>
      have hlt : i < rho.events.length := hi
      have : rho.cutTime (i + 1) = (rho.events[i]).time := by
        change (rho.events[i]?.map Event.time).getD 0 = _
        rw [List.getElem?_eq_getElem hlt]; rfl
      rw [this]; exact (hs.inside _ (List.getElem_mem hlt)).2
  have mk : ∀ (o : rho.Object) v i, i ≤ T.old.events.length →
      T.old.point.HonestAt v (T.old.cutTime i) → o ∈ T.old.ViewIdx v i →
      o ∈ rho.Evidence W.horizon := by
    intro o v i h1 h2 h3
    rw [hlen] at h1
    refine ⟨v, i, h1, hcut i h1, ?_, ?_⟩
    · rw [cutTime_eq rho T]; exact h2
    · rw [view_eq rho T hF hs]; exact h3
  exact ⟨x, y, hne, hh, ⟨o, mk o v i h1 h2 h3, hx⟩, ⟨o', mk o' v' i' h1' h2' h3', hy⟩⟩

end Slim.Bridge
#print axioms Slim.Bridge.valid_to
#print axioms Slim.Bridge.sleepy_to
#print axioms Slim.Bridge.healthy_to
#print axioms Slim.Bridge.outage_to
#print axioms Slim.Bridge.safe_of
#print axioms Slim.Bridge.live_of
#print axioms Slim.Bridge.collision_of
