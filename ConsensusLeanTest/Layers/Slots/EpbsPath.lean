module
public import ConsensusLeanTest.Layers.Slots.EpbsRun
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.LogStep
public import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.NodeStep
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.IngestInd
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.CallLogFold
import ConsensusLean.Lemmas.Model.Objects
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.AC.CallFields
import ConsensusLean.Instances.EpbsGoldilocks.Lemmas.FGProjection.Trace

public section

/-! # One event of today's ePBS node, as a sequence of moves

A `Move` is what a node does with one component call, or without any: it notes receipts, takes an
attestation, takes or refuses a block, or makes another call of its chain. `event_path` says that
each event of a run is a sequence of moves (`Path`), whose calls are the log of the event. Proofs
about what a node has inside an event go by induction on it. -/

set_option linter.style.longLine false

namespace Consensus.Layers.Slots.EpbsRun

open Consensus EpbsGoldilocks CallLog

section
variable {ep : EpbsParams} {p : Model.Public} {hn : 0 < p.n}

/-- The same state but for proposal receipts and the input of the next proposal. -/
@[expose] def Quiet {n : Nat} (A A' : State n) : Prop := ∃ i s, A' = { A with proposalReceipts := i, input := s }

/-- The state with the votes that block `B` lists. -/
@[expose] noncomputable def listed {n : Nat} (A : State n) (B : Beacon n) : State n := { A with declarations := Function.update A.declarations B.root (declOf B) }

/-- **One move** of the node with key `k` at time `t`, and what it logs. `may` are the calls that it can make, beside those with a block. -/
inductive Move (may : (epbsAC (clock ep p hn)).Call → Prop) (k : Fin p.n) (t : Time) : NodeSt ep p hn → List (LogEntry (clock ep p hn)) → NodeSt ep p hn → Prop
  | quiet (N : NodeSt ep p hn) (A) (h : Quiet N.ac A) (hr : N.ac.proposalReceipts ⊆ A.proposalReceipts) : Move may k t N [] { N with ac := A }
  | record (N : NodeSt ep p hn) (g B a Λ) (h : a = (N.fg.attest N.record k B).map Prod.fst) : Move may k t N [⟨g, .fg (.attest B a), N.ac, N.ac⟩] { N with record := Λ }
  | attestation (N : NodeSt ep p hn) (g a) (h : a.WellFormed) : Move may k t N [⟨g, .fg (.attestation a), N.ac, N.ac⟩] { N with fg := N.fg.onAttestation a }
  | refused (N : NodeSt ep p hn) (g B) (h : Admits N B) (hf : N.fg.onBlock B = none) : Move may k t N [⟨g, .fg (.block B false), listed N.ac B, listed N.ac B⟩] { N with ac := listed N.ac B }
  | block (N : NodeSt ep p hn) (g B) (fg) (h : Admits N B) (hs : B.slot ≤ (clock ep p hn).slot t) (hf : N.fg.onBlock B = some fg)
      (hr : (B.slot, B.root) ∈ N.ac.proposalReceipts) : Move may k t N [⟨g, .fg (.block B true), listed N.ac B, listed N.ac B⟩, acEntry g k { N with ac := listed N.ac B, fg := fg } t (.block B)]
        (Goldilocks.Node.acCall k { N with ac := listed N.ac B, fg := fg } t (.block B)).1
  | call (N : NodeSt ep p hn) (g) (c : (epbsAC (clock ep p hn)).Call) (h : ∀ B, c ≠ .block B) (hc : may c) : Move may k t N [acEntry g k N t c] (Goldilocks.Node.acCall k N t c).1

/-- **Moves one after the other**, with their log. -/
inductive Path (may : (epbsAC (clock ep p hn)).Call → Prop) (k : Fin p.n) (t : Time) (N : NodeSt ep p hn) : List (LogEntry (clock ep p hn)) → NodeSt ep p hn → Prop
  | refl : Path may k t N [] N
  | tail {ℓ N₁ m N₂} (h : Path may k t N ℓ N₁) (s : Move may k t N₁ m N₂) : Path may k t N (ℓ ++ m) N₂

variable {may : (epbsAC (clock ep p hn)).Call → Prop} {k : Fin p.n} {t : Time} {N N' : NodeSt ep p hn} {ℓ : List (LogEntry (clock ep p hn))}

theorem Path.trans {ℓ' N₂} (h : Path may k t N ℓ N') (h' : Path may k t N' ℓ' N₂) : Path may k t N (ℓ ++ ℓ') N₂ := by
  induction h' with
  | refl => rw [List.append_nil]; exact h
  | tail _ s ih => rw [← List.append_assoc]; exact ih.tail s

theorem Path.one {m} (s : Move may k t N m N') : Path may k t N m N' := Path.refl.tail s

theorem Path.mono {may' : (epbsAC (clock ep p hn)).Call → Prop} (hm : ∀ c, may c → may' c) (h : Path may k t N ℓ N') : Path may' k t N ℓ N' := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail (by cases s <;> constructor <;> first | assumption | (apply hm; assumption))

/-- A move is a step of the node, or changes nothing of it but what a block lists. -/
theorem Move.inv {I : NodeSt ep p hn → Prop} (hI : NodeInv k I) (hd : ∀ N, I N → ∀ d, I { N with ac := { N.ac with declarations := d } }) {m} (s : Move may k t N m N') (h : I N) : I N' := by
  cases s with
  | quiet A hA =>
    obtain ⟨i, x, rfl⟩ := hA
    exact hI _ _ (.input _ x) (hI _ _ (.receipts _ i) h)
  | record g B a Λ => exact hI _ _ (.record _ Λ) h
  | attestation g a => exact hI _ _ (.attestation _ a) h
  | refused g B => exact hd _ h _
  | block g B fg hB hs hf =>
    have := hI _ _ (.block N t B hB) h
    have hs' : ¬ (clock ep p hn).toParams.slotOf t < B.slot := not_lt.2 hs
    unfold Goldilocks.Node.onBlock at this
    rw [ite_eq_right hs'] at this
    dsimp only at this
    rw [hf] at this
    exact this
  | call g c hc => exact hI _ _ (.call N t c hc) h

theorem Path.inv {I : NodeSt ep p hn → Prop} (hI : NodeInv k I) (hd : ∀ N, I N → ∀ d, I { N with ac := { N.ac with declarations := d } }) (h : Path may k t N ℓ N') (h0 : I N) : I N' := by
  induction h with
  | refl => exact h0
  | tail _ s ih => exact s.inv hI hd ih

/-- **Each logged call belongs to a move.** -/
theorem Path.split (h : Path may k t N ℓ N') {j e} (he : ℓ[j]? = some e) : ∃ ℓ₁ N₁ m N₂ ℓ₂ i, Path may k t N ℓ₁ N₁ ∧ Move may k t N₁ m N₂ ∧ Path may k t N₂ ℓ₂ N' ∧ ℓ = ℓ₁ ++ m ++ ℓ₂ ∧ j = ℓ₁.length + i ∧ m[i]? = some e := by
  induction h generalizing j with
  | refl => simp at he
  | @tail ℓ N₁ m N₂ h s ih =>
    rcases lt_or_ge j ℓ.length with hj | hj
    · rw [List.getElem?_append_left hj] at he
      obtain ⟨ℓ₁, M₁, m', M₂, ℓ₂, i, h1, h2, h3, rfl, h5, h6⟩ := ih he
      exact ⟨ℓ₁, M₁, m', M₂, ℓ₂ ++ m, i, h1, h2, h3.tail s, by simp, h5, h6⟩
    · rw [List.getElem?_append_right hj] at he
      exact ⟨ℓ, N₁, m, N₂, [], j - ℓ.length, h, s, .refl, by simp, by omega, he⟩

theorem Move.stored {m} (s : Move may k t N m N') : m.foldl (fun st e => stored st e.cut) N.fg = N'.fg := by
  cases s with
  | block g B fg hB hs hf =>
    change ((N.fg.onBlock B).getD N.fg) = fg
    rw [hf]; rfl
  | _ => rfl

/-- **The log of a path replays the finality part.** -/
theorem Path.stored (h : Path may k t N ℓ N') : ℓ.foldl (fun st e => stored st e.cut) N.fg = N'.fg := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    refine List.foldl_append.trans ?_
    rw [ih]
    exact s.stored

/-! ## Events -/

/-- The calls of these duties at time `T`: no restart, and a tick only if a duty is one. -/
@[expose] def During (D : Duty → Prop) (T : Time) (c : (epbsAC (clock ep p hn)).Call) : Prop := c ≠ .restart ∧ (c = .tick → D (.tick T))

/-- A call keeps the receipts. -/
theorem call_receipts {sp : Goldilocks.AC.ACParams} (k : Fin sp.n) (A : State sp.n) (Φ : Frame sp.n) (t : Time) (c : (epbsAC sp).Call) :
    ((epbsAC sp).step k A Φ t c).1.proposalReceipts = A.proposalReceipts := by
  classical
  cases c with
  | tick =>
    change (AC.tick sp (eraseState A) (eraseFrame Φ) t k).1.proposalReceipts = _
    have reg : ∀ U, U = eraseState A ∨ U = AC.regular sp (eraseState A) (eraseFrame Φ) t (sp.slot t - 1) → U.proposalReceipts = A.proposalReceipts := by
      rintro U (rfl | rfl)
      exacts [rfl, AC.regular_receipts ..]
    exact AC.tick_ind sp (Q := fun R => R.1.proposalReceipts = A.proposalReceipts) rfl (fun _ => AC.tryHead_receipts ..) (fun _ U hU => reg U hU)
      fun _ U hU _ q v _ _ _ _ _ => (AC.receive_receipts sp { U with tallies := q :: U.tallies } t (.ptc v)).trans (reg U hU)
  | proposal =>
    obtain ⟨qs, e, -⟩ := AC.proposal_eq sp (A := eraseState A) (Φ := eraseFrame Φ) (t := t)
    change (AC.proposal sp (eraseState A) (eraseFrame Φ) t).1.proposalReceipts = _
    rw [e]; rfl
  | toFG | restart => rfl
  | message m => exact (AC.tryHead_receipts ..).trans ((AC.optimistic_receipts ..).trans (AC.receive_receipts ..))
  | block B => exact (AC.tryHead_receipts ..).trans ((AC.optimistic_receipts ..).trans (by split <;> rfl))

open Classical in
/-- **The block of an object is noted**, if the object is a signed block with a known digest. -/
@[expose] def Noted {n : Nat} (g : Nat) (R : List (Nat × Nat)) (o : Wire.Object n) (ds : List (Wire.Item n × Nat)) : Prop :=
  ∀ i k s dg, o.msg = .item i → o.auth = .signed k (.proposer s) → ds.lookup i = some dg → i.slot = s → (s, Wire.taggedRoot g dg) ∈ R

theorem Noted.mono {n g : Nat} {R R' : List (Nat × Nat)} {o : Wire.Object n} {ds} (h : Noted g R o ds) (hR : R ⊆ R') : Noted g R' o ds := fun i k s dg a b c d => hR (h i k s dg a b c d)

private theorem sub_of_eq {R R' : List (Nat × Nat)} (e : R = R') : R ⊆ R' := e ▸ List.Subset.refl _

/-- The receipts of a node. -/
private def got (L : Family.Local ep p) : List (Nat × Nat) := (L.node.ac : State p.n).proposalReceipts

/-- A node notes all blocks of an object before it takes one of them. -/
private theorem note_got (L : Family.Local ep p) (os : List (Wire.Object p.n)) (ds : List (Wire.Item p.n × Nat)) :
    got L ⊆ got (Family.noteProposals L os ds) ∧ ∀ o ∈ os, Noted ep.genesisRoot (got (Family.noteProposals L os ds)) o ds := by
  classical
  have one : ∀ (acc : List (Nat × Nat)) (o : Wire.Object p.n), let f := match o.auth, o.msg with
      | .signed _ (.proposer s), .item i => match ds.lookup i with
        | some d => if i.slot = s then acc.insert (s, Wire.taggedRoot ep.genesisRoot d) else acc
        | none => acc
      | _, _ => acc
      acc ⊆ f ∧ Noted ep.genesisRoot f o ds := by
    intro acc o
    dsimp only
    split
    · rename_i k s i ha hm
      split
      · rename_i d hd
        split
        · rename_i hs
          refine ⟨fun _ h => List.mem_insert_of_mem h, fun i' k' s' dg h1 h2 h3 _ => ?_⟩
          obtain rfl : i = i' := by rw [hm] at h1; injection h1
          obtain rfl : s = s' := by rw [ha] at h2; injection h2 with _ h2; injection h2
          obtain rfl : d = dg := Option.some.inj (hd.symm.trans h3)
          exact List.mem_insert_self
        · rename_i hs
          refine ⟨fun _ h => h, fun i' k' s' dg h1 h2 h3 h4 => (hs ?_).elim⟩
          obtain rfl : i = i' := by rw [hm] at h1; injection h1
          obtain rfl : s = s' := by rw [ha] at h2; injection h2 with _ h2; injection h2
          exact h4
      · rename_i hd
        refine ⟨fun _ h => h, fun i' k' s' dg h1 h2 h3 _ => ?_⟩
        obtain rfl : i = i' := by rw [hm] at h1; injection h1
        rw [hd] at h3; cases h3
    · rename_i hn
      exact ⟨fun _ h => h, fun i' k' s' dg h1 h2 _ _ => (hn _ _ _ h2 h1).elim⟩
  unfold got Family.noteProposals
  dsimp only
  generalize (L.node.ac : State p.n).proposalReceipts = acc
  induction os generalizing acc with
  | nil => exact ⟨fun _ h => h, nofun⟩
  | cons o os ih =>
    obtain ⟨h1, h2⟩ := one acc o
    obtain ⟨h3, h4⟩ := ih _
    exact ⟨fun _ h => h3 (h1 h), fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ (h2.mono h3)) (h4 x)⟩

/-- **What a node does in an event at time `T`**, up to its state `L`: a path from `N₀`. The blocks that still wait are noted. -/
private structure Trail (D : Duty → Prop) (T : Time) (k : Fin p.n) (N₀ : NodeSt ep p hn) (L : Family.Local ep p) (ℓ : List (LogEntry (clock ep p hn))) : Prop where
  key : L.key = k
  time : L.time = T
  path : Path (During D T) k T N₀ ℓ L.node
  wait : ∀ e ∈ L.pending, Noted ep.genesisRoot (got L) e.1 e.2

section Trail
variable {D : Duty → Prop} {T : Time} {k : Fin p.n} {N₀ : NodeSt ep p hn} {L : Family.Local ep p} {ℓ : List (LogEntry (clock ep p hn))}

private theorem Trail.ingest (h : Trail D T k N₀ L ℓ) {o : Wire.Object p.n} {ds : List (Wire.Item p.n × Nat)} (g) (ho : Noted ep.genesisRoot (got L) o ds) :
    Trail D T k N₀ (ingestLog L o ds g).1 (ℓ ++ (ingestLog L o ds g).2) ∧ got (ingestLog L o ds g).1 = got L := by
  obtain ⟨rfl, rfl, q, w⟩ := h
  refine ingestLog_cases (Q := fun U ℓ' => Trail D L.time L.key N₀ U (ℓ ++ ℓ') ∧ got U = got L) (fun _ => ?_) (fun _ _ pd hpd => ?_) (fun _ r => ?_) (fun _ m _ _ _ r => ?_) (fun _ a _ _ hw _ r => ?_) (fun hpass B d hc hs r c v => ?_)
  · rw [List.append_nil]; exact ⟨⟨rfl, rfl, q, w⟩, rfl⟩
  · rw [List.append_nil]
    exact ⟨⟨rfl, rfl, q, fun e he => ((hpd e).1 he).elim (w e) fun e' => e' ▸ ho⟩, rfl⟩
  · rw [List.append_nil]; exact ⟨⟨rfl, rfl, q, w⟩, rfl⟩
  · have e := call_receipts (sp := clock ep _ hn) L.key L.node.ac (Goldilocks.Node.frame L.node) L.time (.message m)
    exact ⟨⟨rfl, rfl, q.tail (.call _ g (.message m) nofun ⟨nofun, nofun⟩), fun x hx => (w x hx).mono (sub_of_eq e.symm)⟩, e⟩
  · exact ⟨⟨rfl, rfl, q.tail (.attestation _ g a hw), w⟩, rfl⟩
  · obtain ⟨i, x, s, dg, hi, ha, hd, rfl, hfresh, hs1, hs', ⟨P, env, hP, hbind, hE, hcar, hb⟩, hatt, rfl⟩ := hc
    have hr : (s, Wire.taggedRoot ep.genesisRoot dg) ∈ got L := ho i x s dg hi ha hd hs1
    subst hs1
    have hB : Admits (hn := hn) L.node (i.beacon ep.genesisRoot dg x) :=
      ⟨hfresh, hs'.symm, rfl, hatt, _, P, rfl, hP, hbind, fun he => by
        by_contra hr'
        exact hpass.ready ⟨i, x, _, env, hi, ha, hE, hcar, by rw [hP]; exact ⟨hb, he, hr'⟩⟩⟩
    have key : ∀ d, d = declOf (i.beacon ep.genesisRoot dg x) → let S := Family.declared { L with seen := o :: L.seen } (Function.update L.node.ac.declarations (i.beacon ep.genesisRoot dg x).root d)
        ∀ R, R = Goldilocks.Node.onBlock S.key S.node S.time (i.beacon ep.genesisRoot dg x) →
          Path (hn := hn) (During D L.time) L.key L.time N₀ (ℓ ++ entries S g R) R.1 ∧ (R.1.ac : State p.n).proposalReceipts = got L := by
      rintro d rfl S R rfl
      rcases onBlock_cases (S := S) hs with ⟨hf, e⟩ | ⟨fg, hf, e⟩ <;> rw [e]
      · exact ⟨q.tail (.refused _ g _ hB hf), rfl⟩
      · exact ⟨q.tail (.block _ g _ fg hB (not_lt.1 hs) hf hr), call_receipts (sp := clock ep _ hn) _ _ _ _ _⟩
    obtain ⟨k1, k2⟩ := key _ (declOf_eq _).symm _ rfl
    exact ⟨⟨rfl, rfl, k1, fun e he => (w e he).mono (sub_of_eq k2.symm)⟩, k2⟩

private theorem Trail.release (h : Trail D T k N₀ L ℓ) : Trail D T k N₀ (Family.release L) ℓ ∧ got (Family.release L) = got L := by
  obtain ⟨h1, h2, p, w⟩ := h
  unfold Family.release
  dsimp only
  split <;> exact ⟨⟨h1, h2, p, w⟩, rfl⟩

private theorem Trail.retry (n : Nat) : ∀ {L : Family.Local ep p} {ℓ : List (LogEntry (clock ep p hn))}, Trail D T k N₀ L ℓ →
    Trail D T k N₀ (retryLog n L).1 (ℓ ++ (retryLog n L).2) ∧ got (retryLog n L).1 = got L := by
  classical
  induction n with
  | zero => intro L ℓ h; rw [show (retryLog 0 L).2 = [] from rfl, List.append_nil]; exact ⟨h, rfl⟩
  | succ n ih =>
    intro L ℓ h
    unfold retryLog
    split
    · dsimp only; rw [List.append_nil]; exact ⟨h, rfl⟩
    · rename_i e he
      have h' : Trail D T k N₀ { L with pending := L.pending.erase e } ℓ := ⟨h.key, h.time, h.path, fun x hx => h.wait x (List.mem_of_mem_erase hx)⟩
      obtain ⟨h1, e1⟩ := h'.ingest (.retry e.1) (h.wait e (List.mem_of_find?_eq_some he))
      obtain ⟨h2, e2⟩ := h1.release
      obtain ⟨h3, e3⟩ := ih h2
      dsimp only
      rw [← List.append_assoc]
      exact ⟨h3, e3.trans (e2.trans e1)⟩

private theorem Trail.note (h : Trail D T k N₀ L ℓ) (os : List (Wire.Object p.n)) (ds : List (Wire.Item p.n × Nat)) : Trail D T k N₀ (Family.noteProposals L os ds) ℓ := by
  obtain ⟨h1, h2, q, w⟩ := h
  have hsub := (note_got L os ds).1
  refine ⟨h1, h2, ?_, fun e he => (w e he).mono hsub⟩
  have := q.tail (.quiet _ _ ⟨_, L.node.ac.input, rfl⟩ hsub)
  rwa [List.append_nil] at this

private theorem Trail.process (h : Trail D T k N₀ L ℓ) (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) (g) :
    Trail D T k N₀ (processLog L o ds g).1 (ℓ ++ (processLog L o ds g).2) := by
  have hn := (note_got L o.parts ds).2
  refine (foldLog_ind (L₀ := L) (I := fun U ℓ' => Trail D T k N₀ U ℓ' ∧ got U = got (Family.noteProposals L o.parts ds)) _ o.parts.reverse (fun U ℓ' x hx hU => ?_) ⟨h.note o.parts ds, rfl⟩).1
  obtain ⟨h1, e1⟩ := hU.1.ingest g ((hn x (List.mem_reverse.1 hx)).mono (sub_of_eq hU.2.symm))
  obtain ⟨h2, e2⟩ := h1.release
  obtain ⟨h3, e3⟩ := h2.retry (Family.release (ingestLog U x ds g).1).pending.length
  dsimp only
  rw [← List.append_assoc]
  exact ⟨h3, e3.trans (e2.trans (e1.trans hU.2))⟩

private theorem Trail.record (h : Trail D T k N₀ L ℓ) (o : Wire.Object p.n) (ds : List (Wire.Item p.n × Nat)) (d) :
    Trail D T k N₀ (recordOwnLog L o ds d).1 (ℓ ++ (recordOwnLog L o ds d).2) := by
  refine recordOwnLog_ind (Q := fun U ℓ' => Trail D T k N₀ U (ℓ ++ ℓ')) ((h.note [o] ds).ingest _ ((note_got L [o] ds).2 o List.mem_cons_self)).1 (fun U ℓ' h => h.release.1) fun n U ℓ' h => ?_
  rw [← List.append_assoc]
  exact (h.retry n).1

private theorem Trail.own (h : Trail D T k N₀ L ℓ) {U : Family.Local ep p} {d : Duty} {ℓ'} (s : OwnStep L U d ℓ') (hd : D d) (hT : DutyAt T d) : Trail D T k N₀ U (ℓ ++ ℓ') := by
  obtain ⟨rfl, rfl, p, w⟩ := h
  have keep : ∀ (c : (epbsAC (clock ep _ hn)).Call) (t : Time), got L ⊆ (((Goldilocks.Node.acCall (A := epbsAC (clock ep _ hn)) L.key L.node t c).1.ac : State _)).proposalReceipts := fun c t =>
    sub_of_eq (call_receipts (sp := clock ep _ hn) L.key L.node.ac _ t c).symm
  cases s with
  | tick t =>
    obtain rfl : t = L.time := hT t (.inl rfl)
    exact ⟨rfl, rfl, p.tail (.call _ _ .tick nofun ⟨nofun, fun _ => hd⟩), fun x hx => (w x hx).mono (keep .tick _)⟩
  | proposal => exact ⟨rfl, rfl, p.tail (.call _ _ .proposal nofun ⟨nofun, nofun⟩), fun x hx => (w x hx).mono (keep .proposal _)⟩
  | toFG => exact ⟨rfl, rfl, p.tail (.call _ _ .toFG nofun ⟨nofun, nofun⟩), w⟩
  | record Λ B => exact ⟨rfl, rfl, p.tail (.record _ _ B _ Λ rfl), w⟩
  | offer => rw [List.append_nil]; exact ⟨rfl, rfl, p, w⟩

private theorem Trail.drain (h : Trail D T k N₀ L ℓ) : Trail D T k N₀ { L with outbox := [], forwards := [] } ℓ := ⟨h.key, h.time, h.path, h.wait⟩

/-- From a state without the time of the event, which a delivery leaves, the receive duty sets it. -/
private theorem Trail.receive (h : Trail D T k N₀ { L with time := T, inbox := [] } ℓ) : Trail D T k N₀ (actLog L (.receive T)).1.1 (ℓ ++ (actLog L (.receive T)).2) :=
  Trail.drain (foldLog_ind (L₀ := L) (I := fun U ℓ' => Trail D T k N₀ U ℓ') (fun (u : Family.Local ep p) (x : Wire.Object p.n × List (Wire.Item p.n × Nat)) => processLog u x.1 x.2 (.duty (.receive T))) L.inbox
    (fun _ _ x _ h => h.process x.1 x.2 _) h)

private theorem Trail.act (h : Trail D T k N₀ L ℓ) {d : Duty} (hd : D d) (hT : DutyAt T d) : Trail D T k N₀ (actLog L d).1.1 (ℓ ++ (actLog L d).2) := by
  cases d with
  | retry => exact (h.retry _).1.drain
  | receive t =>
    obtain rfl : t = T := hT t (.inr rfl)
    exact Trail.receive ⟨h.key, rfl, h.path, h.wait⟩
  | tick t => exact (h.own (.tick L t) hd hT).drain
  | release => exact ((List.append_nil ℓ).symm ▸ h.release.1).drain
  | propose s =>
    have := h.own (.proposal L s) hd hT
    simp only [actLog]
    split <;> exact this
  | offer s =>
    simp only [actLog, Family.act]
    split
    · exact h.own (.offer L _ s) hd hT
    · rw [List.append_nil]; exact h
  | attest =>
    have hF := h.own (.toFG L) hd hT
    simp only [actLog]
    split
    · rw [List.append_nil]; exact h
    split
    · exact hF
    rename_i B _
    split <;> rename_i ha <;> rw [← List.append_assoc]
    · exact hF.own (.record { L with node := (Goldilocks.Node.acToFG L.node L.time).1 } _ B (by erw [ha]; rfl)) hd hT
    · exact hF.own (.record { L with node := (Goldilocks.Node.acToFG L.node L.time).1 } _ B (by erw [ha]; rfl)) hd hT

end Trail
end

variable {ep : EpbsParams} {V : Type} [Fintype V] [DecidableEq V] {r : (epbsSystem ep V).Run}

/-- The number of validators is positive. -/
theorem card_pos {V : Type} [Fintype V] (y : V) : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨y⟩

/-- The key of a node. -/
theorem key_atCut (y : V) (i : Nat) : (Reads.atCut r y i).key = r.2.ownKey y := FGProjection.RunCuts.key_stateBefore r.2 (card_pos y) i y

/-- The state of a node with other transactions for its next proposal. -/
@[expose] def withInput {sp : Goldilocks.AC.ACParams} (N : Goldilocks.NodeState (epbsAC sp)) (x : Nat) : Goldilocks.NodeState (epbsAC sp) := { N with ac := { (N.ac : State sp.n) with input := x } }

/-- The node of a local state. -/
@[expose] def nodeOf {p : Model.Public} (hn : 0 < p.n) (L : Family.Local ep p) : NodeSt ep p hn := L.node

section Engine
variable {E : Env V} {ρ : Model.Run (epbsFamily ep) E} {y : V} {T : Time} {D : Duty → Prop}

/-- All blocks that wait at a node are noted. -/
private def Waiting {p : Model.Public} (L : Family.Local ep p) : Prop := ∀ e ∈ L.pending, Noted ep.genesisRoot (got L) e.1 e.2

private theorem waiting_tick {p : Model.Public} {L : Family.Local ep p} (h : Waiting L) (t : Time) : Waiting (actLog L (.tick t)).1.1 := fun e he =>
  (h e he).mono (sub_of_eq (call_receipts (sp := Family.params L) L.key L.node.ac (Goldilocks.Node.frame L.node) t .tick).symm)

omit [DecidableEq V] in
private theorem trail_ind (hD : ∀ d, D d → DutyAt T d) (nd : EngineNode ep E) :
    EventInd ρ y D nd fun nd' _ ℓ _ => Trail (hn := Nat.zero_lt_of_lt nd.st.key.isLt) D T nd.st.key nd.st.node nd'.st ℓ where
  record _ _ _ c _ d h := h.record c _ d
  skip _ _ _ _ _ _ h := h
  act _ _ _ d hd h := h.act hd (hD d hd)
  gossip _ _ _ _ h := h

omit [DecidableEq V] in
/-- What a node does when it sends objects: it handles them itself. -/
private theorem release_path (hD : ∀ d, D d → DutyAt T d) (nd : EngineNode ep E) (hT : nd.st.time = T) (hw : Waiting nd.st) (d : Option Duty) (cs) :
    let u := releaseAllLog ρ y d nd cs
    Trail (hn := Nat.zero_lt_of_lt nd.st.key.isLt) D T nd.st.key nd.st.node u.1.1.st u.2 :=
  (trail_ind (ρ := ρ) (y := y) hD nd).releaseAll d cs nd [] [] ⟨rfl, hT, .refl, hw⟩

omit [DecidableEq V] in
/-- What a node does when it runs duties. -/
private theorem duties_path (hD : ∀ d, D d → DutyAt T d) (nd : EngineNode ep E) (hT : nd.st.time = T) (hw : Waiting nd.st) (ds : List Duty) (hds : ∀ d ∈ ds, D d) :
    let u := runDutiesLog ρ y nd ds
    Trail (hn := Nat.zero_lt_of_lt nd.st.key.isLt) D T nd.st.key nd.st.node u.1.1.st u.2 :=
  (trail_ind (ρ := ρ) (y := y) hD nd).duties ds hds ((nd, []), []) ⟨rfl, hT, .refl, hw⟩
end Engine

/-- What a tick does: first the call of the tick, and then the other duties. -/
private theorem tick_path (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat} {t : Time} (he : r.2.events[i]? = some (.tick y t)) (hw₀ : Waiting (Reads.atCut r y i)) :
    let hn := card_pos y
    let N : NodeSt ep (Model.pubOf r.1) hn := (Reads.atCut r y i).node
    let N' : NodeSt ep (Model.pubOf r.1) hn := (Reads.atCut r y (i + 1)).node
    (∃ x ℓ, eventLog r y i = acEntry (.duty (.tick t)) (r.2.ownKey y) (withInput N x) t .tick :: ℓ ∧
        Path (hn := hn) (fun c => c ≠ .restart ∧ c ≠ .tick) (r.2.ownKey y) t (Goldilocks.Node.acCall (r.2.ownKey y) (withInput N x) t .tick).1 ℓ N') ∧ Waiting (Reads.atCut r y (i + 1)) := by
  intro hn N N'
  have hx : r.2.StructuralValid := (show r.2.ExecutionValid from hv).toStructuralValid
  have hw : r.1.awake y t = true := hx.tick_awake _ _ (List.mem_of_getElem? he)
  have hkey := key_atCut (r := r) y i
  have hsel : r.2.ownKey y ∈ r.2.sel .localDuty := by
    rw [show r.2.sel .localDuty = Finset.univ from hx.selValid .localDuty]; exact Finset.mem_univ _
  -- the state after the duty of the tick
  let nd := r.2.stateBefore i y
  let start : EngineNode ep r.1 := ⟨(Model.protoOf (epbsFamily ep) r.1).clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩
  let nd₁ : EngineNode ep r.1 := ⟨(actLog start.st (.tick t)).1.1, start.seen⟩
  let rest := (if t > 0 ∧ t % (4 * r.1.ΔAC) = 0 then [Duty.propose (t / (4 * r.1.ΔAC)).toNat] else []) ++
      (if t % (4 * r.1.ΔAC) = 2 * r.1.ΔAC then [Duty.offer ((t / (4 * r.1.ΔAC)).toNat + 1)] else []) ++ [Duty.receive t, .release, .attest, .retry]
  let D : Duty → Prop := (· ∈ rest)
  have hD : ∀ d, D d → DutyAt t d ∧ ∀ u, d ≠ .tick u := by
    intro d hd
    simp only [D, rest, List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (⟨-, rfl⟩ | ⟨-, rfl⟩) | rfl | rfl | rfl | rfl
    all_goals exact ⟨fun u hu => by rcases hu with hu | hu <;> (first | (cases hu; rfl) | cases hu), nofun⟩
  have hD' := fun d hd => (hD d hd).1
  have w₁ : Waiting nd₁.st := waiting_tick (L := start.st) hw₀ t
  obtain ⟨k1, t1, p1, w1⟩ := release_path (ρ := r.2) (y := y) hD' nd₁ rfl w₁ (some (.tick t)) (r.2.signedCandidate y (.tick t) ((actLog start.st (.tick t)).1.2.map Wire.withRole))
  generalize h1 : releaseAllLog r.2 y (some (.tick t)) nd₁ (r.2.signedCandidate y (.tick t) ((actLog start.st (.tick t)).1.2.map Wire.withRole)) = b at k1 t1 p1 w1
  obtain ⟨k2, t2, p2, w2⟩ := duties_path (ρ := r.2) (y := y) hD' b.1.1 t1 w1 rest fun _ h => h
  generalize h2 : runDutiesLog r.2 y b.1.1 rest = u at k2 t2 p2 w2
  obtain ⟨-, -, p3, w3⟩ := release_path (ρ := r.2) (y := y) hD' u.1.1 t2 w2 none (Model.gossipCandidates (Model.protoOf (epbsFamily ep) r.1) u.1.1.st t)
  generalize hg : releaseAllLog r.2 y none u.1.1 (Model.gossipCandidates (Model.protoOf (epbsFamily ep) r.1) u.1.1.st t) = g at p3 w3
  have e1 : (Reads.atCut r y (i + 1)) = (tickLog r.2 nd y t).1.1.st := by
    unfold Reads.atCut
    rw [r.2.stateBefore_succ he, tickLog_state]
    simp only [Model.Run.step, Function.update_self]
    rfl
  have e2 : eventLog r y i = (tickLog r.2 nd y t).2 := by
    unfold eventLog
    simp only [he, ite_true]
    rfl
  have e3 : dutyStepLog r.2 y start (.tick t) = (b.1, (actLog start.st (.tick t)).2 ++ b.2) := by
    unfold dutyStepLog
    rw [← h1]
    exact ite_eq_left_of_eq_true _ _ (eq_true hsel)
  have e4 : tickLog r.2 nd y t =
      ((g.1.1, (b.1.2 ++ u.1.2) ++ g.1.2), ((actLog start.st (.tick t)).2 ++ b.2 ++ u.2) ++ g.2) := by
    unfold tickLog
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hw), show (Model.protoOf (epbsFamily ep) r.1).duties t = .tick t :: rest from rfl, runDutiesLog_cons]
    dsimp only
    rw [show dutyStepLog r.2 y (⟨(Model.protoOf (epbsFamily ep) r.1).clock nd.st t (Model.mempool r.2.inbox y t), nd.seen⟩ : EngineNode ep r.1) (.tick t) = _ from e3]
    dsimp only
    rw [h2, ← hg]
  have k0 : nd₁.st.key = r.2.ownKey y := hkey
  rw [k1, k0] at p2
  rw [k2, k1, k0] at p3
  rw [k0] at p1
  have p : Path (hn := hn) (During D t) (r.2.ownKey y) t nd₁.st.node (b.2 ++ u.2 ++ g.2) N' := by
    have e : N' = g.1.1.st.node := congrArg (nodeOf hn) (e1.trans (congrArg (fun x => x.1.1.st) e4))
    rw [e]
    exact (p1.trans p2).trans p3
  have q := p.mono (may' := fun c => c ≠ .restart ∧ c ≠ .tick) fun _ hc => ⟨hc.1, fun h => (hD _ (hc.2 h)).2 t rfl⟩
  have e6 : (nd₁.st.node : NodeSt ep (Model.pubOf r.1) hn) = (Goldilocks.Node.acCall (r.2.ownKey y) (withInput N (Blocks.encodeTxs (Model.mempool r.2.inbox y t))) t .tick).1 := by
    rw [← hkey]; rfl
  refine ⟨⟨Blocks.encodeTxs (Model.mempool r.2.inbox y t), _, ?_, e6 ▸ q⟩, ?_⟩
  swap
  · rw [show Reads.atCut r y (i + 1) = g.1.1.st from e1.trans (congrArg (fun x => x.1.1.st) e4)]
    exact w3
  have e5 : (actLog start.st (.tick t)).2 = [acEntry (.duty (.tick t)) (r.2.ownKey y) (withInput N (Blocks.encodeTxs (Model.mempool r.2.inbox y t))) t .tick] := by
    rw [← hkey]; rfl
  rw [e2, e4]
  dsimp only
  rw [e5]
  simp only [List.append_assoc]
  rfl

private theorem restart_path {y : V} {i : Nat} {t : Time} (he : r.2.events[i]? = some (.restart y t)) :
    eventLog r y i = [acEntry .restart (r.2.ownKey y) (Reads.atCut r y i).node t .restart] ∧ Reads.atCut r y (i + 1) = (Model.protoOf (epbsFamily ep) r.1).restart (r.2.ownKey y) (Reads.atCut r y i) t := by
  refine ⟨?_, ?_⟩
  · unfold eventLog
    simp only [he, ite_true]
    rfl
  · refine (congrArg (fun f => (f y).st) (r.2.stateBefore_succ he)).trans ?_
    simp only [Model.Run.step, Function.update_self]
    rfl

private theorem deliver_path (hv : (epbsSystem ep V).Valid r) {y : V} {i : Nat} {o} {t : Time} (he : r.2.events[i]? = some (.deliver y o t)) (hw₀ : Waiting (Reads.atCut r y i)) :
    Path (hn := card_pos y) (fun c => c ≠ .restart ∧ c ≠ .tick) (r.2.ownKey y) t (Reads.atCut r y i).node (eventLog r y i) (Reads.atCut r y (i + 1)).node ∧ Waiting (Reads.atCut r y (i + 1)) := by
  have hkey := key_atCut (r := r) y i
  let D : Duty → Prop := fun d => d = .receive t ∨ d = .release
  have hx : r.2.StructuralValid := (show r.2.ExecutionValid from hv).toStructuralValid
  have hD : ∀ d, D d → DutyAt t d ∧ ∀ u, d ≠ .tick u := by
    rintro d (rfl | rfl)
    all_goals exact ⟨fun u hu => by rcases hu with hu | hu <;> (first | (cases hu; rfl) | cases hu), nofun⟩
  have hsel : r.2.ownKey y ∈ r.2.sel ((Model.protoOf (epbsFamily ep) r.1).role (.receive t)) := by
    change r.2.ownKey y ∈ r.2.sel .localDuty
    rw [show r.2.sel .localDuty = Finset.univ from hx.selValid .localDuty]
    exact Finset.mem_univ _
  have ind := trail_ind (ρ := r.2) (y := y) (fun d hd => (hD d hd).1) (r.2.stateBefore i y)
  let start : EngineNode ep r.1 := ⟨(Model.protoOf (epbsFamily ep) r.1).process (r.2.stateBefore i y).st o (Model.digests (P := Model.protoOf (epbsFamily ep) r.1) r.2.hash o), (r.2.stateBefore i y).seen ++ [o]⟩
  have h₁ : Trail (hn := card_pos y) D t (r.2.stateBefore i y).st.key (r.2.stateBefore i y).st.node (dutyStepLog r.2 y start (.receive t)).1.1.st (dutyStepLog r.2 y start (.receive t)).2 := by
    unfold dutyStepLog
    dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hsel)]
    exact ind.releaseAll _ _ _ [] _ (Trail.receive (L := start.st) (ℓ := []) ⟨rfl, rfl, .refl, hw₀⟩)
  have h : Trail (hn := card_pos y) D t (r.2.stateBefore i y).st.key (r.2.stateBefore i y).st.node (deliverLog r.2 (r.2.stateBefore i y) y o t).1.1.st (deliverLog r.2 (r.2.stateBefore i y) y o t).2 := by
    unfold deliverLog
    exact ind.releaseAll none _ _ [] _ (ind.duties [.release] (fun d hd => .inr (List.mem_singleton.1 hd)) ((_, _), _) h₁)
  have p := h.path
  rw [show (r.2.stateBefore i y).st.key = r.2.ownKey y from hkey] at p
  have e1 : (Reads.atCut r y (i + 1)) = (deliverLog r.2 (r.2.stateBefore i y) y o t).1.1.st := by
    unfold Reads.atCut
    rw [r.2.stateBefore_succ he, deliverLog_state]
    simp only [Model.Run.step, Function.update_self]
    rfl
  have e2 : eventLog r y i = (deliverLog r.2 (r.2.stateBefore i y) y o t).2 := by
    unfold eventLog
    simp only [he, ite_true]
  rw [e2, e1]
  exact ⟨p.mono fun c hc => ⟨hc.1, fun h => (hD _ (hc.2 h)).2 t rfl⟩, h.wait⟩

/-- An event of another node changes nothing. -/
theorem event_other {y : V} {i : Nat} (h : ∀ ev, r.2.events[i]? = some ev → ev.node ≠ y) : eventLog r y i = [] ∧ Reads.atCut r y (i + 1) = Reads.atCut r y i := by
  unfold eventLog Reads.atCut
  cases he : r.2.events[i]? with
  | none =>
    refine ⟨rfl, ?_⟩
    unfold Model.Run.stateBefore
    rw [List.take_of_length_le (List.getElem?_eq_none_iff.1 he), List.take_of_length_le ((List.getElem?_eq_none_iff.1 he).trans (Nat.le_succ i))]
  | some ev =>
    have hy := h ev he
    rw [r.2.stateBefore_succ he]
    cases ev with
    | tick w t | deliver w o t | restart w t =>
      have hy : y ≠ w := fun e => hy e.symm
      exact ⟨ite_eq_right_of_eq_false _ _ (eq_false hy), congrArg Model.Node.st (Function.update_of_ne hy ..)⟩

/-- **All blocks that wait at a cut are noted.** -/
private theorem waiting_atCut (hv : (epbsSystem ep V).Valid r) (y : V) (i : Nat) : Waiting (Reads.atCut r y i) := by
  induction i with
  | zero => exact nofun
  | succ i ih =>
    by_cases hy : ∃ ev, r.2.events[i]? = some ev ∧ ev.node = y
    swap
    · rw [(event_other (r := r) (y := y) (i := i) fun ev he h => hy ⟨ev, he, h⟩).2]; exact ih
    obtain ⟨ev, he, rfl⟩ := hy
    cases ev with
    | tick w t => exact (tick_path hv he ih).2
    | deliver w o t => exact (deliver_path hv he ih).2
    | restart w t =>
      change Waiting (Reads.atCut r w (i + 1))
      rw [(restart_path he).2]; exact nofun

/-- **What node `y` does in event `i`**, if it is an event of this node.
* At a tick it first makes the call of the tick.
* When something is delivered, it handles this.
* When it wakes up, it only makes the call of the restart. -/
theorem event_path (hv : (epbsSystem ep V).Valid r) (y : V) {i : Nat} {ev} (he : r.2.events[i]? = some ev) (hy : ev.node = y) :
    let hn := card_pos y
    let N : NodeSt ep (Model.pubOf r.1) hn := (Reads.atCut r y i).node
    let N' : NodeSt ep (Model.pubOf r.1) hn := (Reads.atCut r y (i + 1)).node
    match ev with
    | .tick _ t => ∃ x ℓ, eventLog r y i = acEntry (.duty (.tick t)) (r.2.ownKey y) (withInput N x) t .tick :: ℓ ∧
        Path (hn := hn) (fun c => c ≠ .restart ∧ c ≠ .tick) (r.2.ownKey y) t (Goldilocks.Node.acCall (r.2.ownKey y) (withInput N x) t .tick).1 ℓ N'
    | .deliver _ _ t => Path (hn := hn) (fun c => c ≠ .restart ∧ c ≠ .tick) (r.2.ownKey y) t N (eventLog r y i) N'
    | .restart _ t => eventLog r y i = [acEntry .restart (r.2.ownKey y) N t .restart] ∧ N' = (Goldilocks.Node.acCall (r.2.ownKey y) N t .restart).1 := by
  intro hn N N'
  have hw := waiting_atCut hv y i
  cases ev with
  | tick w t => obtain rfl : w = y := hy; exact (tick_path hv he hw).1
  | restart w t => obtain rfl : w = y := hy; exact ⟨(restart_path he).1, congrArg (nodeOf hn) (restart_path he).2⟩
  | deliver w o t => obtain rfl : w = y := hy; exact (deliver_path hv he hw).1

end Consensus.Layers.Slots.EpbsRun
end
