import Slim.Occurs
import Checks
/-! # The new engine computes what today's engine computes

`toSlim` reads one of today's protocols as a protocol of the new core. `run` reads a run of the new core
as one of today's, at any second delay `X`. `engines_agree`: the two have the same states and send the
same messages, if the protocol's dependency policy accepts whatever `releasable` accepts. -/
open Consensus Consensus.Model
namespace Slim.Bridge

/-- Today's public parameters, at the second delay `X`. -/
abbrev _root_.Slim.Public.at (p : Slim.Public) (X : Time) (hX : 0 < X) : Model.Public :=
  ⟨p.n, p.Δ, p.Δ_pos, X, hX⟩

variable {pub : Slim.Public} {Out : Type} {X : Time} {hX : 0 < X}

/-- Today's selection rule. -/
def selSpec {n : Nat} : Model.SelSpec n → Slim.SelSpec n
  | .fixed S => .fixed S
  | .sized m => .sized m

/-- Today's protocol, read as a slim one; `io` is the vote authentication handed to `init`. -/
abbrev toSlim (P : Model.Protocol (pub.at X hX) Out)
    (io : Fin pub.n → Slim.Membership pub.n P.Role P.Body → VoteIO P.Token P.Role P.VoteData pub.n) :
    Slim.Protocol pub Out where
  State := P.State
  Role := P.Role
  Duty := P.Duty
  Item := P.Item
  Body := P.Body
  decRole := P.decRole
  decItem := P.decItem
  decBody := P.decBody
  cntItem := P.cntItem
  selSpec r := selSpec (P.selSpec r)
  role := P.role
  duties := P.duties
  deliverDuties := P.deliverDuties
  checks := P.voteBody
  init k m := P.init k (fun r => (m.own r).isSome) (io k m)
  clock := P.clock
  act st d := ((P.act st d).1, (P.act st d).2.map fun mc => (P.candidateRole d mc.1, mc.1, mc.2))
  gossip := P.gossip
  process := P.process
  recordOwn := P.recordOwn
  restart k st t := P.restore k (P.durable st) t
  out := P.out
  conflicts := P.conflicts
  slow := P.isFGAtt

/-- The dependency policy refuses nothing that `releasable` accepts. -/
def Redundant (P : Model.Protocol (pub.at X hX) Out) : Prop :=
  ∀ (seen : List P.Object) (c : P.Object), releasable seen c = true →
    P.dependencies.ready (Model.closure seen) c = true

variable {P : Model.Protocol (pub.at X hX) Out}
  {io : Fin pub.n → Slim.Membership pub.n P.Role P.Body → VoteIO P.Token P.Role P.VoteData pub.n}

/-- Today's node, read as a slim one. -/
abbrev node (nd : Model.Node P) : Slim.Node (toSlim P io) := ⟨nd.st, nd.seen⟩

theorem releaseAll_cons (hash : P.Item → Nat) (k : Fin pub.n) (nd : Model.Node P) (c : P.Object)
    (cs : List P.Object) : releaseAll P hash k nd (c :: cs) =
      if releasable nd.seen c && P.dependencies.ready (Model.closure nd.seen) c then
        let r := releaseAll P hash k ⟨P.recordOwn nd.st c (Model.digests hash c), nd.seen ++ [c]⟩ cs
        (r.1, c :: r.2)
      else releaseAll P hash k nd cs := rfl

theorem sendAll_cons (Q : Slim.Protocol pub Out) (hash : Q.Item → Nat) (nd : Slim.Node Q)
    (c : Q.Object) (cs : List Q.Object) : sendAll Q hash nd (c :: cs) =
      if ∀ x ∈ c.carried, x ∈ Slim.closure nd.seen then
        let r := sendAll Q hash ⟨Q.recordOwn nd.st c (Slim.digests hash c), nd.seen ++ [c]⟩ cs
        (r.1, c :: r.2)
      else sendAll Q hash nd cs := rfl

theorem sendAll_eq (hP : Redundant P) (hash : P.Item → Nat) (k : Fin pub.n) (cs : List P.Object) :
    ∀ nd : Model.Node P, sendAll (toSlim P io) hash (node nd) cs =
      (node (releaseAll P hash k nd cs).1, (releaseAll P hash k nd cs).2) := by
  induction cs with
  | nil => intro nd; rfl
  | cons c cs ih =>
    intro nd
    have hiff : (∀ x ∈ c.carried, x ∈ Model.closure nd.seen) ↔ releasable nd.seen c = true := by
      simp [releasable]
    by_cases h : releasable nd.seen c = true
    · have h2 := hP nd.seen c h
      have hr : releaseAll P hash k nd (c :: cs) =
          (let r := releaseAll P hash k
            ⟨P.recordOwn nd.st c (Model.digests hash c), nd.seen ++ [c]⟩ cs
           (r.1, c :: r.2)) :=
        (releaseAll_cons hash k nd c cs).trans (ite_eq_left (by rw [h, h2]; rfl))
      have hs := (sendAll_cons (toSlim P io) hash (node nd) c cs).trans (ite_eq_left (hiff.2 h))
      rw [hr]
      exact hs.trans (congrArg (fun r : Slim.Node (toSlim P io) × List P.Object => (r.1, c :: r.2))
        (ih ⟨P.recordOwn nd.st c (Model.digests hash c), nd.seen ++ [c]⟩))
    · have hr : releaseAll P hash k nd (c :: cs) = releaseAll P hash k nd cs :=
        (releaseAll_cons hash k nd c cs).trans (ite_eq_right (by simp [h]))
      have hs := (sendAll_cons (toSlim P io) hash (node nd) c cs).trans
        (ite_eq_right fun h1 => h (hiff.1 h1))
      rw [hr]
      exact hs.trans (ih nd)

/-! ## Runs -/

variable {V : Type} [Fintype V] [DecidableEq V] {O : Consensus.OutputSchema} (W : Slim.World V)

/-- The environment of a new world, at the second delay `X`. -/
abbrev env (X : Time) (hX : 0 < X) : Env V := ⟨W.Δ, W.Δ_pos, X, hX, W.awake⟩

variable (F : Model.ProtocolFamily O)
  (X : Time) (hX : 0 < X)
  (io : (pub : Slim.Public) → Fin pub.n → Slim.Membership pub.n (F (pub.at X hX)).Role (F (pub.at X hX)).Body →
    VoteIO (F (pub.at X hX)).Token (F (pub.at X hX)).Role (F (pub.at X hX)).VoteData pub.n)

/-- Today's capabilities. -/
def cap : Slim.Capability → Consensus.Capability
  | .available => .available
  | .stable => .stable
  | .final => .final

/-- Today's outputs, for the new core. -/
abbrev schema (O : Consensus.OutputSchema) : Slim.OutputSchema := ⟨O.Id, fun c => O.output (cap c)⟩

/-- A family of today's protocols, read as slim ones. -/
abbrev family : Slim.ProtocolFamily (schema O) := fun pub => toSlim (F (pub.at X hX)) (io pub)

/-- An event of a slim run, as one of today's. -/
def event {X : Type} : Slim.Event V X → Model.Event V X
  | .tick v t => .tick v t
  | .deliver v o t => .deliver v o t
  | .restart v t => .restart v t

variable {W F X hX io}

/-- A slim run, as one of today's, with the vote authentication `issue` and `verify`. -/
abbrev run (rho : Slim.Run (family F X hX io) W)
    (issue : Fin (Fintype.card V) × (F (W.pub.at X hX)).Role × (F (W.pub.at X hX)).VoteData → (F (W.pub.at X hX)).Token)
    (verify : Fin (Fintype.card V) × (F (W.pub.at X hX)).Role × (F (W.pub.at X hX)).VoteData →
      (F (W.pub.at X hX)).Token → Bool) : Model.Run F (env W X hX) where
  faultyAt := W.faulty
  faultyAt_mono := W.faulty_mono
  horizon := W.horizon
  events := rho.events.map event
  key := rho.key
  sel := rho.sel
  submit := W.submit
  relay := rho.relay
  hash := rho.hash
  issue := issue
  verify := verify

variable (rho : Slim.Run (family F X hX io) W)
    (issue : Fin (Fintype.card V) × (F (W.pub.at X hX)).Role × (F (W.pub.at X hX)).VoteData → (F (W.pub.at X hX)).Token)
    (verify : Fin (Fintype.card V) × (F (W.pub.at X hX)).Role × (F (W.pub.at X hX)).VoteData →
      (F (W.pub.at X hX)).Token → Bool)

theorem list_signed {R M C X : Type} (p : R → Prop) [DecidablePred p] (cr : M → R)
    (mk : R → M → C → X) (l : List (M × C)) :
    ((l.map fun mc => (cr mc.1, mc.1, mc.2)).filter fun m => decide (p m.1)).map
        (fun m => mk m.1 m.2.1 m.2.2) =
      l.filterMap fun mc => if p (cr mc.1) then some (mk (cr mc.1) mc.1 mc.2) else none := by
  induction l with
  | nil => rfl
  | cons mc l ih => by_cases h : p (cr mc.1) <;> simp [h, ih]

theorem mine_iff (v : V) (r : (F (W.pub.at X hX)).Role) :
    rho.mine v r = true ↔ rho.key.symm v ∈ rho.sel r := decide_eq_true_iff

theorem signed_eq (v : V) (d : (F (W.pub.at X hX)).Duty)
    (l : List (Msg (F (W.pub.at X hX)).Item (F (W.pub.at X hX)).Body × List (F (W.pub.at X hX)).Object))
    (h : rho.mine v ((F (W.pub.at X hX)).role d) = true) :
    ((l.map fun mc => ((F (W.pub.at X hX)).candidateRole d mc.1, mc.1, mc.2)).filter
        fun m => rho.mine v m.1).map (fun m => (.mk (.signed (rho.key.symm v) m.1) m.2.1 m.2.2 :
          (F (W.pub.at X hX)).Object)) =
      (run rho issue verify).signedCandidate v d l :=
  (list_signed (fun r => rho.key.symm v ∈ rho.sel r) ((F (W.pub.at X hX)).candidateRole d)
    (fun r m cs => (.mk (.signed (rho.key.symm v) r) m cs : (F (W.pub.at X hX)).Object)) l).trans
    (ite_eq_left ((mine_iff rho v _).1 h)).symm

variable (hF : ∀ pub : Slim.Public, Redundant (F (pub.at X hX)))
include hF

theorem runDuties_eq (v : V) (ds : List (F (W.pub.at X hX)).Duty) : ∀ (nd : Model.Node (F (W.pub.at X hX)))
    (acc : List (F (W.pub.at X hX)).Object),
    (ds.foldl (fun r d => let s := (run rho issue verify).dutyStep v r.1 d; (s.1, r.2 ++ s.2))
      (nd, acc)) =
    (let r := Slim.runDuties (family F X hX io W.pub) rho.hash (rho.key.symm v) (rho.mine v) (node nd) ds
     (⟨r.1.st, r.1.seen⟩, List.append acc r.2)) := by
  induction ds with
  | nil => intro nd acc; exact congrArg (Prod.mk nd) (List.append_nil acc).symm
  | cons d ds ih =>
    intro nd acc
    refine (ih _ _).trans ?_
    let slim := fun (x : Model.Node (F (W.pub.at X hX))) (l : List (F (W.pub.at X hX)).Duty) =>
      Slim.runDuties (family F X hX io W.pub) rho.hash (rho.key.symm v) (rho.mine v) (node x) l
    let L := fun s : Model.Node (F (W.pub.at X hX)) × List (F (W.pub.at X hX)).Object =>
      ((⟨(slim s.1 ds).1.st, (slim s.1 ds).1.seen⟩ : Model.Node (F (W.pub.at X hX))),
        (List.append acc s.2).append (slim s.1 ds).2)
    let G := fun x : Slim.Node (family F X hX io W.pub) × List (F (W.pub.at X hX)).Object =>
      ((⟨x.1.st, x.1.seen⟩ : Model.Node (F (W.pub.at X hX))), List.append acc x.2)
    change L ((run rho issue verify).dutyStep v nd d) = G (slim nd (d :: ds))
    let sent := (run rho issue verify).signedCandidate v d ((F (W.pub.at X hX)).act nd.st d).2
    let nd' : Model.Node (F (W.pub.at X hX)) := ⟨((F (W.pub.at X hX)).act nd.st d).1, nd.seen⟩
    by_cases h : rho.mine v ((F (W.pub.at X hX)).role d) = true
    · have hstep : (run rho issue verify).dutyStep v nd d =
          releaseAll (F (W.pub.at X hX)) rho.hash (rho.key.symm v) nd' sent :=
        ite_eq_left ((mine_iff rho v _).1 h)
      let R := fun s : Slim.Node (family F X hX io W.pub) × List (F (W.pub.at X hX)).Object =>
        let r := Slim.runDuties (family F X hX io W.pub) rho.hash (rho.key.symm v) (rho.mine v) s.1 ds
        (r.1, List.append s.2 r.2)
      have hslim : slim nd (d :: ds) =
          R (sendAll (family F X hX io W.pub) rho.hash (node nd') sent) :=
        (ite_eq_left h).trans (congrArg (fun l => R (sendAll (family F X hX io W.pub) rho.hash (node nd') l))
          (signed_eq rho issue verify v d _ h))
      have hs := sendAll_eq (io := io W.pub) (hF W.pub) rho.hash (rho.key.symm v) sent nd'
      refine (congrArg L hstep).trans (Eq.trans ?_
        ((congrArg G hslim).trans (congrArg (fun s => G (R s)) hs)).symm)
      exact congrArg (Prod.mk _) (List.append_assoc acc _ _)
    · have hstep : (run rho issue verify).dutyStep v nd d = (nd, []) :=
        ite_eq_right fun x => h ((mine_iff rho v _).2 x)
      have hslim : slim nd (d :: ds) = slim nd ds := ite_eq_right h
      refine (congrArg L hstep).trans (Eq.trans ?_ (congrArg G hslim).symm)
      exact congrArg (fun l => ((⟨(slim nd ds).1.st, (slim nd ds).1.seen⟩ :
        Model.Node (F (W.pub.at X hX))), List.append l (slim nd ds).2)) (List.append_nil acc)

/-- Duties, then gossip: the two engines agree. -/
theorem finish_eq (v : V) (nd : Model.Node (F (W.pub.at X hX))) (ds : List (F (W.pub.at X hX)).Duty) (t : Time) :
    (let r := (run rho issue verify).runDuties v nd ds
     let g := releaseAll (F (W.pub.at X hX)) rho.hash (rho.key.symm v) r.1
       (gossipCandidates (F (W.pub.at X hX)) r.1.st t)
     (node (io := io W.pub) g.1, List.append r.2 g.2)) =
    Slim.finish (family F X hX io W.pub) rho.hash (rho.key.symm v) (rho.mine v) (node nd) ds t := by
  have h := runDuties_eq rho issue verify hF v ds nd []
  have h' : (run rho issue verify).runDuties v nd ds = _ := h
  rw [h']
  simp only [List.nil_append]
  unfold Slim.finish
  have hs := sendAll_eq (io := io W.pub) (hF W.pub) rho.hash (rho.key.symm v)
    (gossipCandidates (F (W.pub.at X hX)) (Slim.runDuties (family F X hX io W.pub) rho.hash (rho.key.symm v)
      (rho.mine v) (node nd) ds).1.st t)
    ⟨(Slim.runDuties (family F X hX io W.pub) rho.hash (rho.key.symm v) (rho.mine v) (node nd) ds).1.st,
      (Slim.runDuties (family F X hX io W.pub) rho.hash (rho.key.symm v) (rho.mine v) (node nd) ds).1.seen⟩
  exact (congrArg (fun g : Slim.Node (family F X hX io W.pub) × List (F (W.pub.at X hX)).Object =>
    (g.1, (Slim.runDuties (family F X hX io W.pub) rho.hash (rho.key.symm v) (rho.mine v) (node nd)
      ds).2.append g.2)) hs).symm

variable (hio : ∀ v, (run rho issue verify).voteIO v = io W.pub (rho.key.symm v) (rho.membership v))
include hio

/-- **Same states, same messages.** On a run whose events are at awake nodes and nonnegative times,
both engines have the same node states at every cut and send the same messages at every event. -/
theorem engines_agree (ht : ∀ e ∈ rho.events, 0 ≤ e.time) (ha : ∀ e ∈ rho.events, W.awake e.node e.time = true)
    (i : Nat) :
    (∀ v, rho.nodes i v = node ((run rho issue verify).stateBefore i v)) ∧
      rho.sentAt i = (run rho issue verify).releasesAt i := by
  have upd : ∀ (w : V → Model.Node (F (W.pub.at X hX))) (v : V) (x : Model.Node (F (W.pub.at X hX))),
      Function.update (fun v => node (io := io W.pub) (w v)) v (node x) =
        fun u => node (Function.update w v x u) := by
    intro w v x; funext u
    by_cases hu : u = v
    · subst hu; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hu, Function.update_of_ne hu]
  have react : ∀ e ∈ rho.events, ∀ w : V → Model.Node (F (W.pub.at X hX)),
      Function.update (fun v => node (io := io W.pub) (w v)) e.node
          (rho.react (node (w e.node)) e).1 =
        (fun v => node ((run rho issue verify).step w (event e) v)) ∧
      (rho.react (node (w e.node)) e).2 = (match event e with
        | .tick v t => ((run rho issue verify).tick (w v) v t).2
        | .deliver v o t => ((run rho issue verify).deliver (w v) v o t).2
        | .restart _ _ => []) := by
    intro e he w
    cases e with
    | tick v t =>
      have h0 : 0 ≤ t := ht _ he
      have haw : (env W X hX).awake v t = true := ha _ he
      have hm : mempool (run rho issue verify).inbox v t =
          (List.range (t.toNat + 1)).flatMap fun s => rho.inbox v s := ite_eq_right (not_lt.2 h0)
      have hold : (run rho issue verify).tick (w v) v t =
          (let r := (run rho issue verify).runDuties v ⟨(F (W.pub.at X hX)).clock (w v).st t
              (mempool (run rho issue verify).inbox v t), (w v).seen⟩ ((F (W.pub.at X hX)).duties t)
           let g := releaseAll (F (W.pub.at X hX)) rho.hash (rho.key.symm v) r.1
             (gossipCandidates (F (W.pub.at X hX)) r.1.st t)
           (g.1, List.append r.2 g.2)) := ite_eq_left haw
      have hf := finish_eq rho issue verify hF v
        ⟨(F (W.pub.at X hX)).clock (w v).st t (mempool (run rho issue verify).inbox v t), (w v).seen⟩
        ((F (W.pub.at X hX)).duties t) t
      have key : rho.react (node (w v)) (.tick v t) =
          (node ((run rho issue verify).tick (w v) v t).1,
            ((run rho issue verify).tick (w v) v t).2) := by
        rw [hold]; rw [hm] at hf ⊢; exact hf.symm
      exact ⟨(congrArg (fun r : Slim.Node (family F X hX io W.pub) × List (F (W.pub.at X hX)).Object => Function.update (fun v => node (io := io W.pub) (w v)) v r.1)
        key).trans (upd w v _), congrArg Prod.snd key⟩
    | deliver v o t =>
      have key : rho.react (node (w v)) (.deliver v o t) =
          (node ((run rho issue verify).deliver (w v) v o t).1,
            ((run rho issue verify).deliver (w v) v o t).2) :=
        (finish_eq rho issue verify hF v
          ⟨(F (W.pub.at X hX)).process (w v).st o (Model.digests rho.hash o), List.append (w v).seen [o]⟩
          ((F (W.pub.at X hX)).deliverDuties t) t).symm
      exact ⟨(congrArg (fun r : Slim.Node (family F X hX io W.pub) × List (F (W.pub.at X hX)).Object => Function.update (fun v => node (io := io W.pub) (w v)) v r.1)
        key).trans (upd w v _), congrArg Prod.snd key⟩
    | restart v t => exact ⟨upd w v ⟨(F (W.pub.at X hX)).restore (rho.key.symm v) ((F (W.pub.at X hX)).durable (w v).st) t, (w v).seen⟩, rfl⟩
  have states : ∀ i v, rho.nodes i v = node ((run rho issue verify).stateBefore i v) := by
    intro i
    induction i with
    | zero =>
      intro v
      change (⟨_, _⟩ : Slim.Node _) = ⟨_, _⟩
      have hm : (fun r => ((rho.membership v).own r).isSome) = rho.mine v := by
        funext r; unfold Slim.Run.membership; cases h : rho.mine v r <;> simp [h]
      have h1 : (F (W.pub.at X hX)).init (rho.key.symm v)
          (fun r => ((rho.membership v).own r).isSome) (io W.pub (rho.key.symm v) (rho.membership v)) =
          (F (W.pub.at X hX)).init (rho.key.symm v) (rho.mine v) ((run rho issue verify).voteIO v) := by
        rw [hm, hio v]
      exact congrArg (fun st => (⟨st, []⟩ : Slim.Node (family F X hX io W.pub))) h1
    | succ i ih =>
      intro v
      cases he : rho.events[i]? with
      | none =>
        have h1 : rho.events.take (i + 1) = rho.events.take i := by
          rw [List.take_add_one, he]; simp
        have h2 : (run rho issue verify).events.take (i + 1) = (run rho issue verify).events.take i := by
          change (rho.events.map event).take _ = (rho.events.map event).take _
          rw [← List.map_take, ← List.map_take, h1]
        unfold Slim.Run.nodes Model.Run.stateBefore
        rw [h1, h2]; exact ih v
      | some e =>
        have hmem := List.mem_of_getElem? he
        have h1 : rho.events.take (i + 1) = rho.events.take i ++ [e] := by
          rw [List.take_add_one, he]; simp
        have h2 : (run rho issue verify).events.take (i + 1) =
            List.append ((run rho issue verify).events.take i) [event e] := by
          change (rho.events.map event).take _ = List.append ((rho.events.map event).take _) _
          rw [← List.map_take, ← List.map_take, h1, List.map_append]; rfl
        have hw : rho.nodes i = fun v => node ((run rho issue verify).stateBefore i v) := funext ih
        have hr := congrFun (react e hmem ((run rho issue verify).stateBefore i)).1 v
        have hl : rho.nodes (i + 1) v = Function.update (rho.nodes i) e.node
            (rho.react (rho.nodes i e.node) e).1 v := by
          unfold Slim.Run.nodes; rw [h1, List.foldl_append]; rfl
        have hR : (run rho issue verify).stateBefore (i + 1) =
            (run rho issue verify).step ((run rho issue verify).stateBefore i) (event e) := by
          unfold Model.Run.stateBefore; rw [h2]; exact List.foldl_append ..
        rw [hl, hR, hw]; exact hr
  refine ⟨states i, ?_⟩
  unfold Slim.Run.sentAt Model.Run.releasesAt
  have hev : (run rho issue verify).events[i]? = rho.events[i]?.map event := List.getElem?_map ..
  rw [hev]
  cases he : rho.events[i]? with
  | none => rfl
  | some e =>
    have hr := (react e (List.mem_of_getElem? he) ((run rho issue verify).stateBefore i)).2
    simp only [Option.map_some]
    rw [states i e.node]
    refine Eq.trans hr ?_
    cases e <;> rfl

end Slim.Bridge
#print axioms Slim.Bridge.engines_agree
