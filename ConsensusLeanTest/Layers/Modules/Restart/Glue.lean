module
public import ConsensusLeanTest.Layers.Modules.Restart.Obligations
public import ConsensusLeanTest.Layers.Modules.Feature.Proposals
public import ConsensusLeanTest.Layers.Modules.Generic.Transfer

public section

/-! # A chain whose nodes restart refines the chain without restarts -/

namespace Consensus.Layers.Modules.Node

variable {V B : Type} [PartialOrder B] [OrderBot B] {c : Code V B} {D : Design V B}

/-- The same run, with the locks of the design. -/
def forget (D : Design V B) (r : Run V B) : Run V B := { r with locks := D.locks r }

/-- The two designs give the same locks on every run of the one with restarts. -/
def Same (c : Code V B) (D : Design V B) : Prop := c.size = D.size ∧
  ∀ r : Run V B, r.Follows c.restarting → D.locks (forget D r) = D.locks r ∧
    ∀ v s X, r.Locked v s X ↔ (forget D r).Locked v s X

theorem same (o : Remembers) (hk : 1 ≤ c.keep) (hs : c.size = D.size)
    (h : (∀ a b c : B, a ≤ c → b ≤ c → OneChain a b) → c.Implements D)
    (hb : D.locks.Backed c.life) (hr : D.locks.Rooted c.keep) : Same c D := by
  refine ⟨hs, fun r hf => ?_⟩
  have h := h hf.tree
  refine ⟨?_, fun v s X => ?_⟩
  · funext v j
    exact (h.locks _ v j).trans (h.locks r v j).symm
  · refine exists_congr fun j => and_congr_right fun hj => ?_
    rw [hf.writes v j]
    exact Set.ext_iff.1 (o V B c D hk h hb hr r hf.asleep v j s hj) X

theorem Same.good (h : Same c D) (r : Run V B) (s : Nat) :
    r.Good c.restarting s ↔ (forget D r).Good D s := by
  have e : c.restarting.size = D.size := h.1
  exact ⟨fun ⟨a, b, m⟩ => ⟨a, b, e ▸ m⟩, fun ⟨a, b, m⟩ => ⟨a, b, e.symm ▸ m⟩⟩

theorem Same.head (h : Same c D) {r : Run V B} (hr : r.Follows c.restarting) {v : V} {s : Nat}
    {votes : Votes V B} {H : B} (hH : r.Head c.restarting v s votes H) :
    (forget D r).Head D v s votes H := by
  have e : c.restarting.size = D.size := h.1
  have l := (h.2 r hr).2 v (s + 1)
  exact ⟨fun X hX => hH.1 X ((l X).2 hX), fun C hC hX => hH.2 C (e.symm ▸ hC) fun X h =>
    hX X ((l X).1 h), hH.3.imp_right fun h => h.imp (l H).1 fun h => e ▸ h⟩

/-- The run without restarts follows the rules. -/
def Same.led (h : Same c D) (r : Led c.restarting) : Led D where
  chain := forget D r.chain
  proposals := r.proposals
  follows :=
    { tree := r.follows.tree, start := r.follows.start, genuine := r.follows.genuine
      keeps := r.follows.keeps, joined := r.follows.joined
      results := fun s v hv C => by
        have e : c.restarting.size = D.size := h.1
        exact e ▸ r.follows.results s v hv C
      asleep := r.follows.asleep
      writes := fun v j => (congrFun (congrFun (h.2 _ r.follows).1 v) j).symm
      heads := fun s v hv => h.head r.follows (r.follows.heads s v hv)
      votes := r.follows.votes }
  proposed :=
    { onParent := r.proposed.onParent, lists := r.proposed.lists, votes := r.proposed.votes
      proposes := fun s p P hP => let ⟨a, b, e⟩ := r.proposed.proposes s p P hP
        ⟨a, b, h.head r.follows e⟩ }

theorem Same.confirms (h : Same c D) {r : Run V B} (hr : r.Follows c.restarting) (v : V) (s : Nat)
    (C : B) : r.Confirms v s C ↔ (forget D r).Confirms v s C :=
  and_congr_right fun _ => forall_congr' fun X => imp_congr_left ((h.2 r hr).2 v (s + 1) X)

theorem Same.calm (h : Same c D) {r : Run V B} {d g s : Nat}
    (hs : recovering c.restarting d r g s) : recovering D d (forget D r) g s :=
  hs.imp (fun ⟨a, b⟩ => ⟨a, fun i => (h.good r i).1 (b i)⟩)
    fun ⟨a, b⟩ => ⟨fun i hi => (h.good r i).1 (a i hi), b⟩

theorem Same.outage (h : Same c D) {r : Run V B} {k l m e : Nat}
    (o : r.Outage c.restarting k l m e) : (forget D r).Outage D k l m e :=
  ⟨fun i hi => (h.good r i).1 (o.before i hi), fun i hi => (h.good r i).1 (o.after i hi), o.short,
    o.stayed⟩

theorem Same.votesFollow (h : Same c D) (r : Led c.restarting) {d k l : Nat}
    (hv : (h.led r).chain.VotesFollow D (recovering D d) k l) :
    r.chain.VotesFollow c.restarting (recovering c.restarting d) k l := fun v s C hC hs =>
  hv v s C ((h.confirms r.follows v s C).1 hC) <| hs.imp (fun ⟨g, hg⟩ => ⟨g, h.calm hg⟩)
    fun ⟨m, e, o, hm⟩ => ⟨m, e, h.outage o, hm⟩

/-- **The level with restarts refines the one without.** -/
def Same.refines (h : Same c D) (d k l : Nat) :
    Refines (chainSystem (Led.chain (D := c.restarting)))
      (((calmTerms _ (recovering c.restarting d)).and
        (dueTerms _ (Led.Due (recovering c.restarting d)))).and (outageTerms c.restarting _ k l))
      (chainSystem (Led.chain (D := D)))
      (((calmTerms _ (recovering D d)).and (dueTerms _ (Led.Due (recovering D d)))).and
        (outageTerms D _ k l)) where
  run := h.led
  time _ _ s := s
  content _ C := C
  mono _ _ _ h := h
  outputs q o ho := ⟨fun r => r.chain.Confirms, by cases q <;> cases ho <;> rfl, by
    cases q <;> cases ho <;> exact fun r v s C => (h.confirms r.follows v s C).trans
      ⟨fun hC => ⟨C, hC, le_rfl⟩, fun ⟨E, ⟨⟨R, h1, h2⟩, h3⟩, hCE⟩ => ⟨⟨R, h1, hCE.trans h2⟩,
        fun X hX => (h3 X hX).elim (fun h => Or.inl (hCE.trans h)) fun h =>
          r.follows.tree _ _ _ hCE h⟩⟩⟩
  missing q hq := by cases q <;> cases hq; rfl
  honest _ _ _ hv := hv
  agree _ _ _ _ _ _ := fun hr => hr.imp
    (fun hr => hr.imp (fun ⟨g, a, b⟩ => ⟨g, h.calm a, h.calm b⟩) id)
    fun ⟨m, e, o, hr⟩ => ⟨m, e, h.outage o, hr⟩
  keep _ _ _ _ _ _ := fun hr => hr.imp
    (fun hr => hr.imp (fun ⟨a, b, g, e⟩ => ⟨a, b, g, h.calm e⟩) id) id
  survive _ _ _ _ _ := fun hr => hr.imp id fun ⟨m, e, o, hr⟩ => ⟨m, e, h.outage o, hr⟩
  due _ _ X _ _ := fun hr => ⟨X, hr.imp
    (fun hr => hr.imp id fun ⟨g, s, u, P, a, b, hr⟩ => ⟨g, s, u, P, a, h.calm b, hr⟩) id,
    fun _ hy => hy⟩

end Consensus.Layers.Modules.Node
end
