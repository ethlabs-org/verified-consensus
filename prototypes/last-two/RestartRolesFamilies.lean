import ConsensusLean.Instances.Goldilocks.Family
import ConsensusLean.Instances.EpbsGoldilocks.Spec.Family
import ConsensusLean.Spec.Shape.Compile
set_option linter.all false
/-! The new `act` and `restart` of the two families, and of a compiled shape, are the old ones, converted. -/
open Consensus
/-- `CoverA.conv` on one step. -/
def withOld {pub : Model.Public} {Out : Type} (P : Model.Protocol pub Out) (d : P.Duty)
    (a : P.State × List (Model.Msg P.Item P.Body × List P.Object)) :
    P.State × List (P.Role × Model.Msg P.Item P.Body × List P.Object) :=
  (a.1, a.2.map fun mc => (P.candidateRole d mc.1, mc.1, mc.2))
namespace G
open Goldilocks Model Blocks Shape AsChainShape
def pollRole (B : VoteBinding) (n : Nat) : Body → ShapeRole B.Kind
  | .vote w _ => match decodeVote n w with
    | some v => B.voteRole v.slot
    | none => .poll
  | _ => .poll
theorem pollRole_eq (B : VoteBinding) (n t : Nat) (b : Body) :
    pollRole B n b = (B.candidateRole n (.poll t) (.data b)).getD .poll := by
  cases b with
  | vote w z =>
    cases hp : B.participationKind with
    | none => cases hd : decodeVote n w <;> simp [pollRole, VoteBinding.candidateRole, VoteBinding.voteRole, hp, hd]
    | some k => cases hd : decodeVote n w <;> simp [pollRole, VoteBinding.candidateRole, hp, hd]
  | _ => cases hp : B.participationKind <;> simp [pollRole, VoteBinding.candidateRole, hp]
/-- The new `act`, copied. -/
noncomputable def act (S : Setup) (pub : Public) (st : (goldilocksFamily S pub).State)
    (d : (goldilocksFamily S pub).Duty) : (goldilocksFamily S pub).State ×
      List ((goldilocksFamily S pub).Role × Msg (goldilocksFamily S pub).Item (goldilocksFamily S pub).Body ×
        List (goldilocksFamily S pub).Object) := match d with
      | .propose s _ =>
        let r := atNode S pub st.1 none fun _ L => propose L s
        ((r.1, st.2), (r.2.map fun (parent, info, cs) =>
          (.proposer s, .item ⟨parent, s, encodeTxs st.2, info⟩, cs)).toList)
      | .pollPropose _ =>
        ((fun hn => { nodeTick (st.1 hn) (S.sign pub) with ticked := true }, st.2), [])
      | .poll t =>
        let r := atNode S pub st.1 [] fun _ L => pollBatch L t (S.release pub)
        ((r.1, st.2), r.2.map fun (b, cs) => (pollRole S.vote pub.n b, .data b, cs))
      | .act _ _ => (st, [])
theorem act_eq (S : Setup) (pub : Public) (st) (d) :
    act S pub st d = withOld (goldilocksFamily S pub) d ((goldilocksFamily S pub).act st d) := by
  cases d with
  | propose s hs =>
    refine Prod.ext rfl ?_
    have h : ∀ o : Option (ParentRef × Info × List (Wire pub.n (binding := S.vote))),
        (o.map (fun x => ((.proposer s, .item ⟨x.1, s, encodeTxs st.2, x.2.1⟩, x.2.2) :
          ShapeRole S.vote.Kind × Msg (Header Info) Body × List (Wire pub.n S.vote)))).toList =
        (o.map fun x => ((.item ⟨x.1, s, encodeTxs st.2, x.2.1⟩, x.2.2) :
          Msg (Header Info) Body × List (Wire pub.n S.vote))).toList.map
          fun mc => ((S.vote.candidateRole pub.n (.propose s hs) mc.1).getD (.proposer s), mc.1, mc.2) := by
      intro o
      cases o with
      | none => rfl
      | some x => cases hp : S.vote.participationKind <;> simp [VoteBinding.candidateRole, hp]
    exact h _
  | pollPropose t => rfl
  | act _ _ => rfl
  | poll t =>
    refine Prod.ext rfl ?_
    have h : ∀ l : List (Body × List (Wire pub.n (binding := S.vote))),
        l.map (fun x => ((pollRole S.vote pub.n x.1, .data x.1, x.2) :
          ShapeRole S.vote.Kind × Msg (Header Info) Body × List (Wire pub.n S.vote))) =
        (l.map fun x => ((.data x.1, x.2) : Msg (Header Info) Body × List (Wire pub.n S.vote))).map
          fun mc => ((S.vote.candidateRole pub.n (.poll t) mc.1).getD .poll, mc.1, mc.2) := by
      intro l
      rw [List.map_map]
      refine List.map_congr_left fun x _ => ?_
      rw [pollRole_eq S.vote pub.n t x.1]; rfl
    exact h _
theorem restart_eq (S : Setup) (pub : Public) (k st t) :
    ((fun hn => restore k (st.1 hn) t, []) : (goldilocksFamily S pub).State) =
      (goldilocksFamily S pub).restore k ((goldilocksFamily S pub).durable st) t := rfl
end G
namespace B
open EpbsGoldilocks EpbsGoldilocks.Wire
def withRole {n : Nat} : Model.Msg (Item n) (Body n) × List (Object n) →
    Role × Model.Msg (Item n) (Body n) × List (Object n)
  | (m, cs) => (match m with
      | .item i => .proposer i.slot | .data (.ac m) => msgRole m
      | .data (.fg _) => .fg | _ => .localDuty, m, cs)
theorem act_eq (ep : EpbsParams) (p : Model.Public) (L) (d) :
    (let a := Family.act L d; (a.1, a.2.map withRole)) =
      withOld (epbsFamily ep p) d ((epbsFamily ep p).act L d) := by
  refine Prod.ext rfl (List.map_congr_left ?_)
  rintro ⟨m, cs⟩ _
  cases m with
  | item i => rfl
  | data b => cases b <;> rfl
theorem restart_eq (ep : EpbsParams) (p : Model.Public) (k L t) :
    ({L with time := t, pending := [], inbox := [], outbox := [], atTick := false
             node := (Goldilocks.Node.restart k L.node t).1} : Family.Local ep p) =
      (epbsFamily ep p).restore k ((epbsFamily ep p).durable L) t := rfl
end B
namespace S
open Shape
def withRoles {σ ρ μ γ : Type} (role : μ → ρ) (r : σ × List (μ × γ)) : σ × List (ρ × μ × γ) :=
  (r.1, r.2.map fun (m, cs) => (role m, m, cs))
theorem compile_eq {pub : Model.Public} {Out Info : Type} [DecidableEq Info] [Countable Info]
    (S : ChainShape pub Out Info) (d) (a) :
    withRoles (fun m => (S.candidateRole d m).getD (S.skel.role d)) a = withOld (compile S) d a := rfl
theorem restart_eq {pub : Model.Public} {Out Info : Type} [DecidableEq Info] [Countable Info]
    (S : ChainShape pub Out Info) (k st t) :
    ((S.restore k (S.durable st.1) t, []) : (compile S).State) =
      (compile S).restore k ((compile S).durable st) t := rfl
end S
#print axioms G.act_eq
#print axioms B.act_eq
#print axioms B.restart_eq
#print axioms S.compile_eq
