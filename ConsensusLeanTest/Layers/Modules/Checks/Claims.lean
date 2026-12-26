module
public import ConsensusLeanTest.Layers.Modules.Checks.Finality
public import ConsensusLeanTest.Layers.Modules.Checks.Frames
public import ConsensusLeanTest.Layers.Modules.Checks.Nodes
public import ConsensusLeanTest.Layers.Modules.Checks.Payloads
public import ConsensusLeanTest.Layers.Modules.Checks.Walk
public import ConsensusLeanTest.Layers.Modules.Level.EpbsGlue
public import ConsensusLeanTest.Layers.Modules.Level.FastWeightedGlue
public import ConsensusLeanTest.Layers.Modules.Level.FinalGlue
public import ConsensusLeanTest.Layers.Modules.Level.FramedGlue
public import ConsensusLeanTest.Layers.Modules.Level.FullGlue
public import ConsensusLeanTest.Layers.Modules.Level.GivingUpGlue
public import ConsensusLeanTest.Layers.Modules.Level.NodesGlue
public import ConsensusLeanTest.Layers.Modules.Level.NodesWeightedGlue
public import ConsensusLeanTest.Layers.Modules.Level.PaperAnchor
public import ConsensusLeanTest.Layers.Modules.Level.PaperGlue
public import ConsensusLeanTest.Layers.Modules.Level.ShortLocksGlue
public import ConsensusLeanTest.Layers.Modules.Level.TwoLeadersGlue
public import ConsensusLeanTest.Layers.Modules.Level.WalkingGlue
public import ConsensusLeanTest.Layers.Modules.Level.WeightedGlue

public section

/-! # The claims of all levels, with every obligation proved -/

namespace Consensus.Layers.Modules.Checks

theorem g1 : Paper.Claims := Paper.claims o_start o_again o_survives o_progress o_fits o_steady
theorem s2 : Restarts.Claims := Restarts.claims g1 o_coded Node.o_remembers
theorem g2 : Nodes.Claims :=
  Nodes.claims s2 o_fits o_coded Node.o_follows Node.o_sameLocks Node.o_good
theorem g3 : Final.Claims :=
  Final.claims o_start o_again o_survives o_progress o_fits o_steady o_accountable o_stays
theorem g4 : Epbs.Claims := Epbs.claims o_start o_again o_survives o_pay o_seen o_fits o_steady
theorem e1 : WithFast.Claims :=
  WithFast.claims o_head o_start o_survives o_progress o_fits o_steady
theorem e2 : Weighted.Claims :=
  Weighted.claims o_head o_start o_again o_survives o_progress o_fits o_steady
theorem e3 : ShortLocks.Claims :=
  ShortLocks.claims o_head o_start o_again o_survives o_progress o_fits o_steady
theorem e4 : TwoLeaders.Claims :=
  TwoLeaders.claims o_head o_start o_again o_survives o_two o_fits o_steady
theorem e5 : FastWeighted.Claims :=
  FastWeighted.claims o_head o_start o_survives o_progress o_fits o_steady
theorem e6 : Full.Claims := Full.claims o_head o_start o_again o_survives o_two o_fits o_steady
theorem e7 : NodesWeighted.Claims := NodesWeighted.claims o_start o_again o_survives o_progress
  o_fits o_steady o_coded Node.o_follows Node.o_sameLocks Node.o_good Node.o_remembers
theorem s1 : GivingUp.Claims :=
  GivingUp.claims o_head o_start o_survives o_progress o_fits o_steady o_recovers o_once

theorem d1 : Framed.Claims := Framed.claims o_start o_survives o_progress o_fits o_steady
  o_accountable o_stays o_fromFinality o_framedHead
theorem d2 : Walking.Claims :=
  Walking.claims o_start o_again o_survives o_progress o_fits o_steady o_passes o_walkHead

end Consensus.Layers.Modules.Checks
end
