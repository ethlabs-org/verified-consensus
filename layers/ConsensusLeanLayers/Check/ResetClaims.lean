module
public import ConsensusLeanLayers.Check.TodayFinalityProof
public import ConsensusLeanLayers.Check.ResetOff
public import ConsensusLeanLayers.Combined.TodayReset

public section

/-! # The reset for a fixed set is one case of the reset for any quorum rule

Not part of the design and not measured.

With two thirds of a fixed set honest, who decides is honest and those honest are enough
(`Runs.toBacked`, `Growing.toBacked`), and with few offenders no chain decided on another block than
the one that is finalized (`Rules.sole`). -/

namespace Consensus.Layers.Today

open Chain Finality Framed

theorem renewsInTime {V B : Type} [Finite V] [PartialOrder B] [OrderBot B] {k c : Nat} :
    RenewsInTime V B k c :=
  fun committee rank r f justified K honest e g H z X hr some few direct first grow set good hz hX
      hpay hturn hk hc =>
    backedRenewsInTime committee rank r f justified K (fun _ => honest) e _ _ g H z X hr.toBacked
      some few direct (hr.finality.sole grow.few) first (grow.toBacked hr.finality hr.enough) set
        good hz hX hpay hturn hk hc

end Consensus.Layers.Today
end
