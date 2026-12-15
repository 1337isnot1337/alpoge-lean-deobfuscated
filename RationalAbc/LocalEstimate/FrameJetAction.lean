import RationalAbc.LocalEstimate.SlopeWindows
import RationalAbc.LocalEstimate.JetHomomorphisms

/-!
# Equivariance of three-node interpolation

P.M87166:54–61 uses P.M12300:108–111 with the same jet limit
formula on both sides and the action of one frame element. The
action commutes with every branch of atThreeNodes, including the
default branch away from zero and one.
-/

noncomputable section
open RationalAbcReading.Lifts RationalAbcReading.Preliminary.Exchange
open RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open ValuedSpace

variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
    {κ : ℝ} {Y : Type} [MetricSpace Y] [MetricCone Y]
    (J : ProjectiveInterpolation (PrimeFieldClosure p) (LatticeFiltration (Ω.Sub Unit)) Y)
    (X : WeightedFrame m Ω κ (interpolationOperations J))

theorem WeightedFrame.tripleEquivariance_of_limits
    (limits : J.HasJetLimits (M := Ω) ⊥ id p (inverseFrobenius (PrimeFieldClosure p) p)) :
    X.TripleEquivariance := by
  intro g a b c s
  refine (limits.mapUnit limits (Fact.out : p.Prime).one_lt (φ := X.act.hom g)
    (X.act.length g Unit) (threeNodes p) (atThreeNodes a b c) s).symm.trans ?_
  change J.interpolate (threeNodes p) _ s =
    J.interpolate (threeNodes p) (atThreeNodes (X.actionHom g • a) (X.actionHom g • b) (X.actionHom g • c)) s
  apply J.interpolate_congr
  intro v _
  unfold atThreeNodes
  split_ifs <;> rfl

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
