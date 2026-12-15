/- Reading edition
Defines inverse torus translates of twisted blocks and a complementary approximation
predicate indexed by unit pairs summing to one, then verifies that predicate for distinct
coordinate indices.
-/

module

public import P.CoordinateModels.O.OverClosureAndLevelCompatibilityPart2
public import P.CoordinateModels.G.GradingThreePointTorusApproxPart2
import P.CoordinateModels.T.TwistedBlockThreePointLimitsPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

namespace TorusOrbits
def inverseTorusTranslate (i a b : ℕ) (s : ZMod (p ^ (m + 1))) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : Ω.F :=
  unitAction2 ((X.coordGrading a).tor p D t)⁻¹ • X.ζ (twistedBlock i a b s)
def ComplementaryUnitApprox (i a b : ℕ) : Prop :=
  UniformGeometricApprox p (ι := {q : (PrimeFieldClosure p)ˣ × (PrimeFieldClosure p)ˣ // (q.1 : PrimeFieldClosure p) + q.2 = 1})
    (fun D q => X.a (transvectionElem a (basisVector b)) • X.inverseTorusTranslate i a b (-1) D q.1.1) fun D q => X.inverseTorusTranslate i a b 1 D q.1.2

theorem level_zero_unit_block_compatible {a b : ℕ} (h : a ≠ b) {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) :
    X.levelCompatible (Finsupp.single a 1) (twistedBlock 0 a b s) := by
  have one : X.levelCompatible (Finsupp.single a 1) (twistedBlock 0 a b 1) :=
    ⟨1, .of_forall fun D _ => TwistedBlockOrbits.primeFiltrationFamily_constrainedValue X h D⟩
  have hMapOne := one.map (scaleCoordinate_preserves_grading hs.unit b _) (.inl (TwistedBlockOrbits.slopeBlock_fg 0 1))
  rwa [TwistedBlockOrbits.scaleCoordinate_twistedBlock h, one_mul, IsUnit.unit_spec] at hMapOne
theorem complementaryUnitApprox_zero {a b : ℕ} (h : a ≠ b) : X.ComplementaryUnitApprox 0 a b :=
  ⟨6, .of_forall fun D q => TwistedBlockOrbits.controlledApprox_of_units_add_one X h D q.2⟩
end TorusOrbits

end AuxiliaryTheory.CoordinateModels
