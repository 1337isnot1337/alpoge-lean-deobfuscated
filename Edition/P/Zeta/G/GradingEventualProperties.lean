/- Reading edition
Shows grading representations make basis elements and their box sums eventually prime
controlled, are additive, have vanishing atoms, and turn inverse torus actions into packed
stages.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions
public import P.CoordinateModels.C.CoordinateGradingsAndEquivariance
public import P.Zeta.I.IndicatorVectorsLevelCompatibility
public import P.Zeta.G.GradedEventualBoxSums
public import P.Zeta.G.GradingConeAndInnerProducts
public import P.Zeta.U.UpperGradingAdditivity
public import P.Zeta.T.TorusZeroGradingTrivial

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)

theorem primeEventual_of_basis_element (k : ℕ →₀ ℤ) (w : LevelVector p m) (j : ℕ) : PrimeEventualFamily (X.leftComponent k) p fun _ (_ : Unit) => X.ζ (linearCombo w j) := by
  exact LevelCompatibility.primeEventual_of_basis_element X k w j

theorem primeEventual_of_box_sum (k : ℕ →₀ ℤ) {ι : Type} [Fintype ι] (w : ι → LevelVector p m) (j : ι → ℕ) (a : ι → ℝ≥0) :
    PrimeEventualFamily (X.leftComponent k) p fun _ (_ : Unit) => coneSum Finset.univ fun i => a i • X.ζ (linearCombo (w i) (j i)) := by
  exact GradedEventualSums.primeEventual_of_box_sum X k w j a

theorem grading_atom_eq_zero_of_ne_zero (hκ : 0 < κ) {k : ℕ →₀ ℤ} (hk : k ≠ 0) (a : ℝ) : (X.leftComponent k).up.extendedGroupLaw {a} = 0 := by
  exact GradingCone.grading_atom_eq_zero_of_ne_zero X hκ hk a

theorem grading_up_add (k k' : ℕ →₀ ℤ) : (X.leftComponent (k + k')).up = (X.leftComponent k).up ⊞₂ (X.leftComponent k').up := by
  exact GradingUp.grading_up_add X k k'

theorem grading_up_of_nonneg {k : ℕ →₀ ℤ} (hk : ∀ l, 0 ≤ k l) :
    (X.leftComponent k).up = coneSum k.support fun l => ((k l).toNat : ℝ≥0) • X.ζ (toFamily2 (basisVector l : LevelVector p m)) := by
  exact GradingUp.grading_up_of_nonneg X hk

theorem packedStages_of_primeEventual {k : ℕ →₀ ℤ} {ι : Type} {y : ℕ → ι → Ω.F} (h : PrimeEventualFamily (X.leftComponent k) p y) (t : ι → (PrimeFieldClosure p)ˣ) :
    UniformGeometricApprox p (fun D i => unitAction2 ((X.leftComponent (-k)).tor p D (t i))⁻¹ • y D i)
      fun D i => unitAction2 ((X.leftComponent k).tor p D (t i)) • y D i := by
  exact TorusZeroGrading.packedStages_of_primeEventual X h t

end ZetaTheory.ProjectiveLineShells
