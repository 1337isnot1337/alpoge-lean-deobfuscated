/- Reading edition
Embeds the theta Jacobian algebra into the fraction field, defines scaled coordinate
derivations, and identifies their determinant with the normalized Jacobian.
-/

module
public import P.AbelianHeights.H.HomogeneousFractionsAndThetaConesPart2
public import P.Arithmetic.D.DerivationExtensionByLocalization

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial Complex ArithmeticCore.HeightUnderFieldExtension

variable {g : ℕ}

def thetaJacobianAlgebraImage (g M : ℕ) : Subalgebra ℚ (FunctionField3 g) :=
  (thetaJacobianAlgebra g M).map (IsScalarTower.toAlgHom ℚ (SiegelChartAlgebra g) (FunctionField3 g))

def thetaJacobianField (g M : ℕ) : Subfield (FunctionField3 g) :=
  Subfield.closure (thetaJacobianAlgebraImage g M : Set (FunctionField3 g))

def thetaProductLinearCombination (M : ℕ) (n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ) : SiegelChartAlgebra g :=
  ∑ σ, (n σ : SiegelChartAlgebra g) * (selectedThetaProduct M σ).1

def chartDerivationFactor (t : ExtendedSymmetricIndex g) : FunctionField3 g :=
  if t = none then
    algebraMap (SiegelChartAlgebra g) (FunctionField3 g)
      (algebraMap ℂ (SiegelChartAlgebra g) ((2 * Real.pi * I) ^ Fintype.card (SymmetricIndex g))⁻¹ * scaleCoordinate2 g ^ (2 * g + 3))
  else 1

def normalizedChartDerivation (t : ExtendedSymmetricIndex g) : Derivation ℚ (FunctionField3 g) (FunctionField3 g) :=
  chartDerivationFactor t •
    Derivation.evalCoordinateRatio (K := FunctionField3 g)
      ((holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1)).restrictScalars ℚ :
        Derivation ℚ (SiegelChartAlgebra g) (SiegelChartAlgebra g))

theorem det_chart_derivations_eq_jacobian (F : ExtendedSymmetricIndex g → SiegelChartAlgebra g) :
    (Matrix.of fun a j : ExtendedSymmetricIndex g => normalizedChartDerivation a (algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (F j))).det =
      algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (normalizedJacobian F) := by
  have hentry : ∀ a j, normalizedChartDerivation a (algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (F j)) =
      chartDerivationFactor a * algebraMap (SiegelChartAlgebra g) (FunctionField3 g)
        (holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single a 1) (F j)) := by
    intro a j
    rw [normalizedChartDerivation, Derivation.smul_apply, smul_eq_mul, Derivation.extend_to_fraction_field_algebra_map]
    rfl
  have hMatEq : (Matrix.of fun a j : ExtendedSymmetricIndex g =>
      normalizedChartDerivation a (algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (F j))) =
      Matrix.of fun a j => chartDerivationFactor a *
        Matrix.transpose ((Matrix.of fun s t : ExtendedSymmetricIndex g =>
          holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (F s)).map (algebraMap (SiegelChartAlgebra g) (FunctionField3 g))) a j := by
    ext a j
    simp only [Matrix.of_apply, hentry, Matrix.transpose_apply, Matrix.map_apply]
  rw [hMatEq, Matrix.det_mul_column, Matrix.det_transpose, Fintype.prod_option]
  simp only [chartDerivationFactor, ↓reduceIte, Option.some_ne_none, Finset.prod_const_one, mul_one]
  rw [normalizedJacobian, Algebra.smul_def, ← mul_assoc, holomorphicAlgebra.jacobianDet6, map_mul _ _ (Matrix.det _),
    RingHom.map_det, RingHom.mapMatrix_apply]

theorem theta_product_sum_mem_algebra (M : ℕ) (n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ) :
    thetaProductLinearCombination M n ∈ thetaJacobianAlgebra g M := by
  refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ?_
  exact (selectedThetaProduct M σ).2

theorem algebra_image_subset_jacobian_field (g M : ℕ) :
    (thetaJacobianAlgebraImage g M : Set (FunctionField3 g)) ⊆ thetaJacobianField g M :=
  Subfield.subset_closure

end ArithmeticCore.AbelianHeights2
