/- Reading edition
Eventually on scaleFilter under Control and 10 <= C0, lifts uniform E' near Y to
Uniform2 (E1, E2) within 3*s.J^-5 with stabilizerProj within s.invLambdaPow c of x E.
-/

import P.PrimeCoordinates.B.BoxWitnessConstruction
import P.PrimeCoordinates.P.PrimePowerShiftErrorEstimates
import P.PrimeCoordinates.R.ResidueCouplingsAndTowerProjections
import P.PrimeCoordinates.T.TowerApproximationStepAssembly
import P.Arithmetic.A.AsymptoticScaleFilterBounds
import P.PrimeCoordinates.A.AffineResidueProjectionCoupling
import P.PrimeCoordinates.A.ArithmeticApproximationParameters
import P.PrimeCoordinates.T.TowerBudgetsAndStabilizerApproximation

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.Scales.ScaleConfig]
open MetricCone TowerApproximation
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.ArithmeticCore.Scales.exists_pair_approx_linear_combination (c : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] (hBeLower : 4 * c + 5 ≤ ArithmeticCore.Scales.ScaleConfig.be) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (p : PrimeInDyadicInterval C₀ s.J) (W : ResidueClosureModel p.1) [W.IsDense]
    (x x' : (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : SampleDomain → ℤ) (Q : ℤ) (E' : SampleDomain → ZMod ((p.1 : ℕ) ^ n)),
    EquivariantPolarFamily x → EquivariantPolarFamily x' → Le x (partitionValue W) → Le x' (partitionValue W) → Loc X → Loc Y → HasUniformPrimePowerApproximations s n C₀ (fun ω => X ω + Q * Y ω) →
    Uniform2 E' → Indep E' (fun ω => X ω + Q * Y ω) → prob (fun ω => E' ω ≠ project2 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, Uniform2 (pair2 E₁ E₂) ∧ prob (fun ω => E₁ ω ≠ project2 _ X ω ∨ E₂ ω ≠ project2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, PrimePowerApproximation s E (fun ω => X ω + Q * Y ω) →
        dist (stabilizerProj (fun ω => X ω + Q * Y ω) (x (linearCombo E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.invLambdaPow c := by
  filter_upwards [ArithmeticCore.Scales.eventually_good_prime_parameters n h₀,
    ArithmeticCore.Scales.eventually_scaled_bound_le_exception (c + 1) (ArithmeticCore.Scales.with_exponent_bounds (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_lambda_power_absorption 8 0 c (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_le_lambda 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ hSizeParams hEPrimeUniform hi hProbEPrime
  clear hBeLower
  obtain ⟨L₀, hLBase, hLAux⟩ := hSizeParams.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := ArithmeticCore.Scales.exists_affine_residue_proj_coupling (num p) hx hx' le hLBase hLAux hEPrimeUniform hi hProbEPrime
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (entropyError_nonneg s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end AuxiliaryTheory.PrimeCoordinates
