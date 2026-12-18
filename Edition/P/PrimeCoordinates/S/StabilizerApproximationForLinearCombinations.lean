/- Reading edition
Bounds the error between a stabilizer projection of a box combination and a polar family
evaluated at a prime power approximation of X + QY.
-/

import P.PrimeCoordinates.B.BoxWitnessConstruction
import P.PrimeCoordinates.P.PrimePowerShiftErrorEstimates
import P.PrimeCoordinates.R.ResidueCouplingsAndTowerProjections
import P.PrimeCoordinates.T.TowerApproximationStepAssembly
import P.Arithmetic.S.ScaleFilterAndPowerEstimates
import P.PrimeCoordinates.A.ArithmeticRegimeCombinedResidueLift
import P.PrimeCoordinates.A.ArithmeticScaleRegimeParameterSet
import P.PrimeCoordinates.T.TowerBudgetsAndStabilizerApproximation

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.Scale3.logT]
open MetricCone TowerApproximation
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.ArithmeticCore.Scale3.exists_pair_approx_linear_combination (c : ℕ)
    [ArithmeticCore.Scale3.Control (n : ℝ)] [ArithmeticCore.Scale3.Control (C₀ : ℝ)] (hBeLe2 : 4 * c + 5 ≤ ArithmeticCore.Scale3.logT.be) :
        ∀ᶠ s : Sc in ArithmeticCore.Scale3.scaleFilter, ∀ (p : PrimeInDyadicInterval C₀ s.J) (W : ResidueClosureModel p.1) [W.IsDense]
    (x x' : (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : SampleDomain → ℤ) (Q : ℤ)
    (E' : SampleDomain → ZMod ((p.1 : ℕ) ^ n)),
    EquivariantPolarFamily x → EquivariantPolarFamily x' → Le x (partitionValue W) → Le x' (partitionValue W) → Loc X → Loc Y →
            HasUniformPrimePowerApproximations s n C₀ (fun ω => X ω + Q * Y ω) →
    Uniform2 E' → Indep E' (fun ω => X ω + Q * Y ω) → prob (fun ω => E' ω ≠ project2 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, Uniform2 (pair2 E₁ E₂) ∧ prob (fun ω => E₁ ω ≠ project2 _ X ω ∨ E₂ ω ≠ project2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, PrimePowerApproximation s E (fun ω => X ω + Q * Y ω) →
        dist (stabilizerProj (fun ω => X ω + Q * Y ω) (x (linearCombo E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.invLambdaPow c := by
  filter_upwards [ArithmeticCore.Scale3.eventually_good_prime_parameters n h₀,
    ArithmeticCore.Scale3.eventually_scaled_bound_le_exception (c + 1) (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scale3.eventually_lambda_power_absorption 8 0 c (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scale3.eventually_le_lambda 1 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ eventually_sizeParams_of_large_radius hEPrimeNondegenerate hi hFourMulAddLe
  clear hBeLe2
  obtain ⟨L₀, hLBase, hLAux⟩ := eventually_sizeParams_of_large_radius.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := ArithmeticCore.Scale3.exists_affine_residue_proj_coupling (num p) hx hx' le hLBase hLAux hEPrimeNondegenerate hi hFourMulAddLe
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (entropyError_nonneg s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end AuxiliaryTheory.PrimeCoordinates
