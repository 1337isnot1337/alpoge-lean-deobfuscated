/- Reading edition
For equivariant x, x', uniform L₀ near V = X + Q*Y and E' near Y independent of V,
independent coupling gives a uniform pair for (X, Y) and bounds stabilizerProj error.
-/

import P.PrimeCoordinates.T.TowerScaleAndBudgetBounds
import P.Arithmetic.A.AsymptoticScaleFilterBounds
import P.PrimeCoordinates.A.ArithmeticApproximationParameters
import P.PrimeCoordinates.R.ResidueCouplingsAndTowerProjections

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
variable [ArithmeticCore.Scales.ScaleConfig]
open MetricCone
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : ArithmeticCore.Scales.ParameterSet s n C₀ p)
include h
theorem _root_.ArithmeticCore.Scales.exists_affine_residue_proj_coupling {x x' : (SampleDomain → ZMod (p ^ n)) → W.M.F} {X Y : SampleDomain → ℤ} {Q : ℤ} {E' L₀ : SampleDomain → ZMod (p ^ n)} (hx : EquivariantPolarFamily x)
    (hx' : EquivariantPolarFamily x') (le : Le x (partitionValue W)) (hNondegL : Uniform2 L₀)
    (hLZeroError : prob (fun ω => L₀ ω ≠ project2 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (hEPrimeNondegenerate : Uniform2 E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (hEPrimeError : prob (fun ω => E' ω ≠ project2 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, Uniform2 (pair2 E₁ E₂) ∧ prob (fun ω => E₁ ω ≠ project2 _ X ω ∨ E₂ ω ≠ project2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, PrimePowerApproximation s E (fun ω => X ω + Q * Y ω) →
        dist (stabilizerProj (fun ω => X ω + Q * Y ω) (x (linearCombo E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * entropyError s := by
  obtain ⟨hInvJPow4Nonneg, hTenMulInvJPow4⟩ := h.inv_J_pow_nonneg_and_ten_mul_le 4
  obtain ⟨hInvJPow3Nonneg, hTenMulInvJPow3⟩ := h.inv_J_pow_nonneg_and_ten_mul_le 3
  set V := fun ω => X ω + Q * Y ω with hV
  have hCastFactors : determinedBy (project2 (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, hCoupling, iL, hCouplingError⟩ := exists_indep_coupling_le_error hi.symm hCastFactors hNondegL
  replace hCouplingError := hCouplingError.trans hLZeroError
  obtain ⟨u₁, i₁⟩ := nondegenerate_indep_sub (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) hCoupling (indep_of_determined_left iL (fst_factors_through_pair _ _))
    (by prove_determined_by)
  refine ⟨_, E', uniform_pair_of_indep u₁ hEPrimeNondegenerate i₁, ?_, fun E hE => ?_⟩
  · refine (event_measure_le_add_of_imp_or hCouplingError hEPrimeError fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, project2, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show linearCombo (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [linearCombo], box_comm,
    proj_box_eq_of_indep iL.symm (snd_factors_through_pair _ _) (hx'.inFixedPolar _ hEPrimeNondegenerate) (hx'.eqv.invariant_of_uniform hEPrimeNondegenerate) ((hx.eqv.invariant_of_uniform hCoupling).mono (fst_factors_through_pair _ _))]
  have d₁ := dist_stabilizer_proj_of_approx h.two_le_J h.log_card_prime_power_le_J hx.eqv (approx_le_zero_of_le_partition le) hCoupling hi.2.1 hCastFactors hCouplingError (by linarith)
  have d₂ := dist_apply_le_of_disagreement h.two_le_J h.log_card_prime_power_le_J hx.eqv (approx_le_zero_of_le_partition le) hCoupling hE.1
    ((event_measure_le_add_of_imp_or hCouplingError hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (stabilizerProj V (x L)) (x E) (x L)]
end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
