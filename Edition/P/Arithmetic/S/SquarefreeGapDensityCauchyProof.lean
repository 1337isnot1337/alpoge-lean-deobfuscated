/- Reading edition
Compares the gap density at N with an exact periodic density modulo (z!)² within
1/(2(j+1)), then combines two such comparisons to prove the Cauchy estimate.
-/

module
public import P.Arithmetic.S.SquarefreeGapDensityCauchyEstimates
public import P.Arithmetic.P.PeriodicSquarefreeGapApproximation

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

namespace GapDensityCauchyFromHyps

theorem gap_density_near_periodic (hper : PeriodicCountingEstimate) (hErrorBound19 : SieveGapPredicatePeriodic)
    (hdiff : SquarefreeGapSieveApprox) {g j z N : ℕ} (hg : 1 ≤ g) (hz : z = 8 * (g + 1) * (j + 1) + 1)
    (hMN : 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g ≤ N) (hqAux3 : 8 * (j + 1) * z.factorial ^ 2 ≤ N) :
    |({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ nextSquarefreeGap m = g}.ncard : ℝ) / N -
        ({m : ℕ | m < z.factorial ^ 2 ∧ isSievedGap z g m}.ncard : ℝ) / (z.factorial ^ 2 : ℕ)| ≤
      1 / (2 * ((j : ℝ) + 1)) := by
  have hqPos2 : 0 < z.factorial ^ 2 := by positivity
  have hNPos : (0 : ℝ) < N := by
    have : 0 < N := lt_of_lt_of_le (by positivity) hqAux3
    exact_mod_cast this
  have hNBound18 : 8 * ((j : ℝ) + 1) * ((z.factorial ^ 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hqAux3
  have hzStep : (z : ℝ) = 8 * ((g : ℝ) + 1) * ((j : ℝ) + 1) + 1 := by rw [hz]; push_cast; ring
  have hcb := FixedGapDensityReduction.sieve_error_le_mul_of_thresholds (g := g) (z := z) (M := 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1)
    (N := N) (η := 1 / (4 * ((j : ℝ) + 1))) (by positivity)
    (by rw [hzStep]; field_simp; nlinarith)
    (by push_cast; field_simp; nlinarith) hMN
  have hs2 := hdiff z g N (by omega) hg
  have hpc := hper (isSievedGap z g) _ hqPos2 (fun m => hErrorBound19 z g m) N
  have hQPos3 : (0 : ℝ) < ((z.factorial ^ 2 : ℕ) : ℝ) := by exact_mod_cast hqPos2
  generalize ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ nextSquarefreeGap m = g}.ncard : ℝ) = a at *
  generalize ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ isSievedGap z g m}.ncard : ℝ) = b at *
  generalize ({m : ℕ | m < z.factorial ^ 2 ∧ isSievedGap z g m}.ncard : ℝ) = c at *
  generalize ((z.factorial ^ 2 : ℕ) : ℝ) = q at *
  have hTwoBound3 : 2 * q ≤ 1 / (4 * ((j : ℝ) + 1)) * N := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; nlinarith
  have hDegree : |a - c / q * N| ≤ 1 / (2 * ((j : ℝ) + 1)) * N := by
    calc |a - c / q * N| ≤ |a - b| + |b - c / q * N| := abs_sub_le a b _
      _ ≤ 1 / (4 * ((j : ℝ) + 1)) * N + 1 / (4 * ((j : ℝ) + 1)) * N := by linarith
      _ = 1 / (2 * ((j : ℝ) + 1)) * N := by field_simp; ring
  have e : a / N - c / q = (a - c / q * N) / N := by field_simp
  rw [e, abs_div, abs_of_pos hNPos, div_le_iff₀ hNPos]
  exact hDegree

end GapDensityCauchyFromHyps

open GapDensityCauchyFromHyps in
theorem gap_density_cauchy_proof : GapDensityCauchyFromHyps := by
  intro hper hErrorBound19 hdiff g hg j N N' hN hN'
  have hM : ∀ {N}, gapErrorTerm g j ≤ N → 128 * (g + 1) ^ 2 * (j + 1) ^ 2 + 1 + g ≤ N :=
    fun h => by unfold gapErrorTerm at h; omega
  have hq : ∀ {N}, gapErrorTerm g j ≤ N → 8 * (j + 1) * (8 * (g + 1) * (j + 1) + 1).factorial ^ 2 ≤ N :=
    fun h => by unfold gapErrorTerm at h; omega
  have h1 := gap_density_near_periodic hper hErrorBound19 hdiff hg rfl (hM hN) (hq hN)
  have h2 := gap_density_near_periodic hper hErrorBound19 hdiff hg rfl (hM hN') (hq hN')
  calc _ ≤ _ := abs_sub_le _ _ _
    _ ≤ 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) := by
        rw [abs_sub_comm] at h2; exact add_le_add h1 h2
    _ = 1 / ((j : ℝ) + 1) := by field_simp; ring

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
