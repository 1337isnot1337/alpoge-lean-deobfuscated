/- Reading edition
Combines real and lattice period lower bounds with positivity of the invariant size to
derive a uniform estimate with an adjusted constant.
-/

module
public import P.Consequences.E.EllipticLSeriesPeriodBoundStatements

@[expose] public section

namespace ArithmeticResults

open StatementData Real CongruenceSubgroup

private theorem invariant_size_eq_max_real_invariants (W : WeierstrassCurve ℤ) :
    invariantSize (W.map (Int.castRingHom ℂ)) =
      max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) := by
  simp only [invariantSize, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom,
    Complex.norm_intCast, sq_abs]

private theorem invariant_size_int_map_pos (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < invariantSize (W.map (Int.castRingHom ℂ)) := by
  rw [invariant_size_eq_max_real_invariants]
  simp only [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom]
  by_cases h4 : W.c₄ = 0
  · have h6 : W.c₆ ≠ 0 := by
      intro h6
      apply hΔ
      have h := W.c_relation
      rw [h4, h6] at h
      norm_num at h
      exact h
    have hc6Ne : (W.c₆ : ℝ) ≠ 0 := by exact_mod_cast h6
    exact lt_max_of_lt_right (by positivity)
  · have hc4Ne : (W.c₄ : ℝ) ≠ 0 := by exact_mod_cast h4
    exact lt_max_of_lt_left (pow_pos     (abs_pos.mpr hc4Ne) 3)

private theorem one_third_le_invariant_root_mul_period (hRealPeriod4 : RealPeriodLowerBound) (hSP : LatticePeriodLowerBound)
    {W : WeierstrassCurve ℤ} {L : PeriodPair} (hΔ : W.Δ ≠ 0)
    (hL : IsCompatiblePeriodPair (W.map (Int.castRingHom ℂ)) L) {Ω : ℝ}
    (hOmegaCases2 : Ω = realPeriod (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) :
    1 / 3 ≤ invariantSize (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω := by
  have hCurveFacts := invariant_size_int_map_pos W hΔ
  set S := invariantSize (W.map (Int.castRingHom ℂ)) with hS
  have hSRootPos : 0 < S ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hCurveFacts _
  have hneg : S ^ (-(1 / 12 : ℝ)) = (S ^ (1 / 12 : ℝ))⁻¹ := Real.rpow_neg hCurveFacts.le _
  have hOmegaLower : 1 / 3 * (S ^ (1 / 12 : ℝ))⁻¹ ≤ Ω := by
    rcases hOmegaCases2 with rfl | ⟨ω, hω, hOmegaNe7, rfl⟩
    · have hDiscNe : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
        rw [WeierstrassCurve.map_Δ]
        simpa using hΔ
      have h := hRealPeriod4 _ hDiscNe
      rwa [← invariant_size_eq_max_real_invariants W, ← hS, hneg] at h
    · have h := hSP _ L hL ω hω hOmegaNe7
      rw [hneg] at h
      have hinv : 0 ≤ (S ^ (1 / 12 : ℝ))⁻¹ := inv_nonneg.mpr hSRootPos.le
      linarith
  calc (1 / 3 : ℝ) = S ^ (1 / 12 : ℝ) * (1 / 3 * (S ^ (1 / 12 : ℝ))⁻¹) := by
        rw [mul_left_comm, mul_inv_cancel₀ hSRootPos.ne', mul_one]
    _ ≤ S ^ (1 / 12 : ℝ) * Ω := mul_le_mul_of_nonneg_left hOmegaLower hSRootPos.le

theorem uniform_estimate_of_period_bounds : LSeriesDerivativePeriodReduction := by
  intro hIntegralScale hCoeff hSzpiro hRealPeriod4 hSP r δ hδ
  obtain ⟨C, hC⟩ := hSzpiro r δ hδ
  refine ⟨3 * max C 0, ?_⟩
  intro W L M f G θ hCurveData hG hadm Ω hOmegaCases2
  obtain ⟨hΔ, hMinModel, hL, hM, hf⟩ := hCurveData
  have hE := hIntegralScale W hΔ hMinModel
  have hbound := hC M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hadm
  have hBound := one_third_le_invariant_root_mul_period hRealPeriod4 hSP hΔ hL hOmegaCases2
  have hMPowNonneg : 0 ≤ (M : ℝ) ^ (θ + δ) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have hK : 0 ≤ 3 * max C 0 * (M : ℝ) ^ (θ + δ) :=
    mul_nonneg (mul_nonneg (by norm_num) (le_max_right C 0)) hMPowNonneg
  calc ‖iteratedDeriv r G 1‖ ≤ C * (M : ℝ) ^ (θ + δ) := hbound
    _ ≤ max C 0 * (M : ℝ) ^ (θ + δ) := mul_le_mul_of_nonneg_right (le_max_left C 0) hMPowNonneg
    _ = 3 * max C 0 * (M : ℝ) ^ (θ + δ) * (1 / 3) := by ring
    _ ≤ 3 * max C 0 * (M : ℝ) ^ (θ + δ) *
          (invariantSize (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω) :=
        mul_le_mul_of_nonneg_left hBound hK
    _ = _ := by ring

end ArithmeticResults
