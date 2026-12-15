/- Reading edition
Bounds an exponentially damped mass times mass of the half-twisted test function by the
product of the two oppositely weighted integrals, after establishing boundedness and
interval integrability.
-/

module

public import P.Zeta.L.LogDerivativePairingDefinitions

@[expose] public section

namespace ZetaTheory

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace ThetaIntegral

theorem bounded_of_bounded_variation_zero_outside {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hbv : BoundedVariationOn g (Set.Icc 0 T)) (hz : ∀ u, u ∉ Set.Icc 0 T → g u = 0) :
    ∃ M : ℝ, ∀ u, |g u| ≤ M := by
  refine ⟨|g 0| + (eVariationOn g (Set.Icc 0 T)).toReal, fun u => ?_⟩
  by_cases hu : u ∈ Set.Icc 0 T
  · have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
    have h2 : dist (g u) (g 0) ≤ (eVariationOn g (Set.Icc 0 T)).toReal := by
      rw [dist_edist]
      exact ENNReal.toReal_mono hbv (eVariationOn.edist_le g hu h0)
    rw [Real.dist_eq] at h2
    have h3 := abs_sub_abs_le_abs_sub (g u) (g 0)
    linarith
  · rw [hz u hu, abs_zero]
    exact add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg

theorem interval_integrable_mul_continuous {T : ℝ} (hT : 0 ≤ T) {F : G → ℝ → ℝ} (hF : IsBoundedVariationSupported T F) (τ : G)
    {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun u => F τ u * g u) volume 0 T := by
  obtain ⟨hm, hbv, hz⟩ := hF τ
  obtain ⟨M, hM⟩ := bounded_of_bounded_variation_zero_outside hT hbv hz
  have hI : IntervalIntegrable (F τ) volume 0 T :=
    (intervalIntegrable_const (c := M)).mono_fun hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        show ‖F τ u‖ ≤ |M|
        rw [Real.norm_eq_abs]
        exact (hM u).trans (le_abs_self M))
  exact hI.mul_continuousOn hg.continuousOn

end ThetaIntegral

theorem exp_mass_le_product_integrals {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) {F : G → ℝ → ℝ}
    (hF : IsBoundedVariationSupported T F) (hpos : ∀ τ u, 0 ≤ F τ u) :
    Real.exp (-(δ * T)) * (dampedMass T (expHalfTwist F) * mass2 T (expHalfTwist F)) ≤
      (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u))) *
        (∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u)) := by
  have hint := fun τ {g : ℝ → ℝ} (hg : Continuous g) => ThetaIntegral.interval_integrable_mul_continuous hT hF τ hg
  have h1 : dampedMass T (expHalfTwist F) = ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-(u / 2)) := by
    unfold dampedMass
    refine Finset.sum_congr rfl fun τ _ => intervalIntegral.integral_congr fun u _ => ?_
    simp only [expHalfTwist]
    rw [show -(u / 2) = u / 2 + -u by ring, Real.exp_add]
    ring
  have h2 : mass2 T (expHalfTwist F) = ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (u / 2) := by
    unfold mass2
    refine Finset.sum_congr rfl fun τ _ => intervalIntegral.integral_congr fun u _ => ?_
    simp only [expHalfTwist]
    ring
  have hFirstNonneg : 0 ≤ dampedMass T (expHalfTwist F) := by
    rw [h1]
    exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
      fun u _ => mul_nonneg (hpos τ u) (Real.exp_pos _).le
  have hSecondNonneg : 0 ≤ mass2 T (expHalfTwist F) := by
    rw [h2]
    exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
      fun u _ => mul_nonneg (hpos τ u) (Real.exp_pos _).le
  have hA : dampedMass T (expHalfTwist F) ≤
      ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp (-((1 / 2 - δ) * u)) := by
    rw [h1]
    refine Finset.sum_le_sum fun τ _ => ?_
    refine intervalIntegral.integral_mono_on hT (hint τ (by fun_prop)) (hint τ (by fun_prop))
      fun u hu => ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hpos τ u)
    nlinarith [mul_nonneg hδ hu.1]
  have hB : Real.exp (-(δ * T)) * mass2 T (expHalfTwist F) ≤
      ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u * Real.exp ((1 / 2 - δ) * u) := by
    rw [h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT ((hint τ (by fun_prop)).const_mul _)
      (hint τ (by fun_prop)) fun u hu => ?_
    have hExpLe : Real.exp (-(δ * T)) * Real.exp (u / 2) ≤ Real.exp ((1 / 2 - δ) * u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hδ (sub_nonneg.mpr hu.2)]
    calc Real.exp (-(δ * T)) * (F τ u * Real.exp (u / 2))
        = F τ u * (Real.exp (-(δ * T)) * Real.exp (u / 2)) := by ring
      _ ≤ F τ u * Real.exp ((1 / 2 - δ) * u) := mul_le_mul_of_nonneg_left hExpLe (hpos τ u)
  calc Real.exp (-(δ * T)) * (dampedMass T (expHalfTwist F) * mass2 T (expHalfTwist F))
      = dampedMass T (expHalfTwist F) * (Real.exp (-(δ * T)) * mass2 T (expHalfTwist F)) := by ring
    _ ≤ _ := mul_le_mul hA hB (mul_nonneg (Real.exp_pos _).le hSecondNonneg) (hFirstNonneg.trans hA)

end ZetaTheory
