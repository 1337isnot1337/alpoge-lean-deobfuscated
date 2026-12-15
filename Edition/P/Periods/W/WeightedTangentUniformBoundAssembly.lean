/- Reading edition
Assembles uniform arithmetic bounds from bounded period data, verifies divisibility of the
polarization factorial by nine, and applies weighted tangent height estimates.
-/

import P.Periods.G.GoodReductionClassCounting
import P.Periods.C.CertificateBoundsFromEightfoldHeights

namespace PeriodLatticeRealization.Witnesses

open AbelianVarietyGalois NumberField Module

theorem GeneratedByShort.isBounded3 {β n S : ℕ} (s : GeneratedByShort β n S) : Bounded2 β n S := by
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgNumbers →+* ℂ := (IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ)
  have key (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (hd : finrank ℚ K ≤ min β n) (additional_joint_input_proof : (discr K).natAbs ≤ n)
      (good : HasGoodReductionAbove β n A) (F : UniformizationData A e (dim A)) :=
    have ⟨d₁, d₃⟩ := le_min_iff.1 hd
    have ⟨χ, hχ⟩ := (exists_period_data_and_finite_fixers K).1
    have ⟨_, hE, inv⟩ := s.exists_polarization2 K A e _ F d₁ good.1 ⟨d₃, additional_joint_input_proof⟩ good.2 χ hχ
    show ∃ X, F.IsUniformizedBy X ∧ _ from (F.exists_period_representation4 hχ hE (Nat.factorial_ne_zero _) inv).imp fun X cover => ⟨cover,
      s.exists_bounded_split_torsion_values (presentationTorsionLevel β (dimensionAdjustedFactorialBound β S).factorial) K A e _ F d₁ good.1 ⟨d₃, additional_joint_input_proof⟩ good.2 _
        (presentationTorsionLevel (dim A) (dimensionAdjustedFactorialBound β S).factorial) X (by unfold presentationTorsionLevel relationDegree2; positivity)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (theta_dimension_bound_mono (by positivity) good.1)))
        ((dvd_mul_right _ _).mul_right _) cover⟩
  refine ⟨s.exists_polarization2, fun K _ A hd additional_joint_input_proof good => ?_, fun K _ A hn hd additional_joint_input_proof good => ?_, s.bound_of_le2⟩
  all_goals
    obtain ⟨F⟩ := ((exists_period_data_and_finite_fixers K).2 A e).1
    obtain ⟨X, cover, c, ω, c₀, h, low⟩ := key K A hd additional_joint_input_proof good F
  · unfold projectivePresentationBound
    exact cover.bounded_presentation_of_torsion_values exists_period_data_and_finite_fixers galois_descent_of_period_matrices good.1 (le_min_iff.1 hd).2 c₀ h low
  · obtain ⟨m, C, p, q, u, -⟩ := exists_small_standard_certificate exists_period_data_and_finite_fixers galois_descent_of_period_matrices theta_reduction_criterion lattice_theta_spanning cover good.1 hn
      (le_min_iff.1 hd).2 ((inertia_discriminant_criterion K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
        (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans additional_joint_input_proof)) ⟨le_rfl, good.2⟩ c₀ h low rfl rfl
    simp only [presentationCoefficientBound]
    exact ⟨m, C, p, q, u⟩

theorem nine_dvd_adjusted_factorial (b S : ℕ) : 9 ∣ (dimensionAdjustedFactorialBound b S).factorial := by
  unfold dimensionAdjustedFactorialBound levelSixteenFactorialBound combinedFactorialProductBound
  generalize sumOfFactorialBounds _ + _ = t
  have : 0 < (16 ^ t) ^ t := by positivity
  exact Nat.dvd_factorial (by decide) (le_trans (by omega) ((Nat.self_le_factorial _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))))

theorem uniform_bounds_of_weighted_tangent : UniformBoundsOfWeightedTangent := fun e _ h _ _ _ p =>
  (isPolarizedBound_of_level (theta_bounds_of_weighted_tangent h) (rigidity_level_dvd_scaled_level e) p).isBounded3

end PeriodLatticeRealization.Witnesses
