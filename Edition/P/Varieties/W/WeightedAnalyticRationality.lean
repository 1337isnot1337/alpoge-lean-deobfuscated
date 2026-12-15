/- Reading edition
Combines scaled embeddings, density of chart nonvanishing, the exponential Hessian bound,
and division of vanishing sections to prove a rationality statement for weighted analytic
functions with power of two scale bounds.
-/

import P.Varieties.A.AnalyticAbcAssemblyChain
import P.Varieties.W.WeightedIntegralBlowupBounds
import P.Varieties.A.AnalyticLowerBoundTruncation

open MvPolynomial Metric Filter Topology ArithmeticCore ArithmeticCore.Hyperbolic2

namespace ProjectiveVarieties2
open AnalyticLowerBoundTruncation

theorem weighted_analytic_rationality : LocalAnalyticChartExists → chartNonvanishingDensity → ExpSubharmonicHessianBound → VanishingSectionDivision → PeriodParametrizationExists → weightedAnalyticRationality := by
  intro hMinorsExist dp hParamBounded hCentralizer cp E _ _ p m A τ δ₀ δ y hScaledLe hTagCapacity hFirstIndexCard W π B c ⟨φ₀, p0⟩ hGraphBound sh
  have hRadiusExists : ∀ φ : A →ₐ[ℂ] ℂ, ∃ R, 1 ≤ R ∧ ∀ i, ‖φ (y i)‖ ≤ R := fun φ => ⟨1 + ‖fun i => φ (y i)‖, le_add_of_nonneg_right (norm_nonneg _),
    fun i => (norm_le_pi_norm (fun i => φ (y i)) i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have hWNonneg : ∀ φ, 0 ≤ W φ := fun φ => let ⟨R, a, b⟩ := hRadiusExists φ; (hGraphBound φ R a b).1
  have den : ∀ g : A, g ≠ 0 → ∃ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 ∧ 0 < W φ := fun g hStepAux5 => by
    obtain ⟨B₀, c₀, hB0Spec, hMinorsExist⟩ := hMinorsExist ℂ E p m A τ δ₀ δ y hScaledLe hTagCapacity hFirstIndexCard
    obtain ⟨R, hOneLeR, hR⟩ := hRadiusExists φ₀
    obtain ⟨Φ, s, e, -⟩ := hMinorsExist φ₀ R hOneLeR hR
    have m₀ := mem_ball_self (x := fun i => φ₀ (τ i)) (show 0 < (B₀ * R ^ c₀)⁻¹ by positivity)
    have ev := (sh _ Φ s _ m₀).1.eventually (lt_mem_nhds (show 0 < W (Φ fun i => φ₀ (τ i)) from e.symm ▸ p0))
    obtain ⟨w, hw⟩ := (((dp ℂ E p m A τ δ₀ δ y hScaledLe hTagCapacity hFirstIndexCard g hStepAux5).2 _ Φ s _ m₀).and_eventually ev).exists
    exact ⟨Φ w, hw⟩
  have step : ∀ g₀ : A, g₀ ≠ 0 → (∃ f : A, f ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ f ≠ 0 → 0 < W φ) ∧ ((∀ φ : A →ₐ[ℂ] ℂ, φ g₀ ≠ 0 → 0 < W φ) →
      ∃ f g : A, g ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 → 0 < W φ ∧ π φ = φ f / φ g) := fun g₀ h0 => by
    obtain ⟨Z, ev, g₁, B', c', g1, h1, h2, h3, h4⟩ := cp E p m A τ δ₀ δ y hScaledLe hTagCapacity hFirstIndexCard g₀ h0
    obtain ⟨B'', d, -, hd⟩ := PeriodSectionProof.card_weightLevel_sqrt_growth Z.additional_joint_input_proof
    have u0 : ∀ q ∈ Z.periodPoints2, (eval q.1 Z.additional_joint_input_proof ^ ((d + c') * c))⁻¹ ≠ 0 := fun q hq => inv_ne_zero (pow_ne_zero _ hq.2)
    have hContOn : ∀ U t, Z.IsLocalSection U t → ContinuousOn (fun ξ => W (ev (ξ, t ξ)) * ‖(eval ξ Z.additional_joint_input_proof ^ ((d + c') * c))⁻¹‖) U := fun U t s ξ hξ =>
      ((sh U _ (h2 U t s) ξ hξ).1.mul (analyticAt_inv_eval_pow Z.additional_joint_input_proof _ (s.2.2 ξ hξ).2).continuousAt.norm).continuousWithinAt
    obtain ⟨S, ⟨q₀, m₀, S0⟩, S1, hSBound⟩ := hCentralizer p ((d + c') * c + c) Z (fun q => W (ev q) * ‖(eval q.1 Z.additional_joint_input_proof ^ ((d + c') * c))⁻¹‖) (fun q => π (ev q))
      (|B| * (|B''| + |B'|) ^ c)
      ⟨fun q _ => mul_nonneg (hWNonneg _) (norm_nonneg _), by
        obtain ⟨φ, a, b⟩ := den g₁ g1
        obtain ⟨q, hq, rfl⟩ := h3 φ a
        exact ⟨q, hq, mul_pos b (norm_pos_iff.2 (u0 q hq))⟩, hContOn, fun ε ε0 U t s =>
        ⟨⟨(((hContOn U t s).sup continuousOn_const).log fun ξ _ => (lt_max_of_lt_right ε0).ne').upperSemicontinuousOn,
          fun ξ _ => ⟨Real.log ε, .of_forall fun _ => Real.log_le_log ε0 (le_max_right _ _)⟩⟩,
        fun ξ hξ ψ a b v => hParamBounded p _ ψ ξ v 0 (eq_zero_of_zsmul_eq_zero a ξ) b
          (line_lower_bound_mul_norm_max (W := fun ξ => W (ev (ξ, t ξ))) (analyticAt_inv_eval_pow Z.additional_joint_input_proof _ (s.2.2 ξ hξ).2) (u0 _ (s.2.2 ξ hξ)) ε0 v fun h => ((sh U _ (h2 U t s) ξ hξ).2.2 h).2 v)⟩⟩
      (fun U t s ξ hξ w => by
        obtain ⟨C, hC⟩ := (sh U _ (h2 U t s) ξ hξ).2.1 ((mul_eq_zero.1 w).resolve_right (norm_ne_zero_iff.2 (u0 _ (s.2.2 ξ hξ))))
        exact linear_vanish_bound_mul_norm (W := fun ξ => W (ev (ξ, t ξ))) (analyticAt_inv_eval_pow Z.additional_joint_input_proof _ (s.2.2 ξ hξ).2).continuousAt hC)
      fun q hq => scaled_bound_le2 hq.2 (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (h1 q hq).2 (hd q.1) fun R a b => (hGraphBound (ev q) R a b).2
    obtain ⟨f, g, -, e, hAtZero3⟩ := h4 S
    have hAtZero3 : f ≠ 0 := fun h => S0 (hAtZero3 h q₀ m₀)
    refine ⟨⟨f * g₁, mul_ne_zero hAtZero3 g1, fun φ h => ?_⟩, fun pos => ?_⟩
    · rw [map_mul, mul_ne_zero_iff] at h
      obtain ⟨q, hq, rfl⟩ := h3 φ h.2
      refine (hWNonneg _).lt_of_ne' fun w => h.1 ?_
      rw [e q hq, S1 q hq (mul_eq_zero_of_left w _), mul_zero]
    · obtain ⟨S', hS'⟩ := hSBound (fun U t s ξ hξ => ((sh U _ (h2 U t s) ξ hξ).2.2 (pos _ (h1 _ (s.2.2 ξ hξ)).1)).1.differentiableAt.differentiableWithinAt)
        fun q hq => mul_pos (pos _ (h1 q hq).1) (norm_pos_iff.2 (u0 q hq))
      obtain ⟨f', g', hStepAux5, e', -⟩ := h4 S'
      refine ⟨f' * g * g₁, g' * f * g₁, mul_ne_zero (mul_ne_zero hStepAux5 hAtZero3) g1, fun φ h => ?_⟩
      obtain ⟨q, hq, rfl⟩ := h3 φ (right_ne_zero_of_mul (map_mul φ _ g₁ ▸ h))
      refine ⟨pos _ (h1 q hq).1, eq_div_of_mul_eq h ?_⟩
      simp only [map_mul, e q hq, e' q hq, hS' q hq]
      ring
  obtain ⟨f, hAtZero3, h⟩ := (step 1 one_ne_zero).1
  exact (step f hAtZero3).2 h

end ProjectiveVarieties2
