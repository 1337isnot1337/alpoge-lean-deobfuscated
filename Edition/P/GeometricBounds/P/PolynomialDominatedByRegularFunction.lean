/- Reading edition
Constructs for any regular function on a finite cover a multivariate polynomial
nonvanishing wherever the function is fiberwise nonvanishing whose discriminant-weighted
evaluation is bounded by a constant multiple of the function norm.
-/

import P.GeometricBounds.F.FiberSumsAndLocalSectionUniqueness
import P.GeometricBounds.N.NormalizedPolynomialDistanceBounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace RegularLowerBound

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}

theorem exists_poly_dominated_by_regular (sh : BranchedDomainBasicProperties) (li : Liouville) (hU : U.IsFiniteCover) {f : X → ℂ} (hf : U.IsRegularFunction f) :
    ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ), ∃ C > (0 : ℝ),
      (∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (∀ x ∈ U.stableLead ξ, f x ≠ 0) → MvPolynomial.eval ξ Q ≠ 0) ∧
      ∀ x ∈ U.Ω, normalizedEvalNorm U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * ‖f x‖ := by
  obtain ⟨boundConst, a, C₀, hC₀⟩ := hf
  set m := a * (U.Δ.totalDegree + 1)
  set F : X → ℂ := fun x => MvPolynomial.eval (U.p x) U.Δ ^ a * f x with hF
  have hC : (1 : ℝ) ≤ max C₀ 1 := le_max_right _ _
  set C := max C₀ 1
  have hFBound : ∀ x ∈ U.Ω, ‖F x‖ ≤ C * (1 + normSq2 (U.p x)) ^ m := fun x hx => by
    rw [hF, norm_mul, norm_pow]
    exact (hC₀ x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos (one_add_sum_norm_sq_pos _) _).le)
  obtain ⟨Q, hQ⟩ := fiber_prod_eq_polynomial sh li hU (holomorphic_mul (holomorphic_pow (holomorphic_eval_proj U.Δ) a) boundConst) hFBound
  obtain ⟨C', hC', hΔ⟩ := exists_pos_norm_eval_le U.Δ
  obtain ⟨K, hK, hKBound⟩ := exists_distance_ratio_mul_bound U.Δ
  refine ⟨Q, m * U.indexWeight + U.Δ.totalDegree * a, K ^ (m * U.indexWeight + U.Δ.totalDegree * a) * (C ^ U.indexWeight * C' ^ a),
    by positivity, fun ξ hξ hXiInv => ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr, σ, -, -, hb⟩ := exists_ball_sections_bij_on_fibers sh hU hξ
    have hbij := hb ξ (mem_ball_self hr)
    rw [← hQ ξ hξ, finprod_eq_prod_of_bij_on hbij]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    have hi := hbij.mapsTo (mem_univ i)
    exact mul_ne_zero (pow_ne_zero _ (hU.2.1 _ hi.1)) (hXiInv _ hi)
  · have hξ := hU.2.1 x hx
    obtain ⟨r, hr, σ, -, -, hb⟩ := exists_ball_sections_bij_on_fibers sh hU hξ
    have hbij := hb _ (mem_ball_self hr)
    obtain ⟨j, -, hj⟩ := hbij.surjOn (show x ∈ U.stableLead (U.p x) from ⟨hx, rfl⟩)
    set T := 1 + normSq2 (U.p x)
    have hT : 1 ≤ T := one_le_one_add_sum_norm_sq _
    have hB : 1 ≤ C * T ^ m := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hT)
    have hProdLe : ∏ i ∈ Finset.univ.erase j, ‖F (σ i (U.p x))‖ ≤ (C * T ^ m) ^ U.indexWeight := by
      refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (g := fun _ => C * T ^ m) fun i _ => ?_).trans ?_
      · have hi := hbij.mapsTo (mem_univ i)
        have := hFBound _ hi.1
        rwa [show U.p (σ i (U.p x)) = U.p x from hi.2] at this
      · rw [Finset.prod_const]
        exact pow_le_pow_right₀ hB ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)
    have hEvalLe : ‖MvPolynomial.eval (U.p x) Q‖ ≤ (C' * T ^ U.Δ.totalDegree) ^ a * ‖f x‖ * (C * T ^ m) ^ U.indexWeight := by
      rw [← hQ _ hξ, finprod_eq_prod_of_bij_on hbij, norm_prod,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), show σ j (U.p x) = x from hj]
      refine mul_le_mul ?_ hProdLe (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hΔ _) _) (norm_nonneg _)
    have hρ := normalized_eval_norm_nonneg U.Δ (U.p x)
    calc normalizedEvalNorm U.Δ (U.p x) ^ (m * U.indexWeight + U.Δ.totalDegree * a) * ‖MvPolynomial.eval (U.p x) Q‖
        ≤ normalizedEvalNorm U.Δ (U.p x) ^ (m * U.indexWeight + U.Δ.totalDegree * a) *
          ((C' * T ^ U.Δ.totalDegree) ^ a * ‖f x‖ * (C * T ^ m) ^ U.indexWeight) :=
          mul_le_mul_of_nonneg_left hEvalLe (pow_nonneg hρ _)
      _ = (normalizedEvalNorm U.Δ (U.p x) * T) ^ (m * U.indexWeight + U.Δ.totalDegree * a) * (C ^ U.indexWeight * C' ^ a * ‖f x‖) := by
          simp only [mul_pow, pow_add, pow_mul]; ring
      _ ≤ K ^ (m * U.indexWeight + U.Δ.totalDegree * a) * (C ^ U.indexWeight * C' ^ a * ‖f x‖) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hKBound _) _) (by positivity)
      _ = _ := by ring

end RegularLowerBound

end ArithmeticCore.MilnorWood2.ChartCover2
