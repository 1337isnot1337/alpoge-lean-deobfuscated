/- Reading edition
Bounds polynomial sums with regular coefficients and constructs a polynomial detecting
simultaneous nonvanishing across finite fibers of a base cover.
-/

import P.GeometricBounds.P.PolynomialRootTowerConstruction
import P.GeometricBounds.L.LiouvilleFromRemovableSingularity
import P.GeometricBounds.N.NonvanishingFromCountingPrerequisites

noncomputable section

open Set Filter Topology Metric Polynomial

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials.PolynomialRootTower
open ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

variable {B : Type} [TopologicalSpace B] {U : BranchedDomain B 1} {m : ℕ} {E : Fin (m + 1) → B → ℂ}

omit [TopologicalSpace B] in
private theorem weighted_polynomial_sum_bound {a e : ℕ} {C : ℝ} (hC : 0 < C) {ξ : ComplexVec 2} {x : B} (hx : U.p x = firstCoordinate ξ)
    (h : ∀ i, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖E i x‖ ≤ C * (1 + normSq2 (U.p x)) ^ e) :
    ‖MvPolynomial.eval (firstCoordinate ξ) U.Δ ^ a * ∑ i, E i x * ξ 1 ^ (i : ℕ)‖ ≤ (m + 1) * C * (1 + normSq2 ξ) ^ (e + m) := by
  have h0 := one_le_one_add_sum_norm_sq ξ
  have h1 : ‖ξ 1‖ ≤ 1 + normSq2 ξ := by nlinarith [norm_sq_apply_le_sum_norm_sq ξ 1, sq_nonneg (‖ξ 1‖ - 1)]
  have h2 := base_projection_norm_sq_le ξ
  have h3 := sum_norm_sq_nonneg19 (firstCoordinate ξ)
  rw [hx] at h
  rw [Finset.mul_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => C * (1 + normSq2 ξ) ^ (e + m)) fun i _ => ?_).trans_eq (by simp [mul_assoc])
  rw [← mul_assoc, norm_mul, norm_mul, norm_pow, norm_pow, pow_add, ← mul_assoc]
  refine mul_le_mul ((h i).trans (by gcongr)) ?_ (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans (pow_le_pow_right₀ h0 (Nat.le_of_lt_succ i.2))

theorem exists_polynomial_detecting_fiber_nonzero (l : BoxEstimates) (hU : U.IsFiniteCover) (hE : ∀ i, U.IsRegularFunction (E i)) :
    ∃ Q : MvPolynomial (Fin 2) ℂ, ∀ ξ : ComplexVec 2, MvPolynomial.eval (firstCoordinate ξ) U.Δ ≠ 0 →
      (MvPolynomial.eval ξ Q ≠ 0 ↔ ∀ x ∈ U.stableLead (firstCoordinate ξ), ∑ i, E i x * ξ 1 ^ (i : ℕ) ≠ 0) := by
  obtain ⟨a, C, hC, hb⟩ := exists_uniform_regular_bound hE
  have hbase : Differentiable ℂ firstCoordinate := fun ξ => (analyticAt_base_projection ξ).differentiableAt
  obtain ⟨Q, -, hQ⟩ := liouville_from_removable_singularity l.hyperbolic_inputs_hold (nonvanishing_from_counting l.hyperbolic_inputs_hold l.stepBound4) l.stepBound4 2
    ((a * (U.Δ.totalDegree + 1) + m) * 2 * U.indexWeight) (MvPolynomial.rename (fun _ => 0) U.Δ)
    (fun ξ => ∏ᶠ x ∈ U.stableLead (firstCoordinate ξ), MvPolynomial.eval (firstCoordinate ξ) U.Δ ^ a * ∑ i, E i x * ξ 1 ^ (i : ℕ))
    ((((m + 1) * C) ^ 2) ^ U.indexWeight)
    (fun h => hU.1 (MvPolynomial.rename_injective _ (fun _ _ _ => Subsingleton.elim _ _) (h.trans (map_zero _).symm)))
    (by
      intro ξ hξ
      obtain ⟨r, hr, σ, -, h1, h2⟩ := exists_ball_sections_bij_on_fibers l.hAddition3 hU ((eval_rename_base_projection ξ _).symm.trans_ne hξ)
      have : DifferentiableAt ℂ
          (fun ζ => ∏ j, MvPolynomial.eval (firstCoordinate ζ) U.Δ ^ a * ∑ i, E i (σ j (firstCoordinate ζ)) * ζ 1 ^ (i : ℕ)) ξ := by
        refine (HasFDerivAt.finsetProd fun j _ => DifferentiableAt.hasFDerivAt ?_).differentiableAt
        refine ((((differentiable_mv_polynomial_eval2 U.Δ).comp hbase) ξ).pow a).mul (DifferentiableAt.fun_sum fun i _ => ?_)
        exact ((((hE i).1 _ _ (h1 j)).differentiableAt (ball_mem_nhds _ hr)).comp ξ (hbase ξ)).mul
          ((differentiableAt_apply (𝕜 := ℂ) 1 ξ).pow _)
      refine (this.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [continuous_base_projection.continuousAt.eventually (ball_mem_nhds _ hr)] with ζ hζ
        using finprod_eq_prod_of_bij_on (h2 _ hζ) _)
    (by
      intro ξ hξ
      obtain ⟨r, hr, σ, -, h1, h2⟩ := exists_ball_sections_bij_on_fibers l.hAddition3 hU (eval_rename_base_projection ξ _ ▸ hξ)
      have hm := mem_ball_self (x := firstCoordinate ξ) hr
      have h0 := one_add_sum_norm_sq_pos ξ
      rw [finprod_eq_prod_of_bij_on (h2 _ hm), norm_prod, ← Finset.prod_pow, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
      refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => pow_le_pow_left₀ (norm_nonneg _)
        (weighted_polynomial_sum_bound hC ((h1 j).2.2 _ hm).2 fun i => hb i _ ((h1 j).2.2 _ hm).1) 2).trans_eq (by simp))
  refine ⟨Q, fun ξ hξ => ?_⟩
  obtain ⟨r, hr, σ, -, -, h2⟩ := exists_ball_sections_bij_on_fibers l.hAddition3 hU hξ
  have hσ := h2 _ (mem_ball_self hr)
  rw [← hQ ξ (by rwa [eval_rename_base_projection]), finprod_eq_prod_of_bij_on hσ, Finset.prod_ne_zero_iff, ← hσ.image_eq]
  simp only [Finset.mem_univ, image_univ, forall_mem_range, mul_ne_zero_iff, pow_ne_zero a hξ, ne_eq, forall_const,
    not_false_eq_true, true_and]

theorem exists_parameter_nonzero_on_fiber (hU : U.IsFiniteCover) (hE : ∀ x ∈ U.Ω, ∃ i, E i x ≠ 0) (v : ComplexVec 1) :
    ∃ t : ℂ, ∀ x ∈ U.stableLead v, ∑ i, E i x * t ^ (i : ℕ) ≠ 0 := by
  have hfin : (⋃ x ∈ U.stableLead v, {t : ℂ | ∑ i, E i x * t ^ (i : ℕ) = 0}).Finite := by
    refine (hU.2.2.2 v).biUnion fun x hx => ?_
    obtain ⟨j, hj⟩ := hE x hx.1
    have hPolyNeZero : (∑ i, C (E i x) * X ^ (i : ℕ) : ℂ[X]) ≠ 0 := fun h => hj (by
      simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using congrArg (coeff · j) h)
    refine (finite_setOfPred_isRoot hPolyNeZero).subset fun t ht => ?_
    simpa [eval_finsetSum] using ht
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  exact ⟨t, fun x hx h => ht (mem_iUnion₂.2 ⟨x, hx, h⟩)⟩

theorem specialization_ne_zero_of_eval_ne_zero {Δ : MvPolynomial (Fin 2) ℂ} {a t : ℂ} (h : MvPolynomial.eval ![a, t] Δ ≠ 0) :
    MvPolynomial.aeval ![MvPolynomial.C a, MvPolynomial.X (0 : Fin 1)] Δ ≠ 0 := fun h0 => h (by
  have := MvPolynomial.comp_aeval_apply ![MvPolynomial.C a, MvPolynomial.X (0 : Fin 1)]
    (MvPolynomial.aeval fun _ => t) Δ
  rw [h0, map_zero, MvPolynomial.aeval_eq_eval] at this
  refine Eq.trans (congrArg (MvPolynomial.eval · Δ) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))) this.symm <;> simp)

end ArithmeticCore.MilnorWood2.FiltrationDifferentials.PolynomialRootTower
