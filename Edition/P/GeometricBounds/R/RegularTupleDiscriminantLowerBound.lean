/- Reading edition
Shows linear functionals preserve regularity and obey Euclidean bounds, builds polynomials
nonvanishing at each base point dominated by a nowhere-vanishing regular tuple, and
combines them with the ideal lemma to prove the uniform lower bound.
-/

import P.GeometricBounds.D.DominatedPolynomialIdealLowerBound
import P.GeometricBounds.P.PolynomialDominatedByRegularFunction

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace RegularLowerBound

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {U : BranchedDomain X n} {W : Fin r → X → ℂ}

private theorem regular_dual_comp (hW : ∀ i, U.IsRegularFunction (W i)) (l : Module.Dual ℂ (Fin r → ℂ)) :
    U.IsRegularFunction fun x => l fun i => W i x := by
  refine regular_congr (regular_finset_sum (s := Finset.univ) fun i _ =>
    regular_mul2 (hW i) (regular_const (l (Pi.single i 1)))) fun x _ => ?_
  rw [LinearMap.pi_apply_eq_sum_univ l]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  congr 2
  ext j
  simp [Pi.single_apply, eq_comm]

private theorem dual_norm_le_mul_sqrt_norm_sq (l : Module.Dual ℂ (Fin r → ℂ)) :
    ∃ K ≥ (0 : ℝ), ∀ v, ‖l v‖ ≤ K * √(normSq2 v) := by
  refine ⟨‖LinearMap.toContinuousLinearMap l‖, norm_nonneg _, fun v => ?_⟩
  refine ((LinearMap.toContinuousLinearMap l).le_opNorm v).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (norm_sq_le_sum_norm_sq2 v)) (norm_nonneg _)

private theorem exists_poly_dominated_by_sqrt_sum_sq (sh : BranchedDomainBasicProperties) (li : Liouville) (hU : U.IsFiniteCover)
    (hW : ∀ i, U.IsRegularFunction (W i)) (h : ∀ x ∈ U.Ω, 0 < exists_lattice_matrix_factorization W x) {ξ : ComplexVec n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ) (C : ℝ), MvPolynomial.eval ξ Q ≠ 0 ∧
      ∀ x ∈ U.Ω, normalizedEvalNorm U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * √(exists_lattice_matrix_factorization W x) := by
  have : Finite (U.stableLead ξ) := hU.2.2.2 ξ
  obtain ⟨l, hl⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun (x : U.stableLead ξ) (i : Fin r) => W i x) fun x hx =>
      (h x x.2.1).ne' ((sum_norm_sq_eq_zero_iff _).2 hx)
  obtain ⟨Q, a, C, hC, hQ, hle⟩ := exists_poly_dominated_by_regular sh li hU (regular_dual_comp hW l)
  obtain ⟨K, -, hK⟩ := dual_norm_le_mul_sqrt_norm_sq l
  refine ⟨Q, a, C * K, hQ ξ hξ fun x hx => hl ⟨x, hx⟩, fun x hx => (hle x hx).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK _) hC.le

end RegularLowerBound

open RegularLowerBound in
theorem regular_tuple_lower_bound : FamilyLowerBoundFromLiouville := by
  intro sh li _ n X _ U r W hU hW h
  obtain ⟨a, C, hC⟩ := exists_ratio_pow_le_of_nonvanishing U (g := fun x => √(exists_lattice_matrix_factorization W x))
    fun ξ hξ => exists_poly_dominated_by_sqrt_sum_sq sh li hU hW h hξ
  refine ⟨2 * a, C ^ 2, fun x hx => ?_⟩
  have h₁ : normalizedEvalNorm U.Δ (U.p x) ^ (2 * a) * 1 ≤ C ^ 2 * exists_lattice_matrix_factorization W x := by
    have := pow_le_pow_left₀ (pow_nonneg (normalized_eval_norm_nonneg _ _) a) (hC x hx) 2
    rwa [mul_pow, Real.sq_sqrt (h x hx).le, ← pow_mul, mul_comm a 2, ← mul_one (_ ^ (2 * a))] at this
  have h₂ := (distance_ratio_pow_mul_le_iff _ _ _ _ _).1 h₁
  rw [mul_one] at h₂
  exact h₂.trans_eq (by ring)

end ArithmeticCore.MilnorWood2.ChartCover2
