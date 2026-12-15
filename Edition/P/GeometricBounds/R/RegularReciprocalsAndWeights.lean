/- Reading edition
Proves that the reciprocal of a nowhere-vanishing regular function is regular using the
discriminant lower bound, and shows that regular weights contain zero and the base weight
and are closed under addition.
-/

import P.GeometricBounds.N.NormalizedPolynomialDistanceBounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace LogGrowth

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}

theorem regular_inv_of_ne_zero (fl : RegularFamilyLowerBound) (hU : U.IsFiniteCover) {f : X → ℂ} (hf : U.IsRegularFunction f) (h : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.IsRegularFunction f⁻¹ := by
  have hsq : ∀ x, exists_lattice_matrix_factorization (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := fun x => by simp [exists_lattice_matrix_factorization, normSq2]
  obtain ⟨a, C, hC, ha⟩ := distance_ratio_pow_le_section_norm fl hU (W := fun _ : Fin 1 => f) (fun _ => hf)
    fun x hx => by rw [hsq]; exact pow_pos (norm_pos_iff.2 (h x hx)) 2
  obtain ⟨b, C', -, hb⟩ := exists_uniform_regular_family_bound (F := fun _ : Fin 1 => f) fun _ => hf
  refine regular_of_distance_ratio_bound (holomorphic_inv hf.1 h) (a := a + b) (C := C * C') fun x hx => ?_
  have hpos : 0 < ‖f x‖ := norm_pos_iff.2 (h x hx)
  have h₁ := ha x hx
  rw [hsq] at h₁
  have hr := pow_nonneg (normalized_eval_norm_nonneg U.Δ (U.p x)) b
  rw [Pi.inv_apply, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hpos, pow_add]
  calc normalizedEvalNorm U.Δ (U.p x) ^ a * normalizedEvalNorm U.Δ (U.p x) ^ b ≤ C * ‖f x‖ ^ 2 * normalizedEvalNorm U.Δ (U.p x) ^ b := by gcongr
    _ = C * (normalizedEvalNorm U.Δ (U.p x) ^ b * ‖f x‖) * ‖f x‖ := by ring
    _ ≤ C * C' * ‖f x‖ := by gcongr; exact hb 0 x hx

theorem regular_weight_zero : U.IsLogSumOfSquares 0 :=
  ⟨1, fun _ _ => 1, fun _ => regular_const 1, fun x _ => by simp [exists_lattice_matrix_factorization, normSq2]⟩

theorem regular_weight_alpha : U.IsLogSumOfSquares U.α := by
  have hsq : ∀ x, exists_lattice_matrix_factorization (Fin.cons (fun _ => 1) fun i x => U.p x i : Fin (n + 1) → X → ℂ) x = 1 + normSq2 (U.p x) :=
    fun x => by simp [exists_lattice_matrix_factorization, normSq2, Fin.sum_univ_succ]
  refine ⟨n + 1, Fin.cons (fun _ => 1) fun i x => U.p x i, fun i => ?_, fun x _ => ?_⟩
  · refine Fin.cases (regular_const 1) (fun j => ?_) i
    simpa using regular_eval_proj (U := U) (MvPolynomial.X j)
  · rw [hsq]
    exact ⟨one_add_sum_norm_sq_pos _, rfl⟩

theorem regular_weight_add {B B' : X → ℝ} (hB : U.IsLogSumOfSquares B) (hB' : U.IsLogSumOfSquares B') : U.IsLogSumOfSquares (B + B') := by
  obtain ⟨r, W, hW, h⟩ := hB
  obtain ⟨r', W', hW', h'⟩ := hB'
  refine ⟨r * r', fun k x => W (finProdFinEquiv.symm k).1 x * W' (finProdFinEquiv.symm k).2 x,
    fun k => regular_mul2 (hW _) (hW' _), fun x hx => ?_⟩
  have hsq : exists_lattice_matrix_factorization (fun k x => W (finProdFinEquiv.symm k).1 x * W' (finProdFinEquiv.symm k).2 x) x =
      exists_lattice_matrix_factorization W x * exists_lattice_matrix_factorization W' x := by
    simp only [exists_lattice_matrix_factorization, normSq2, norm_mul, mul_pow]
    rw [finProdFinEquiv.symm.sum_comp fun p : Fin r × Fin r' => ‖W p.1 x‖ ^ 2 * ‖W' p.2 x‖ ^ 2,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [hsq, Real.log_mul (h x hx).1.ne' (h' x hx).1.ne', Pi.add_apply, (h x hx).2, (h' x hx).2]
  exact ⟨mul_pos (h x hx).1 (h' x hx).1, rfl⟩

end LogGrowth

end ArithmeticCore.MilnorWood2.ChartCover2
