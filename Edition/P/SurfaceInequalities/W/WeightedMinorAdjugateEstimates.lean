/- Reading edition
Develops adjugate coordinates for matrices with weighted columns, shows that rescaled
vectors meet unit bounds, and bounds weighted maximal minors of a product through the
Cauchy–Binet determinant expansion.
-/

import P.SurfaceInequalities.M.MinorDataForWronskianHeights
import P.SurfaceInequalities.W.WeightedDeterminantProductBound

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.FrameGramIdentities

open Module ValuedFunctionFields HasDefinableGraph HasBoundedFibers CyclicGraphData Matrix

variable {k : Type} [Field k] {M r : ℕ} (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) (Fin M) k) {ω : Fin M → ℝ}

theorem coords_apply_eq_sum (A' : Matrix (Fin r) (Fin M) k) (x : MinorRowIndex r M) (j : Fin M) : columnReplacementDet A A' x j = ∑ l, adjugateRow A x l * A' l j := by
  rw [columnReplacementDet, ← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

theorem weight_eq_inv_norm_from_zero (x : MinorRowIndex r M) : inverseWeightedMinorNorm v A ω x = (norm2 v A ω (adjugateRow A x))⁻¹ := by simp only [inverseWeightedMinorNorm, norm2, coords_apply_eq_sum]

theorem weighted_eval_le_norm_from_zero (a : Fin r → k) (j : Fin M) : v (∑ i, a i * A i j) * ω j ≤ norm2 v A ω a :=
  le_ciSup (f := fun j => v (∑ i, a i * A i j) * ω j) (Set.finite_range _).bddAbove j

theorem exists_scaled_adjugate_bound (hω : ∀ j, ∃ c, c ≠ 0 ∧ ω j = v c) (x : MinorRowIndex r M) :
    ∃ c, inverseWeightedMinorNorm v A ω x = v c ∧ ∀ j, v (∑ i, (c • adjugateRow A x) i * A i j) * ω j ≤ 1 := by
  have : Nonempty (Fin M) := ⟨x.1 x.2⟩
  obtain ⟨j₀, h⟩ := exists_eq_ciSup_of_finite (f := fun j => v (∑ i, adjugateRow A x i * A i j) * ω j)
  obtain ⟨c, -, hc⟩ := hω j₀
  have e : inverseWeightedMinorNorm v A ω x = v ((∑ i, adjugateRow A x i * A i j₀) * c)⁻¹ := by
    rw [weight_eq_inv_norm_from_zero, norm2, ← h, hc, map_inv₀, map_mul]
  refine ⟨_, e, fun j => ?_⟩
  have h0 : 0 ≤ (norm2 v A ω (adjugateRow A x))⁻¹ := by rw [← weight_eq_inv_norm_from_zero, e]; exact v.nonneg _
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, map_mul, ← e, weight_eq_inv_norm_from_zero, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (weighted_eval_le_norm_from_zero v A _ j) h0).trans inv_mul_le_one

theorem exists_adjugate_basis_with_coeff_bounds (jetIndex : WeightedMinorProperties) (hω : ∀ j, 0 < ω j) (hA : LinearIndependent k A) : ∃ σ : Fin r → Fin M,
    (∀ i, 0 < inverseWeightedMinorNorm v A ω (σ, i)) ∧ ∀ a : Fin r → k, ∃ c : Fin r → k, a = ∑ i, c i • adjugateRow A (σ, i) ∧
      (norm2 v A ω a ≤ 1 → ∀ i, v (c i) ≤ inverseWeightedMinorNorm v A ω (σ, i)) := by
  obtain ⟨-, hle, -, hmax, hpos⟩ := (jetIndex k _ r A).2 v ω fun j => (hω j).le
  have hpos := hpos hA hω
  obtain ⟨σ, hσ⟩ := hmax.resolve_right hpos.ne'
  have hD : 0 < v (A.submatrix id σ).det := pos_of_mul_pos_left (hσ ▸ hpos) (Finset.prod_pos fun j _ => hω _).le
  have hd : (A.submatrix id σ).det ≠ 0 := v.pos_iff.mp hD
  have hn (i : Fin r) : norm2 v A ω (adjugateRow A (σ, i)) = v (A.submatrix id σ).det * ω (σ i) := by
    refine le_antisymm (Real.iSup_le (fun j => ?_) (mul_pos hD (hω _)).le) ?_
    · have h1 := hle (Function.update σ i j)
      have h2 : ∏ p, ω (Function.update σ i j p) = ω j * ∏ p ∈ Finset.univ.erase i, ω (σ p) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun p hp => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)])
      rw [h2, hσ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, ← mul_assoc] at h1
      rw [← coords_apply_eq_sum, columnReplacementDet, WeightedDetBound.update_col_submatrix_eq_submatrix_update2]
      exact le_of_mul_le_mul_right h1 (Finset.prod_pos fun j _ => hω _)
    · have := weighted_eval_le_norm_from_zero v A (ω := ω) (adjugateRow A (σ, i)) (σ i)
      rwa [← coords_apply_eq_sum, columnReplacementDet, WeightedDetBound.update_col_submatrix_eq_submatrix_update2, Function.update_eq_self] at this
  refine ⟨σ, fun i => ?_, fun a => ⟨fun i => (∑ l, a l * A l (σ i)) / (A.submatrix id σ).det, ?_, fun ha i => ?_⟩⟩
  · rw [weight_eq_inv_norm_from_zero, hn]
    exact inv_pos.mpr (mul_pos hD (hω _))
  · have : (a ᵥ* A.submatrix id σ) ᵥ* (A.submatrix id σ).adjugate = (A.submatrix id σ).det • a := by
      rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one]
    funext l
    have := congrFun this l
    simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, submatrix_apply, id] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, adjugateRow, div_mul_eq_mul_div, ← Finset.sum_div, this]
    field_simp
  · rw [weight_eq_inv_norm_from_zero, hn, map_div₀, div_le_iff₀ hD, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hD.ne', ← div_eq_mul_inv,
      le_div_iff₀ (hω _)]
    exact (weighted_eval_le_norm_from_zero v A a (σ i)).trans ha

theorem det_mul_eq_sum_prod_det_submatrix3 {T : Type} [Fintype T] (c : Matrix (Fin r) T k) (x : Matrix T (Fin r) k) :
    (c * x).det = ∑ a : Fin r → T, (∏ i, c i (a i)) * (x.submatrix a id).det := by
  have h : c * x = fun i => ∑ t, c i t • x t := by
    ext i j
    simp [mul_apply]
  rw [h]
  refine (detRowAlternating.toMultilinearMap.map_sum (fun i t => c i t • x t)).trans
    (Finset.sum_congr rfl fun a _ => ?_)
  exact detRowAlternating.toMultilinearMap.map_smul_univ (fun i => c i (a i)) fun i => x (a i)

theorem weightedMaxMinor_mul_le (hWitness : IsNonarchimedean v) (hω : ∀ j, 0 < ω j) {T : Type} [Fintype T] (c : Matrix (Fin r) T k)
    (x : Matrix T (Fin M) k) (u : T → ℝ) {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) (hc : ∀ i a, v (c i a) ≤ t * u a)
    (h : ∀ a : Fin r → T, weightedMaxMinor v (x.submatrix a id) ω * ∏ i, u (a i) ≤ B) : weightedMaxMinor v (c * x) ω ≤ t ^ r * B := by
  refine Real.iSup_le (fun σ => ?_) (by positivity)
  have hW : 0 < ∏ j, ω (σ j) := Finset.prod_pos fun j _ => hω _
  rw [← le_div_iff₀ hW, show (c * x).submatrix id σ = c * x.submatrix id σ from rfl, det_mul_eq_sum_prod_det_submatrix3]
  refine WeightedDetBound.abs_value_sum_le_of_nonarchimedean3 hWitness _ _ (by positivity) fun a _ => ?_
  have h1 : v (∏ i, c i (a i)) ≤ t ^ r * ∏ i, u (a i) := by
    rw [map_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => hc i _
  have h2 : v ((x.submatrix a id).submatrix id σ).det * ∏ j, ω (σ j) ≤ weightedMaxMinor v (x.submatrix a id) ω :=
    le_ciSup (f := fun σ : Fin r → Fin M => v ((x.submatrix a id).submatrix id σ).det * ∏ j, ω (σ j))
      (Set.finite_range _).bddAbove σ
  rw [le_div_iff₀ hW, map_mul, mul_assoc]
  refine (mul_le_mul h1 h2 (mul_nonneg (v.nonneg _) hW.le) ((v.nonneg _).trans h1)).trans ?_
  rw [mul_assoc, mul_comm (∏ i, u (a i))]
  exact mul_le_mul_of_nonneg_left (h a) (by positivity)

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded.FrameGramIdentities
