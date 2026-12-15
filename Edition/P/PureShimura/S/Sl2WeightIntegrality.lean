/- Reading edition
Proves that ad-eigenvalues add under brackets and that weights for nilpotent sl2-type
elements are bounded integers. Uses these facts to build an integral grading basis.
-/

import P.PureShimura.S.StructureConstantAdjointAlgebra
import P.PureShimura.P.PeriodDomainChartSpecifications

set_option autoImplicit false
noncomputable section
namespace PureShimura2.L
open Matrix Finset
variable {n : ℕ} {L : LieLattice2 n}

theorem ad_mulVec_eigen_add {R : Type} [CommRing R] {k u v : Fin n → R} {a b : R} (h : ad L R k *ᵥ u = a • u) (h' : ad L R k *ᵥ v = b • v) :
    ad L R k *ᵥ ad L R u *ᵥ v = (a + b) • ad L R u *ᵥ v := by
  rw [base_scale_input, h, h', ad_smul, smul_mulVec, mulVec_smul, add_smul]

section
variable {e f k : Fin n → ℝ} (h0 : ad L ℝ e *ᵥ f = k) (h2 : ad L ℝ k *ᵥ f = (2 : ℝ)⁻¹ • f) (c2 : ad L ℝ f ^ 3 = 0)
include h0 h2 c2
theorem exists_scalar_mul_integral_poly {v : Fin n → ℝ} {ν : ℝ} (v0 : v ≠ 0) (a : ad L ℝ e *ᵥ v = 0) (b : ad L ℝ k *ᵥ v = ν • v) :
    ∃ z : ℤ, (0 : ℝ) ≤ z ∧ (z : ℝ) ≤ 2 ∧ -4 * ν = z := by
  have t1 := ad_mulVec_eigen_add h2 b
  have t2 := ad_mulVec_eigen_add h2 t1
  have s1 : ad L ℝ e *ᵥ ad L ℝ f *ᵥ v = ν • v := by rw [base_scale_input, h0, a, b, mulVec_zero, add_zero]
  have s2 : ad L ℝ e *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ v = (2⁻¹ + ν + ν) • ad L ℝ f *ᵥ v := by
    rw [base_scale_input, h0, s1, t1, mulVec_smul, ← add_smul]
  have hAdEAdFCube : ad L ℝ e *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ v =
      (2⁻¹ + (2⁻¹ + ν) + (2⁻¹ + ν + ν)) • ad L ℝ f *ᵥ ad L ℝ f *ᵥ v := by
    rw [base_scale_input, h0, s2, t2, mulVec_smul, ← add_smul]
  have z : ad L ℝ f *ᵥ ad L ℝ f *ᵥ ad L ℝ f *ᵥ v = 0 := by
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', c2, zero_mulVec]
  have := congrArg (fun u => ad L ℝ e *ᵥ ad L ℝ e *ᵥ u) hAdEAdFCube
  simp only [z, mulVec_zero, mulVec_smul, s2, s1] at this
  rcases smul_eq_zero.1 this.symm with h | h
  · exact ⟨2, by norm_num, by norm_num, by push_cast; linarith⟩
  rcases smul_eq_zero.1 h with h | h
  · exact ⟨1, by norm_num, by norm_num, by push_cast; linarith⟩
  · exact ⟨0, by norm_num, by norm_num, by rw [(smul_eq_zero.1 h).resolve_right v0]; simp⟩
theorem weight_bound_of_nilpotent (h1 : ad L ℝ k *ᵥ e = -(2 : ℝ)⁻¹ • e) (c1 : ad L ℝ e ^ 3 = 0) {x : Fin n → ℝ} {m : ℝ} (x0 : x ≠ 0)
    (b : ad L ℝ k *ᵥ x = (-m / 4) • x) : m ≤ 2 ∧ (∃ z : ℤ, m = z) ∧ (m < 0 → ad L ℝ e *ᵥ x ≠ 0) := by
  by_cases a1 : ad L ℝ e *ᵥ x = 0
  · obtain ⟨z, z0, dvd_of_hat_eq_zero, h⟩ := exists_scalar_mul_integral_poly h0 h2 c2 x0 a1 b
    exact ⟨by linarith, ⟨z, by linarith⟩, fun _ _ => by linarith⟩
  refine And.imp_right (fun h => ⟨h, fun _ => a1⟩) ?_
  by_cases a2 : ad L ℝ e *ᵥ ad L ℝ e *ᵥ x = 0
  · obtain ⟨z, z0, dvd_of_hat_eq_zero, h⟩ := exists_scalar_mul_integral_poly h0 h2 c2 a1 a2 (ad_mulVec_eigen_add h1 b)
    exact ⟨by linarith, z - 2, by push_cast; linarith⟩
  · obtain ⟨z, z0, dvd_of_hat_eq_zero, h⟩ := exists_scalar_mul_integral_poly h0 h2 c2 a2 (by rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', c1, zero_mulVec])
      (ad_mulVec_eigen_add h1 (ad_mulVec_eigen_add h1 b))
    exact ⟨by linarith, z - 4, by push_cast; linarith⟩
end

theorem ad_sum_mulVec_sum_diag {ι : Type} [Fintype ι] {u w : ι → Fin n → ℝ} (h : ∀ i j, i ≠ j → ad L ℝ (u i) *ᵥ w j = 0) :
    ad L ℝ (∑ i, u i) *ᵥ ∑ j, w j = ∑ i, ad L ℝ (u i) *ᵥ w i := by
  rw [ad_sum, sum_mulVec]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_sum]
  exact sum_eq_single i (fun j _ m => h i j m.symm) fun m => (m (mem_univ i)).elim
theorem ad_bracket_mulVec_eq_zero {u w z : Fin n → ℝ} (h : ad L ℝ u *ᵥ z = 0) (h' : ad L ℝ w *ᵥ z = 0) : ad L ℝ (ad L ℝ u *ᵥ w) *ᵥ z = 0 := by
  have := base_scale_input (L := L) u w z
  rwa [h, h', mulVec_zero, mulVec_zero, add_zero, eq_comm] at this

theorem integral_grading_basis : N.CompatibleSlTwoTriples := by
  classical
  intro D ι _ e y hy o m x x0 hm
  have hAdYCube : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := (connectedComponentIn_subset _ _ hy).1
  have hθ : harm D.L (N.exceptionRateNNReal D y) := isAut_involution hAdYCube
  have sq : ∀ v, N.exceptionRateNNReal D y *ᵥ N.exceptionRateNNReal D y *ᵥ v = v := fun v => by
    rw [mulVec_mulVec, show N.exceptionRateNNReal D y * N.exceptionRateNNReal D y = 1 from involution_mul_self hAdYCube, one_mulVec]
  obtain ⟨hBracketRelations, -, hBasisCondition, hBasisBound⟩ := o
  simp only [N.monoElt] at hBracketRelations hBasisCondition hm
  generalize N.exceptionRateNNReal D y = θ at *
  have hThetaBracketZero : ∀ i j, ad D.L ℝ (θ *ᵥ e i) *ᵥ θ *ᵥ e j = 0 := fun i j => by rw [← hθ.monoElt, (hBracketRelations i j).1, mulVec_zero]
  have hThetaMixedBracketZero : ∀ i j, i ≠ j → ad D.L ℝ (θ *ᵥ e i) *ᵥ e j = 0 := fun i j h => by rw [ad_mul_vec_antisymm, (hBracketRelations j i).2 h.symm, neg_zero]
  have kf' : ∀ i, ad D.L ℝ (ad D.L ℝ (θ *ᵥ e i) *ᵥ e i) *ᵥ θ *ᵥ e i = -(2 : ℝ)⁻¹ • θ *ᵥ e i := fun i => by
    rw [← mulVec_smul, ← hBasisCondition, hθ.monoElt, hθ.monoElt, sq]
  have hAdBracketSwap : ∀ u w z : Fin D.n → ℝ, ad D.L ℝ (ad D.L ℝ u *ᵥ w) *ᵥ z = -(ad D.L ℝ (ad D.L ℝ w *ᵥ u) *ᵥ z) := fun u w z => by
    rw [ad_mul_vec_antisymm u w, ad_neg, neg_mulVec]
  have kf : ∀ i, ad D.L ℝ (ad D.L ℝ (e i) *ᵥ θ *ᵥ e i) *ᵥ θ *ᵥ e i = (2 : ℝ)⁻¹ • θ *ᵥ e i := fun i => by
    rw [hAdBracketSwap, kf', neg_smul, neg_neg]
  have hDoubleAd : ∀ i, ad D.L ℝ (ad D.L ℝ (θ *ᵥ e i) *ᵥ e i) *ᵥ e i = (2 : ℝ)⁻¹ • e i := fun i => by
    rw [hAdBracketSwap, hBasisCondition, neg_smul, neg_neg]
  have hAdBracketEigenvalue : ∀ i, ad D.L ℝ (ad D.L ℝ (e i) *ᵥ θ *ᵥ e i) *ᵥ x = (-m i / 4) • x := fun i => by
    have := hm i
    rw [ad_smul, smul_mulVec] at this
    linear_combination (norm := module) (-(4 : ℝ)⁻¹) • this
  refine ⟨?_, fun i => (weight_bound_of_nilpotent rfl (kf i) (by simpa only [sum_empty, sum_singleton, zero_add] using hBasisBound ∅ {i} (by simp))
    (hBasisCondition i) (by simpa only [sum_empty, sum_singleton, add_zero] using hBasisBound {i} ∅ (by simp)) x0 (hAdBracketEigenvalue i)).2⟩
  let u : ι → Fin D.n → ℝ := fun i => if 0 ≤ m i then e i else θ *ᵥ e i
  let w : ι → Fin D.n → ℝ := fun i => if 0 ≤ m i then θ *ᵥ e i else e i
  have z : ∀ i j, i ≠ j → (ad D.L ℝ (u i) *ᵥ u j = 0 ∧ ad D.L ℝ (w i) *ᵥ u j = 0) ∧
      ad D.L ℝ (u i) *ᵥ w j = 0 ∧ ad D.L ℝ (w i) *ᵥ w j = 0 := fun i j h => by
    simp only [u, w]
    split_ifs <;> simp only [(hBracketRelations i j).1, (hBracketRelations i j).2 h, hThetaBracketZero i j, hThetaMixedBracketZero i j h, and_self]
  have d := disjoint_filter_filter_not univ univ fun i => 0 ≤ m i
  refine (weight_bound_of_nilpotent (e := ∑ i, u i) (f := ∑ i, w i) (ad_sum_mulVec_sum_diag fun i j h => (z i j h).2.1) ?_ ?_ ?_ ?_ x0 ?_).1
  · rw [ad_sum_mulVec_sum_diag fun i j h => ad_bracket_mulVec_eq_zero (z i j h).2.1 (z i j h).2.2, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [u, w]
    split_ifs
    exacts [kf i, hDoubleAd i]
  · rw [sum_ite, add_comm]; exact hBasisBound _ _ d.symm
  · rw [ad_sum_mulVec_sum_diag fun i j h => ad_bracket_mulVec_eq_zero (z i j h).1.1 (z i j h).1.2, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [u, w]
    split_ifs
    exacts [hBasisCondition i, kf' i]
  · rw [sum_ite]; exact hBasisBound _ _ d
  · rw [ad_sum, sum_mulVec, ← sum_neg_distrib, sum_div, sum_smul]
    refine sum_congr rfl fun i _ => ?_
    simp only [u, w]
    split_ifs with h
    · rw [abs_of_nonneg h, hAdBracketEigenvalue]
    · rw [abs_of_neg (not_le.1 h), hAdBracketSwap, hAdBracketEigenvalue, ← neg_smul, neg_div 4 (-m i)]

end PureShimura2.L
