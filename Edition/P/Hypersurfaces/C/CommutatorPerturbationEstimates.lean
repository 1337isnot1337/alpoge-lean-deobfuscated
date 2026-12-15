/- Reading edition
Gives lower bounds for perturbed norms and Frobenius commutator estimates under scaled
perturbations, then combines size bounds and analyticity facts to prove the stated
perturbation result.
-/

import P.Hypersurfaces.H.HypersurfaceMetricProofFramework

open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

namespace SmoothHypersurfaces2.OperatorModel

theorem NormBounds5.low {E : Type} [NormedAddCommGroup E] (x y : E) {b : ℝ} (h : ‖y‖ ≤ b) : ‖x‖ ^ 2 - 2 * ‖x‖ * b ≤ ‖x + y‖ ^ 2 := by
  have a := abs_norm_sub_norm_le x (-y)
  rw [norm_neg, sub_neg_eq_add] at a
  have c := (sq_abs _).ge.trans (pow_le_pow_left₀ (abs_nonneg _) a 2)
  linarith [mul_le_mul_of_nonneg_left h (norm_nonneg x), sq_nonneg ‖y‖]

theorem NormBounds5.size_nonneg2 {n : ℕ} (F : ComplexPolynomial n) : 0 ≤ size F := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem NormBounds5.exists_norm_le_mul_size_of_homogeneous (sl : FoundationalBounds) {n : ℕ} (d : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ComplexPolynomial n →ₗ[ℂ] E) :
    ∃ c ≥ (0 : ℝ), ∀ ξ : ComplexPolynomial n, ξ.IsHomogeneous d → ‖f ξ‖ ≤ c * size ξ := by
  obtain ⟨s, -, h⟩ := (sl n d).2.1
  refine ⟨∑ α ∈ s, ‖f (monomial α 1)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ m => ?_⟩
  rw [congrArg f (h ξ m).1, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((sl n d).1 ξ ξ 1 α).1 (norm_nonneg _)

theorem NormBounds5.adjoint_commutator_sq_lower_bound (hStabilizer5 : FrobeniusMatrixProperties) {r : ℕ} (T R N : Matrix (Fin r) (Fin r) ℂ) (s : ℂ) {b : ℝ} (n : ‖exists_bounded_bezout_coefficients N‖ = 1) (h : ‖exists_bounded_bezout_coefficients R‖ ≤ b * ‖s‖ ^ 2) :
    ‖exists_bounded_bezout_coefficients (Tᴴ * N - N * Tᴴ)‖ ^ 2 * ‖s‖ ^ 2 - 4 * b * ‖exists_bounded_bezout_coefficients (Tᴴ * N - N * Tᴴ)‖ * ‖s‖ ^ 3 ≤ ‖exists_bounded_bezout_coefficients ((s • T + R)ᴴ * N - N * (s • T + R)ᴴ)‖ ^ 2 := by
  have e : (s • T + R)ᴴ * N - N * (s • T + R)ᴴ = star s • (Tᴴ * N - N * Tᴴ) + (Rᴴ * N - N * Rᴴ) := by
    rw [conjTranspose_add, conjTranspose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have a := ((hStabilizer5 r).2 Rᴴ N).2.1
  have c := ((hStabilizer5 r).2 N Rᴴ).2.1
  rw [((hStabilizer5 r).2 R R).2.2.1, n] at a c
  have l : ‖exists_bounded_bezout_coefficients (Rᴴ * N - N * Rᴴ)‖ ≤ 2 * (b * ‖s‖ ^ 2) := by
    rw [map_sub]
    linarith [norm_sub_le (exists_bounded_bezout_coefficients (Rᴴ * N)) (exists_bounded_bezout_coefficients (N * Rᴴ))]
  rw [e, map_add, map_smul]
  refine le_trans (le_of_eq ?_) (NormBounds5.low _ _ l)
  rw [norm_smul, norm_star]
  ring

theorem perturbation_commutator_estimate : FrobeniusMatrixProperties → FoundationalBounds → MultilinearFormRegularity → WeightedPairingDeterminantBound → AnalyticDeterminantSupport → GramSupportFromCommutators := by
  intro hStabilizer5 sl zeroAddShift dim coordDependence n d r θ hg p Φ ξ η t₀ N κ flatElem scaleChain hXiMem isFormulaVecEq regularOfDiffZero hN e0 hκ
  obtain ⟨F, hF⟩ : ∃ F, Φ t₀ = F := ⟨_, rfl⟩
  obtain ⟨s1, -, sizeBound, slEtaSpec⟩ := sl n d
  obtain ⟨hη, C₀, h₀⟩ := (slEtaSpec Φ t₀ flatElem).2.2 η isFormulaVecEq
  have hBaseProp : IsForm2 d (Φ t₀) := ⟨flatElem.2.self_of_nhds, scaleChain⟩
  rw [hF] at regularOfDiffZero hN e0 hκ h₀ hBaseProp
  obtain ⟨B₁, B₂, C, δ, C0, δ0, fr⟩ := hg.frame F hBaseProp
  obtain ⟨c, c0, hc⟩ := NormBounds5.exists_norm_le_mul_size_of_homogeneous sl d (exists_bounded_bezout_coefficients ∘ₗ θ F)
  have hShiftAnalytic : IsAnalyticGerm d (fun t => Φ t - F) t₀ := ⟨fun α => by simpa only [coeff_sub] using (flatElem.1 α).fun_sub analyticAt_const, flatElem.2.mono fun t h => h.sub hBaseProp.1⟩
  let w : Fin p → Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] ℂ := fun a => innerₛₗ ℂ (exists_bounded_bezout_coefficients (N a)) ∘ₗ exists_bounded_bezout_coefficients
  obtain ⟨K, hK⟩ : ∃ K, K = |C₀| + size η := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ b, size (ξ b t₀) + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ a, 4 * (c * |C₀|) * ‖exists_bounded_bezout_coefficients ((θ F η)ᴴ * N a - N a * (θ F η)ᴴ)‖ := ⟨_, rfl⟩
  have K0 : 0 ≤ K := hK ▸ add_nonneg (abs_nonneg _) (NormBounds5.size_nonneg2 η)
  have hLNonneg : 0 ≤ L := hL ▸ add_nonneg (Finset.sum_nonneg fun _ _ => NormBounds5.size_nonneg2 _) zero_le_one
  have hQNonneg : 0 ≤ Q := hQ ▸ Finset.sum_nonneg fun _ _ => by positivity
  have ev : ∀ M e : ℝ, 0 < e → ∀ᶠ t in 𝓝 t₀, M * ‖t - t₀‖ < e := fun M e h =>
    (Continuous.tendsto' (f := fun t => M * ‖t - t₀‖) (by fun_prop) t₀ 0 (by simp)).eventually_lt_const h
  have hEventually : ∀ᶠ t in 𝓝 t₀, ∀ b, (ξ b t).IsHomogeneous d ∧ size (ξ b t - ξ b t₀) < 1 := eventually_all.2 fun b => (hXiMem b).2.and
    (((sizeBound ℂ _ (ξ b) _ (hXiMem b).2.self_of_nhds (hXiMem b).2).1 (slEtaSpec _ t₀ (hXiMem b)).1).eventually_lt_const one_pos)
  refine coordDependence p (fun t a b => w a (θ F (ξ b t)) + w a (B₁ (Φ t - F) (ξ b t)) + w a (B₂ (Φ t - F) (Φ t - F) (ξ b t))) _ t₀ κ
    (r * (C * K ^ 3 * L) + (Q + p * (6 * (C * K ^ 3) + 2 * (c * K) ^ 4)))
    (fun a b => (zeroAddShift n d (w a ∘ₗ θ F) (B₁.compr₂ (w a)) (B₂.compr₂ (LinearMap.llcomp ℂ _ _ _ (w a)))).2 _ _ t₀ hShiftAnalytic (hXiMem b)) (by simpa only [hF] using regularOfDiffZero) ?_ ?_
  · simp only [hF, sub_self, map_zero, LinearMap.zero_apply, add_zero]
    exact e0
  filter_upwards [h₀, hShiftAnalytic.2, hEventually, ev 1 1 one_pos, ev K δ δ0, ev (C * K ^ 3) 1 one_pos, ev (c * K) 1 one_pos] with t a1 a2 a3 hOneSmall hKDelta2 hCKCubeSmall a7
  obtain ⟨ζ, hζ⟩ : ∃ ζ, Φ t = F + ζ := ⟨_, (add_sub_cancel _ _).symm⟩
  simp only [hζ, add_sub_cancel_left] at a1 a2 ⊢
  generalize t - t₀ = s at *
  have u0 := norm_nonneg s
  rw [one_mul] at hOneSmall
  have hBoundAbs := a1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (sq_nonneg _))
  have hSizeLe : size ζ ≤ K * ‖s‖ := by
    have := (s1 (ζ - s • η) (s • η) 1 0).2.1
    rw [sub_add_cancel, (s1 η η s 0).2.2] at this
    rw [hK]
    linarith [mul_le_mul_of_nonneg_left (pow_le_of_le_one u0 hOneSmall.le two_ne_zero) (abs_nonneg C₀)]
  have hCubeLe : C * size ζ ^ 3 ≤ C * K ^ 3 * ‖s‖ ^ 3 := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (NormBounds5.size_nonneg2 ζ) hSizeLe 3) C0
  have hNormLe : ‖exists_bounded_bezout_coefficients (θ F ζ)‖ ≤ c * K * ‖s‖ := (hc ζ a2).trans ((mul_le_mul_of_nonneg_left hSizeLe c0).trans_eq (mul_assoc _ _ _).symm)
  have hNormPowLe : ‖exists_bounded_bezout_coefficients (θ F ζ)‖ ^ 4 ≤ (c * K) ^ 4 * ‖s‖ ^ 3 := (pow_le_pow_left₀ (norm_nonneg _) hNormLe 4).trans ((mul_pow _ _ _).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one u0 hOneSmall.le (by norm_num)) (by positivity)))
  obtain ⟨U, V, du, cl⟩ := fr ζ a2 (hSizeLe.trans_lt hKDelta2)
  have lo := dim r p _ U V N (fun b => θ (F + ζ) (ξ b t)) _ du (fun a => ⟨by obtain ⟨x, e⟩ := (hN a).2; exact e ▸ hg.comm F ζ x hBaseProp, (hN a).1⟩)
    (mul_nonneg C0 (pow_nonneg (NormBounds5.size_nonneg2 ζ) 3)) (hCubeLe.trans ((mul_le_mul_of_nonneg_left (pow_le_of_le_one u0 hOneSmall.le three_ne_zero) (by positivity)).trans hCKCubeSmall.le)) (hNormLe.trans a7.le)
  have p1 : 0 ≤ r * (C * K ^ 3 * L) * ‖s‖ ^ 3 := by positivity
  have p2 : 0 ≤ (Q + p * (6 * (C * K ^ 3) + 2 * (c * K) ^ 4)) * ‖s‖ ^ 3 := by positivity
  refine ⟨_, fun a b => ?_, le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)) lo⟩
  · have x : size (ξ b t) ≤ L := by
      have := (s1 (ξ b t₀) (ξ b t - ξ b t₀) 1 0).2.1
      rw [add_sub_cancel] at this
      linarith [(a3 b).2, Finset.single_le_sum (fun b _ => NormBounds5.size_nonneg2 (ξ b t₀)) (Finset.mem_univ b)]
    have y := ((hStabilizer5 r).2 _ 0).2.2.2.2.2 _ fun i j => (cl _ (a3 b).1 i j).trans (mul_le_mul hCubeLe x (NormBounds5.size_nonneg2 _) (by positivity))
    have v := norm_inner_le_norm (𝕜 := ℂ) (exists_bounded_bezout_coefficients (N a)) (exists_bounded_bezout_coefficients (Vᴴ * θ (F + ζ) (ξ b t) * U - (θ F (ξ b t) + B₁ ζ (ξ b t) + B₂ ζ ζ (ξ b t))))
    rw [(hN a).1, one_mul] at v
    rw [← map_add, ← map_add]
    refine ((congrArg norm (map_sub (w a) _ _).symm).trans_le (v.trans y)).trans ?_
    linarith
  · have e : θ F ζ = s • θ F η + θ F (ζ - s • η) := by rw [map_sub, map_smul, add_sub_cancel]
    have x := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => NormBounds5.adjoint_commutator_sq_lower_bound hStabilizer5 (θ F η) (θ F (ζ - s • η)) (N a) s (hN a).1
      ((hc _ (a2.sub ((homogeneousSubmodule (Fin n) ℂ d).smul_mem s hη))).trans ((mul_le_mul_of_nonneg_left hBoundAbs c0).trans_eq (mul_assoc _ _ _).symm))
    rw [← e, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hQ] at x
    linarith [mul_le_mul_of_nonneg_right hκ (sq_nonneg ‖s‖), mul_le_mul_of_nonneg_left hCubeLe (p.cast_nonneg (α := ℝ)), mul_le_mul_of_nonneg_left hNormPowLe (p.cast_nonneg (α := ℝ))]

end SmoothHypersurfaces2.OperatorModel
