/- Reading edition
Uses monomials in the cover coordinates, whose squared norms sum to (1 + |p|²)ⁿ, to
dominate root sections pointwise by a twisted Bergman-type family, assembling the uniform
section domination step.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def homogeneousCoordinateProduct (t : Fin n → Fin (n + 1)) (p : ComplexVec n) : ℂ := ∏ l, (Fin.cons 1 p : Fin (n + 1) → ℂ) (t l)

private lemma sum_norm_sq_nonneg11 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma sum_monomial_normSq (p : ComplexVec n) :
    ∑ t : Fin n → Fin (n + 1), ‖homogeneousCoordinateProduct t p‖ ^ 2 = (1 + normSq2 p) ^ n := by
  have h1 : 1 + normSq2 p = ∑ i : Fin (n + 1), ‖(Fin.cons 1 p : Fin (n + 1) → ℂ) i‖ ^ 2 := by
    simp [Fin.sum_univ_succ, normSq2]
  rw [h1, ← Fin.prod_const n, Fintype.prod_sum]
  simp [homogeneousCoordinateProduct, norm_prod, Finset.prod_pow]

private lemma monomial_normSq_le (t : Fin n → Fin (n + 1)) (p : ComplexVec n) :
    ‖homogeneousCoordinateProduct t p‖ ^ 2 ≤ (1 + normSq2 p) ^ n := by
  rw [← sum_monomial_normSq p]
  exact Finset.single_le_sum (f := fun t => ‖homogeneousCoordinateProduct t p‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ t)

private lemma holomorphic_mul {U : BranchedDomain X n} {f g : X → ℂ} (hf : U.IsRegularAlong f) (hg : U.IsRegularAlong g) :
    U.IsRegularAlong fun x => f x * g x :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma differentiable_monomial (t : Fin n → Fin (n + 1)) : Differentiable ℂ (homogeneousCoordinateProduct t) := by
  have h : homogeneousCoordinateProduct t = ∏ l, fun p : ComplexVec n => (Fin.cons 1 p : Fin (n + 1) → ℂ) (t l) := by
    funext p; simp [homogeneousCoordinateProduct, Finset.prod_apply]
  rw [h]
  refine Finset.prod_induction _ (fun f => Differentiable ℂ f) (fun f g hf hg => hf.mul hg)
    (differentiable_const 1) fun l _ => ?_
  generalize t l = i
  induction i using Fin.cases with
  | zero => simp
  | succ j => simpa using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin n => ℂ) j

private lemma holomorphic_monomial (U : BranchedDomain X n) (t : Fin n → Fin (n + 1)) : U.IsRegularAlong fun x => homogeneousCoordinateProduct t (U.p x) :=
  fun _ _ hσ => (differentiable_monomial t).differentiableOn.congr fun ξ hξ => by
    simp only [Function.comp_apply, (hσ.2.2 ξ hξ).2]

omit [TopologicalSpace X] in
private lemma exp_mul_alpha (U : BranchedDomain X n) (x : X) (m : ℕ) :
    Real.exp (m * U.α x) = (1 + normSq2 (U.p x)) ^ m := by
  unfold BranchedDomain.α
  rw [Real.exp_nat_mul, Real.exp_log (by linarith [sum_norm_sq_nonneg11 (U.p x)])]

omit [TopologicalSpace X] in
private lemma exists_monomial_twisted_family (U : BranchedDomain X n) {r : ℕ} (V : Fin r → X → ℂ) :
    ∃ (r' : ℕ) (W : Fin r' → X → ℂ), (∀ j, ∃ (t : Fin n → Fin (n + 1)) (i : Fin r),
      W j = fun x => homogeneousCoordinateProduct t (U.p x) * V i x) ∧ ∀ x, exists_lattice_matrix_factorization W x = (1 + normSq2 (U.p x)) ^ n * exists_lattice_matrix_factorization V x := by
  let e := Fintype.equivFin ((Fin n → Fin (n + 1)) × Fin r)
  refine ⟨_, fun j x => homogeneousCoordinateProduct (e.symm j).1 (U.p x) * V (e.symm j).2 x, fun j => ⟨_, _, rfl⟩, fun x => ?_⟩
  simp only [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2]
  calc ∑ j, ‖homogeneousCoordinateProduct (e.symm j).1 (U.p x) * V (e.symm j).2 x‖ ^ 2
      = ∑ q : (Fin n → Fin (n + 1)) × Fin r, ‖homogeneousCoordinateProduct q.1 (U.p x) * V q.2 x‖ ^ 2 :=
        e.symm.sum_comp fun q => ‖homogeneousCoordinateProduct q.1 (U.p x) * V q.2 x‖ ^ 2
    _ = ∑ t : Fin n → Fin (n + 1), ∑ i, ‖homogeneousCoordinateProduct t (U.p x)‖ ^ 2 * ‖V i x‖ ^ 2 := by
        rw [Fintype.sum_prod_type]; simp only [norm_mul, mul_pow]
    _ = (1 + normSq2 (U.p x)) ^ n * ∑ i, ‖V i x‖ ^ 2 := by
        rw [← Finset.sum_mul_sum, sum_monomial_normSq]

private lemma root_section_pointwise_bound (hP : PointwiseL2Interpolation) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {φ : X → ℝ} {s k : ℝ}
    (hk : 0 < k) {σ : X → ℂ} (hσ : σ ∈ U.boundedStepPoints (k • s • φ)) {r : ℕ} {W : Fin r → X → ℂ}
    (hW : ∀ f ∈ U.bergmanSpaceWithPotential (s • φ + ((n : ℝ) + 1) • U.α), ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤
      (U.mass2 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))).toReal *
        exists_lattice_matrix_factorization W x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω, ‖σ x‖ ^ (2 / k) ≤ C * ((1 + normSq2 (U.p x)) ^ n * exists_lattice_matrix_factorization W x) := by
  obtain ⟨hSigma15, -, frame_map_frobenius, hSigmaBound⟩ := hσ
  obtain ⟨C₀, hC₀⟩ := hP n
  have hk' : 0 < 1 / k := by positivity
  have hC' : 0 < max frame_map_frobenius 1 := lt_max_of_lt_right one_pos
  have hK : 0 < max frame_map_frobenius 1 ^ (1 / k) := Real.rpow_pos_of_pos hC' _
  have hNonneg : ∀ x, 0 ≤ exists_lattice_matrix_factorization W x := fun x => sum_norm_sq_nonneg11 _
  have hsq : ∀ x, exists_lattice_matrix_factorization (fun _ : Unit => σ) x = ‖σ x‖ ^ 2 := by
    intro x; simp [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2]
  have hExpBound : ∀ x ∈ U.Ω, ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) x)) ≤
      ENNReal.ofReal (max frame_map_frobenius 1 ^ (1 / k)) * U.singularPolynomialWeight (fun _ : Unit => σ) (1 / k) (n + 1) x := by
    intro x hx
    have hq : 0 < 1 + normSq2 (U.p x) := by linarith [sum_norm_sq_nonneg11 (U.p x)]
    unfold BranchedDomain.singularPolynomialWeight
    rw [hsq]
    by_cases h0 : σ x = 0
    · rw [h0, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
        ENNReal.top_mul (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hq _))).ne',
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK).ne']
      exact le_top
    have hb : 0 < ‖σ x‖ ^ 2 := by positivity
    rw [ENNReal.ofReal_rpow_of_pos hb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have hα : Real.exp (((n : ℝ) + 1) * U.α x) = (1 + normSq2 (U.p x)) ^ (n + 1) := by
      unfold BranchedDomain.α
      rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, Real.exp_log hq]
    have hPowBound : (‖σ x‖ ^ 2) ^ (1 / k) ≤ max frame_map_frobenius 1 ^ (1 / k) * Real.exp (s * φ x) := by
      have h1 : ‖σ x‖ ^ 2 ≤ max frame_map_frobenius 1 * Real.exp (k * (s * φ x)) := by
        have := hSigmaBound x hx
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      calc (‖σ x‖ ^ 2) ^ (1 / k) ≤ (max frame_map_frobenius 1 * Real.exp (k * (s * φ x))) ^ (1 / k) :=
            Real.rpow_le_rpow hb.le h1 hk'.le
        _ = max frame_map_frobenius 1 ^ (1 / k) * Real.exp (s * φ x) := by
            rw [Real.mul_rpow hC'.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2
            field_simp
    have hsplit : Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) x) =
        (Real.exp (s * φ x))⁻¹ * ((1 + normSq2 (U.p x)) ^ (n + 1))⁻¹ := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hα, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
    rw [hsplit, Real.rpow_neg hb.le, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hr : 0 < (‖σ x‖ ^ 2) ^ (1 / k) := Real.rpow_pos_of_pos hb _
    rw [← div_eq_mul_inv, le_div_iff₀ hr]
    calc (Real.exp (s * φ x))⁻¹ * (‖σ x‖ ^ 2) ^ (1 / k) ≤
        (Real.exp (s * φ x))⁻¹ * (max frame_map_frobenius 1 ^ (1 / k) * Real.exp (s * φ x)) :=
          mul_le_mul_of_nonneg_left hPowBound (by positivity)
      _ = max frame_map_frobenius 1 ^ (1 / k) := by field_simp
  refine ⟨max frame_map_frobenius 1 ^ (1 / k) * max C₀ 0, by positivity, fun x₀ hx₀ => ?_⟩
  by_cases h0 : σ x₀ = 0
  · rw [h0, norm_zero, Real.zero_rpow (by positivity)]
    exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (by linarith [sum_norm_sq_nonneg11 (U.p x₀)]) _) (hNonneg x₀))
  obtain ⟨F, ⟨hFMeas, hF0, -⟩, hFBound, -, hFIntegral⟩ := hC₀ X U Unit (fun _ => σ) (1 / k) hU (fun _ => hSigma15) hk'.le
    x₀ hx₀ (by rw [hsq]; positivity)
  have hcmp : U.mass2 (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))) ≤
      ENNReal.ofReal (max frame_map_frobenius 1 ^ (1 / k)) *
        U.mass2 (fun z => ‖F z‖ₑ ^ 2 * U.singularPolynomialWeight (fun _ : Unit => σ) (1 / k) (n + 1) z) := by
    unfold BranchedDomain.mass2
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hExpBound x x.2.1) bot_le
  rw [hsq] at hFIntegral
  have hb : 0 < ‖σ x₀‖ ^ 2 := by positivity
  have hOnePlusNonneg : 0 ≤ 1 + normSq2 (U.p x₀) := by linarith [sum_norm_sq_nonneg11 (U.p x₀)]
  have hbound : U.mass2 (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))) ≤
      ENNReal.ofReal (max frame_map_frobenius 1 ^ (1 / k) *
        (max C₀ 0 * (1 + normSq2 (U.p x₀)) ^ n * (‖σ x₀‖ ^ 2) ^ (-(1 / k)))) := by
    rw [ENNReal.ofReal_mul hK.le]
    refine hcmp.trans (mul_le_mul_of_nonneg_left (hFIntegral.trans (ENNReal.ofReal_le_ofReal ?_)) bot_le)
    gcongr
    exact le_max_left _ _
  have hFMem : F ∈ U.bergmanSpaceWithPotential (s • φ + ((n : ℝ) + 1) • U.α) :=
    ⟨hFMeas, hF0, lt_of_le_of_lt hbound ENNReal.ofReal_lt_top⟩
  have h1 := hW F hFMem x₀ hx₀
  rw [hFBound, norm_one, one_pow] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right
    (ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hK.le (mul_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hOnePlusNonneg _)) (Real.rpow_nonneg hb.le _)))
      hbound) (hNonneg x₀))
  have hr : 0 < (‖σ x₀‖ ^ 2) ^ (1 / k) := Real.rpow_pos_of_pos hb _
  have hPowEq : ‖σ x₀‖ ^ (2 / k) = (‖σ x₀‖ ^ 2) ^ (1 / k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  rw [hPowEq, Real.rpow_neg hb.le] at *
  rw [hPowEq]
  have h3 : 1 ≤ max frame_map_frobenius 1 ^ (1 / k) * max C₀ 0 * ((1 + normSq2 (U.p x₀)) ^ n * exists_lattice_matrix_factorization W x₀) / (‖σ x₀‖ ^ 2) ^ (1 / k) := by
    rw [div_eq_mul_inv]
    calc (1 : ℝ) ≤ _ := h2
      _ = _ := by ring
  exact (one_le_div hr).mp h3

theorem weighted_section_growth_step : UniformSectionDominationStep := by
  intro hL hP hE n X _ U φ hU hφ
  have hAlpha : U.IsLogSumOfSquares U.α := (hL.hData27 n X U hU).2.2.2.2.2.2.1
  have hAlphaNonvanishing : U.IsAdmissibleFunction U.α := Submodule.subset_span hAlpha
  obtain ⟨E, c, hPointwise⟩ := hL.pointwise n X U (Fin 2) ![φ, U.α] hU (by
    intro i; fin_cases i
    · exact hφ
    · exact hAlphaNonvanishing)
  refine ⟨E, c + 2 * n + 1, fun s => ?_⟩
  have hSpanMem : s • φ + ((n : ℝ) + 1) • U.α ∈ Submodule.span ℝ (range ![φ, U.α]) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hWeight : U.IsAdmissibleFunction (s • φ + ((n : ℝ) + 1) • U.α) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hAlphaNonvanishing)
  obtain ⟨⟨r, W', hWPrimeSpec, hW'⟩, -⟩ := hE n X U _ hU hWeight
  set V : Fin r → X → ℂ := fun i x => MvPolynomial.eval (U.p x) U.Δ ^ E * W' i x with hVDef
  have hV : ∀ i, V i ∈ U.boundedStepPoints (s • φ + ((n : ℝ) + 1) • U.α + (c : ℝ) • U.α) :=
    fun i => hPointwise _ hSpanMem (W' i) (hWPrimeSpec i)
  obtain ⟨r', W, hWSpec11, hWProp⟩ := exists_monomial_twisted_family U V
  refine ⟨r', W, fun j => ?_, fun k hk σ hσ => ?_⟩
  · obtain ⟨t, i, hTI⟩ := hWSpec11 j
    obtain ⟨hVi, hV0, C, hC⟩ := hV i
    rw [hTI]
    refine ⟨holomorphic_mul (holomorphic_monomial U t) hVi, fun x hx => by simp [hV0 x hx], max C 0, fun x hx => ?_⟩
    have h1 := monomial_normSq_le t (U.p x)
    have h2 := hC x hx
    rw [← exp_mul_alpha U x n] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    rw [norm_mul, mul_pow]
    calc ‖homogeneousCoordinateProduct t (U.p x)‖ ^ 2 * ‖V i x‖ ^ 2
        ≤ Real.exp (n * U.α x) * (max C 0 * Real.exp (s * φ x + ((n : ℝ) + 1) * U.α x + c * U.α x)) :=
          mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
            (sq_nonneg _) (Real.exp_pos _).le
      _ = max C 0 * Real.exp (s * φ x + ((c + 2 * n + 1 : ℕ) : ℝ) * U.α x) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          push_cast
          ring
  · obtain ⟨C, hCPos, hC⟩ := root_section_pointwise_bound hP hU hk hσ hW'
    refine ⟨C, fun x hx => ?_⟩
    have hWeightEq12 : exists_lattice_matrix_factorization V x = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) * exists_lattice_matrix_factorization W' x := by
      simp only [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2, hVDef, Finset.mul_sum, norm_mul, norm_pow, mul_pow, ← pow_mul]
      ring_nf
    calc ‖σ x‖ ^ (2 / k) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E)
        ≤ C * ((1 + normSq2 (U.p x)) ^ n * exists_lattice_matrix_factorization W' x) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) :=
          mul_le_mul_of_nonneg_right (hC x hx) (by positivity)
      _ = C * exists_lattice_matrix_factorization W x := by rw [hWProp, hWeightEq12]; ring

end ArithmeticCore.MilnorWood2.Normalization2
