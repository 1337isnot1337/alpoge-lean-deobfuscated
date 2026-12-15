/- Reading edition
Builds polynomials from coefficient vectors and a bordered matrix evaluating x·A(y)+B(y)
at twenty points, bounding entry heights to produce a low-height interpolating curve.
-/

module
public import P.Consequences.R.RationalDistanceHeightReductions
public import P.Consequences.L.LinearFirstPolynomialInterpolation
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open Polynomial ArithmeticCore.V.Vojta StatementData AuxiliaryLemmas

variable {F : Type} [Field F]

private def polyOfCoeffs2 {k : ℕ} (x : Fin (k + 1) → F) : F[X] := ∑ j, C (x j) * X ^ (j : ℕ)

private theorem degree_poly_of_coeffs_le {k : ℕ} (x : Fin (k + 1) → F) :
    (polyOfCoeffs2 x).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)

private theorem coeff_poly_of_coeffs {k : ℕ} (x : Fin (k + 1) → F) (j : Fin (k + 1)) :
    (polyOfCoeffs2 x).coeff j = x j := by
  simp [polyOfCoeffs2, finsetSum_coeff, Fin.val_inj]

private theorem coeff_poly_of_coeffs_cases {k : ℕ} (x : Fin (k + 1) → F) (n : ℕ) :
    (polyOfCoeffs2 x).coeff n = 0 ∨ ∃ j, (polyOfCoeffs2 x).coeff n = x j := by
  by_cases h : n < k + 1
  · exact Or.inr ⟨⟨n, h⟩, coeff_poly_of_coeffs x ⟨n, h⟩⟩
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by have := degree_poly_of_coeffs_le x; omega))

private theorem poly_of_coeffs_coeff {k : ℕ} {p : F[X]} (hp : p.natDegree ≤ k) :
    polyOfCoeffs2 (fun j : Fin (k + 1) ↦ p.coeff j) = p := by
  rw [polyOfCoeffs2, Fin.sum_univ_eq_sum_range (fun j ↦ C (p.coeff j) * X ^ j) (k + 1)]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

private def interpolationMatrix2 (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11) :
    Matrix (Option (Fin 20)) (Fin 11 ⊕ Fin 11) F :=
  fun r ↦ Option.elim r (Pi.single j 1)
    fun i ↦ Sum.elim (fun k ↦ x i * y i ^ (k : ℕ)) fun k ↦ y i ^ (k : ℕ)

private def firstBasisVector : Option (Fin 20) → F := fun r ↦ Option.elim r 1 fun _ ↦ 0

private theorem interpolation_mul_vec_none (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11)
    (v : Fin 11 ⊕ Fin 11 → F) : (interpolationMatrix2 x y j).mulVec v none = v j := by
  simp [interpolationMatrix2, Matrix.mulVec]

private theorem interpolation_mul_vec_some (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11)
    (v : Fin 11 ⊕ Fin 11 → F) (i : Fin 20) :
    (interpolationMatrix2 x y j).mulVec v (some i) =
      linearFirstEval (polyOfCoeffs2 (v ∘ Sum.inl)) (polyOfCoeffs2 (v ∘ Sum.inr)) (x i) (y i) := by
  simp only [interpolationMatrix2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Option.elim,
    Sum.elim_inl, Sum.elim_inr, linearFirstEval, polyOfCoeffs2, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, Function.comp_apply, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring

section NumberField

variable [NumberField F]

private theorem bounded_poly_of_coeffs {k b : ℕ} (x : Fin (k + 1) → F) (hk : k ≤ b)
    (hx : ∀ j, ht (x j) ≤ b) : PolynomialHeightBound b (polyOfCoeffs2 x) := by
  refine ⟨(degree_poly_of_coeffs_le x).trans hk, fun n ↦ ?_⟩
  rcases coeff_poly_of_coeffs_cases x n with h | ⟨j, h⟩ <;> rw [h]
  · simp
  · exact hx j

private theorem interpolation_entry_height {g : ℕ} {x y : Fin 20 → F} (hx : ∀ i, ht (x i) ≤ g)
    (hy : ∀ i, ht (y i) ≤ g) (j : Fin 11 ⊕ Fin 11) (r : Option (Fin 20))
    (k : Fin 11 ⊕ Fin 11) : ht (interpolationMatrix2 x y j r k) ≤ 11 * g := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hPowBound8 (i : Fin 20) (k : Fin 11) : ht (y i ^ (k : ℕ)) ≤ 10 * g := by
    rw [ht_pow]
    exact mul_le_mul (by exact_mod_cast Nat.lt_succ_iff.1 k.2) (hy i) (ht_nonneg _)
      (by norm_num)
  rcases r with _ | i
  · by_cases hk : k = j <;> simp [interpolationMatrix2, hk, hg]
  · rcases k with k | k
    · exact (ht_mul_le _ _).trans (by linarith [hx i, hPowBound8 i k])
    · exact (hPowBound8 i k).trans (by linarith)

private theorem iterate_bound_numeric {G : ℕ → ℕ} (h : Good G) (g : ℕ) :
    184 ^ 21 * (11 * g + 1) ≤ G^[5] g := by
  have h₃ : g + 1000 ≤ G^[3] g := h.val_add_le (h.le_growth_iterate 2 g) (h.thousand_le_iterate g)
  have h₄ : 184 ^ 21 ≤ G^[4] g := h.twice_pow_le (le_trans (by omega) h₃) (le_trans (by omega) h₃)
  have hIterLin : 11 * g + 1 ≤ G^[4] g := le_trans (by nlinarith) (h.val_prod_le_add h₃ h₃)
  exact h.val_prod_le_add h₄ hIterLin

theorem interpolating_curve_exists : TwentyPointInterpolationReduction := by
  intro G G' hG hSystem4 g F _ _ x y hx hy
  obtain ⟨A₀, B₀, hAB₀, hA₀, hB₀, h₀⟩ :=
    AuxiliaryLemmas.exists_linear_first_interpolation F 20 10 (fun i ↦ (x i, y i)) (by norm_num)
  set v₀ : Fin 11 ⊕ Fin 11 → F := Sum.elim (fun k ↦ A₀.coeff k) fun k ↦ B₀.coeff k
  obtain ⟨j, hj⟩ : ∃ j, v₀ j ≠ 0 := by
    by_contra! hWitness
    refine hAB₀.elim (fun h ↦ h ?_) fun h ↦ h ?_
    · rw [← poly_of_coeffs_coeff hA₀]
      simp [polyOfCoeffs2, show ∀ k : Fin 11, A₀.coeff k = 0 from fun k ↦ hWitness (Sum.inl k)]
    · rw [← poly_of_coeffs_coeff hB₀]
      simp [polyOfCoeffs2, show ∀ k : Fin 11, B₀.coeff k = 0 from fun k ↦ hWitness (Sum.inr k)]
  obtain ⟨v, hWitness, hvb⟩ := hSystem4 F _ _ (interpolationMatrix2 x y j) firstBasisVector
    (11 * g) (by positivity) (interpolation_entry_height hx hy j) (fun r ↦ by
      rcases r with _ | i <;> simp [firstBasisVector])
    ⟨(v₀ j)⁻¹ • v₀, funext fun r ↦ by
      rcases r with _ | i
      · simp [interpolation_mul_vec_none, hj, firstBasisVector]
      · rw [Matrix.mulVec_smul, Pi.smul_apply, interpolation_mul_vec_some]
        simp only [v₀, Sum.elim_comp_inl, Sum.elim_comp_inr, poly_of_coeffs_coeff hA₀,
          poly_of_coeffs_coeff hB₀]
        simp [h₀ i, firstBasisVector]⟩
  have hN := hG.le (iterate_bound_numeric hG.1 g) (by norm_num)
  have hScaleAux2 : 10 ≤ G' g := hG.le (le_trans (by norm_num) (hG.1.thousand_le_iterate g)) (by norm_num)
  have hbound (k) : ht (v k) ≤ G' g := by
    refine (hvb k).trans ?_
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    calc (8 * (((11 + 11 : ℕ) : ℝ) + 1)) ^ (20 + 1) * (11 * (g : ℝ) + 1)
        = ((184 ^ 21 * (11 * g + 1) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast hN
  have hvAux4 : v j = 1 := by
    simpa [interpolation_mul_vec_none, firstBasisVector] using congrFun hWitness none
  refine ⟨polyOfCoeffs2 (v ∘ Sum.inl), polyOfCoeffs2 (v ∘ Sum.inr), ?_, degree_poly_of_coeffs_le _,
    degree_poly_of_coeffs_le _, bounded_poly_of_coeffs _ hScaleAux2 fun k ↦ hbound _,
    bounded_poly_of_coeffs _ hScaleAux2 fun k ↦ hbound _, fun i ↦ ?_⟩
  · rcases j with k | k
    · refine Or.inl fun h ↦ ?_
      simpa [h, hvAux4] using coeff_poly_of_coeffs (v ∘ Sum.inl) k
    · refine Or.inr fun h ↦ ?_
      simpa [h, hvAux4] using coeff_poly_of_coeffs (v ∘ Sum.inr) k
  · rw [← interpolation_mul_vec_some x y j, hWitness]
    rfl

end NumberField

end ArithmeticResults.HomogeneousMap
