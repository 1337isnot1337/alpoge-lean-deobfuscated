/- Reading edition
Encodes uA+vB as a convolution matrix acting on coefficient vectors, bounds entry heights,
and uses a Siegel-type solution to obtain low-height combination coefficients.
-/

module
public import P.Consequences.P.PolynomialHeightAndGapEstimateInputs

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open Polynomial ArithmeticCore.V.Vojta StatementData

variable {F : Type} [Field F]

private def polyOfCoeffs2 {k : ℕ} (x : Fin (k + 1) → F) : F[X] := ∑ j, C (x j) * X ^ (j : ℕ)

private theorem degree_poly_of_coeffs_le {k : ℕ} (x : Fin (k + 1) → F) :
    (polyOfCoeffs2 x).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)

private theorem coeff_poly_of_coeffs_cases {k : ℕ} (x : Fin (k + 1) → F) (n : ℕ) :
    (polyOfCoeffs2 x).coeff n = 0 ∨ ∃ j, (polyOfCoeffs2 x).coeff n = x j := by
  simp only [polyOfCoeffs2, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases h : n < k + 1
  · refine Or.inr ⟨⟨n, h⟩, ?_⟩
    rw [Finset.sum_eq_single ⟨n, h⟩ (fun j _ hj => ?_) (by simp)]
    · simp
    · simp only [ite_eq_right_iff]
      exact fun e => absurd (Fin.ext e.symm) hj
  · refine Or.inl (Finset.sum_eq_zero fun j _ => ?_)
    simp only [ite_eq_right_iff]
    intro e
    have := j.2
    omega

private theorem polynomial_of_coeffs_eq_self4 {k : ℕ} {p : F[X]} (hp : p.natDegree ≤ k) :
    polyOfCoeffs2 (fun j : Fin (k + 1) => p.coeff j) = p := by
  rw [polyOfCoeffs2, Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j) (k + 1)]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

private theorem coeff_mul_poly_of_coeffs {k : ℕ} (x : Fin (k + 1) → F) (A : F[X]) (i : ℕ) :
    (polyOfCoeffs2 x * A).coeff i =
      ∑ j : Fin (k + 1), (if (j : ℕ) ≤ i then A.coeff (i - j) else 0) * x j := by
  simp only [polyOfCoeffs2, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul']
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private def convolutionMatrix (g k : ℕ) (A B : F[X]) :
    Matrix (Fin (2 * g + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) F :=
  fun i => Sum.elim (fun j => if (j : ℕ) ≤ i then A.coeff (i - j) else 0)
    (fun j => if (j : ℕ) ≤ i then B.coeff (i - j) else 0)

private theorem convolution_mul_vec (g k : ℕ) (A B : F[X])
    (x : Fin (k + 1) ⊕ Fin (k + 1) → F) (i : Fin (2 * g + 1)) :
    (convolutionMatrix g k A B).mulVec x i =
      (polyOfCoeffs2 (x ∘ Sum.inl) * A + polyOfCoeffs2 (x ∘ Sum.inr) * B).coeff i := by
  simp [Matrix.mulVec, dotProduct, convolutionMatrix, Fintype.sum_sum_type, coeff_mul_poly_of_coeffs]

section NumberField

variable [NumberField F]

private theorem bounded_poly_of_coeffs {k b : ℕ} (x : Fin (k + 1) → F) (hk : k ≤ b)
    (hx : ∀ j, ht (x j) ≤ b) : PolynomialHeightBound b (polyOfCoeffs2 x) := by
  refine ⟨(degree_poly_of_coeffs_le x).trans hk, fun n => ?_⟩
  rcases coeff_poly_of_coeffs_cases x n with h | ⟨j, h⟩ <;> rw [h]
  · simp
  · exact hx j

private theorem convolution_entry_height {g k : ℕ} {A B : F[X]} (hA : PolynomialHeightBound g A)
    (hB : PolynomialHeightBound g B) (i : Fin (2 * g + 1)) (j : Fin (k + 1) ⊕ Fin (k + 1)) :
    ht (convolutionMatrix g k A B i j) ≤ g := by
  rcases j with j | j <;> simp only [convolutionMatrix, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> simp [hA.2, hB.2]

private theorem pow_mul_le_sixfold_iterate {G : ℕ → ℕ} (h : Good G) (g : ℕ) :
    (8 * (2 * g + 3)) ^ (2 * g + 1) * (g + 1) ≤ G^[6] g := by
  have h₃ : g + 1000 ≤ G^[3] g := h.val_add_le (h.le_growth_iterate 2 g) (h.thousand_le_iterate g)
  have h₄ : 8 * (2 * g + 3) ≤ G^[4] g := le_trans (by nlinarith) (h.val_prod_le_add h₃ h₃)
  have hTwiceGAddOneLeFourth : 2 * g + 1 ≤ G^[4] g := le_trans (by nlinarith) (h.val_prod_le_add h₃ h₃)
  have h₅ : g + 1 ≤ G^[5] g := h.up (le_trans (by omega) h₃) (by norm_num)
  exact h.val_prod_le_add (h.twice_pow_le h₄ hTwiceGAddOneLeFourth) h₅

theorem bezout_coefficients_bound : BezoutFromLinearSystems := by
  intro G G' hG hLinearBound g k F _ _ A B D hk hA hB hD ⟨u₀, v₀, hInitialU, hv₀, h₀⟩
  obtain ⟨x, hx, hxb⟩ := hLinearBound F _ _ (convolutionMatrix g k A B) (fun i => D.coeff i) g
    (Nat.cast_nonneg g) (convolution_entry_height hA hB) (fun i => hD.2 i)
    ⟨Sum.elim (fun j => u₀.coeff j) (fun j => v₀.coeff j), funext fun i => by
      rw [convolution_mul_vec, Sum.elim_comp_inl, Sum.elim_comp_inr, polynomial_of_coeffs_eq_self4 hInitialU,
        polynomial_of_coeffs_eq_self4 hv₀, h₀]⟩
  have hN := hG.le (pow_mul_le_sixfold_iterate hG.1 g) (by norm_num)
  have hKLeGPrime : k ≤ G' g := hk.trans (hG.le (hG.1.le_growth_iterate 0 g) (by norm_num))
  have hbound (j) : ht (x j) ≤ G' g := by
    refine (hxb j).trans ?_
    have hKCastLeG : (k : ℝ) ≤ g := by exact_mod_cast hk
    simp only [Fintype.card_sum, Fintype.card_fin]
    calc (8 * (((k + 1 + (k + 1) : ℕ) : ℝ) + 1)) ^ (2 * g + 1) * ((g : ℝ) + 1)
        ≤ (8 * (2 * g + 3)) ^ (2 * g + 1) * ((g : ℝ) + 1) := by
          gcongr (8 * ?_) ^ _ * _
          push_cast
          linarith
      _ ≤ G' g := by exact_mod_cast hN
  refine ⟨polyOfCoeffs2 (x ∘ Sum.inl), polyOfCoeffs2 (x ∘ Sum.inr), degree_poly_of_coeffs_le _,
    degree_poly_of_coeffs_le _, bounded_poly_of_coeffs _ hKLeGPrime fun j => hbound _,
    bounded_poly_of_coeffs _ hKLeGPrime fun j => hbound _, ?_⟩
  ext n
  by_cases hn : n < 2 * g + 1
  · have := congrFun hx ⟨n, hn⟩
    rwa [convolution_mul_vec] at this
  · have hCombinationDegreeLtN : (polyOfCoeffs2 (x ∘ Sum.inl) * A + polyOfCoeffs2 (x ∘ Sum.inr) * B).natDegree < n := by
      refine lt_of_le_of_lt (natDegree_add_le_of_degree_le ?_ ?_) (by omega : 2 * g < n) <;>
        refine natDegree_mul_le.trans ?_
      · have := degree_poly_of_coeffs_le (x ∘ Sum.inl); have := hA.1; omega
      · have := degree_poly_of_coeffs_le (x ∘ Sum.inr); have := hB.1; omega
    rw [coeff_eq_zero_of_natDegree_lt hCombinationDegreeLtN, coeff_eq_zero_of_natDegree_lt (by have := hD.1; omega)]

end NumberField

end ArithmeticResults.HomogeneousMap
