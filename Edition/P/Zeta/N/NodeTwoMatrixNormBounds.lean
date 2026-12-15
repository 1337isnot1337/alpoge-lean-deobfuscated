/- Reading edition
Bounds the node-two coordinate matrix in both directions by writing its action as
coefficients of a shifted polynomial, giving K^r norm equivalence via binomial estimates
and the substitution X ↦ X − 3/2.
-/

module
public import P.Zeta.F.FilterKernelAndPlaceTransforms
public import Mathlib

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace ZetaTheory.Filter.NodeTwoMatrixBounds

open ZetaTheory.Filter

private lemma la_two_eq : la 2 = 2 / 5 := by
  have h : complementWeight 2 * A 2 = (2 / 5 : ℝ) ^ 2 := by norm_num [complementWeight, A]
  rw [la, h, Real.sqrt_sq (by norm_num)]

private lemma det_nonneg2 : 0 ≤ det := by norm_num [det, kernelConst, offDiagBlock, hPowLe34]

private def complementConst : ℝ := Real.sqrt det / la 2

private lemma complementConst_sq : complementConst ^ 2 = 1 / 5 := by
  rw [complementConst, div_pow, Real.sq_sqrt det_nonneg2, la_two_eq]; norm_num [det, kernelConst, offDiagBlock, hPowLe34]

private lemma complementConst_nonneg : 0 ≤ complementConst := by
  rw [complementConst, la_two_eq]; positivity

private lemma complementConst_le_one : complementConst ≤ 1 := by
  nlinarith [complementConst_sq, complementConst_nonneg]

private lemma normalized_linear_poly_at_infty : normalizedLinearPoly 2 = C (2 / 5 : ℝ) * (X + C (3 / 2)) := by
  show C (offDiagBlock / la 2) + C (hPowLe34 / la 2) * X = _
  have h1 : offDiagBlock / la 2 = 2 / 5 * (3 / 2) := by rw [la_two_eq]; norm_num [offDiagBlock]
  have h2 : hPowLe34 / la 2 = 2 / 5 := by rw [la_two_eq]; norm_num [hPowLe34]
  rw [h1, h2, C_mul]; ring

private lemma orthogonal_linear_poly_at_infty : orthogonalLinearPoly 2 = C complementConst := rfl

private def nodeTwoCoeff (r l : ℕ) : ℝ :=
  Real.sqrt (r.choose l : ℝ) * (2 / 5) ^ (r - l) * complementConst ^ l

private lemma mapVector_two_eq_shifted (r l : ℕ) :
    C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * normalizedLinearPoly 2 ^ (r - l) * orthogonalLinearPoly 2 ^ l =
      C (nodeTwoCoeff r l) * (X + C (3 / 2 : ℝ)) ^ (r - l) := by
  rw [normalized_linear_poly_at_infty, orthogonal_linear_poly_at_infty, mul_pow, nodeTwoCoeff]
  simp only [map_mul, map_pow]
  ring

private lemma nodeMatrix_two_apply (r : ℕ) (k l : Fin (r + 1)) :
    weightedPowerCoeffMatrix r 2 k l = nodeTwoCoeff r (l : ℕ) *
      ((3 / 2 : ℝ) ^ (r - (l : ℕ) - (k : ℕ)) * ((r - (l : ℕ)).choose (k : ℕ) : ℝ)) := by
  show (C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * normalizedLinearPoly 2 ^ (r - (l : ℕ)) * orthogonalLinearPoly 2 ^ (l : ℕ)).coeff k = _
  rw [mapVector_two_eq_shifted, coeff_C_mul, coeff_X_add_C_pow]

private lemma choose_le_two_pow_of_le {n r : ℕ} (h : n ≤ r) (k : ℕ) : (n.choose k : ℝ) ≤ 2 ^ r := by
  exact_mod_cast (Nat.choose_le_two_pow n k).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma abs_nodeMatrix_two_le (r : ℕ) (k l : Fin (r + 1)) : |weightedPowerCoeffMatrix r 2 k l| ≤ 4 ^ r := by
  have hs0 := complementConst_nonneg
  have h1 : Real.sqrt (r.choose (l : ℕ) : ℝ) ≤ 2 ^ r := by
    have hC := choose_le_two_pow_of_le (le_refl r) (l : ℕ)
    have hp : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    calc Real.sqrt (r.choose (l : ℕ) : ℝ) ≤ Real.sqrt ((2 ^ r) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 ^ r := Real.sqrt_sq (by positivity)
  have h2 : (2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ) - (k : ℕ)) ≤ 1 := by
    calc (2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ) - (k : ℕ))
        ≤ (2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
            (by positivity)
      _ = (3 / 5) ^ (r - (l : ℕ)) := by rw [← mul_pow]; norm_num
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : complementConst ^ (l : ℕ) ≤ 1 := pow_le_one₀ hs0 complementConst_le_one
  have h4 := choose_le_two_pow_of_le (Nat.sub_le r (l : ℕ)) (k : ℕ)
  rw [nodeMatrix_two_apply, abs_of_nonneg (by unfold nodeTwoCoeff; positivity)]
  calc nodeTwoCoeff r (l : ℕ) *
        ((3 / 2 : ℝ) ^ (r - (l : ℕ) - (k : ℕ)) * ((r - (l : ℕ)).choose (k : ℕ) : ℝ))
      = Real.sqrt (r.choose (l : ℕ) : ℝ) *
          ((2 / 5 : ℝ) ^ (r - (l : ℕ)) * (3 / 2) ^ (r - (l : ℕ) - (k : ℕ))) * complementConst ^ (l : ℕ) *
          ((r - (l : ℕ)).choose (k : ℕ) : ℝ) := by unfold nodeTwoCoeff; ring
    _ ≤ 2 ^ r * 1 * 1 * 2 ^ r := by gcongr
    _ = 4 ^ r := by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

private lemma succ_sq_le_four_pow (r : ℕ) : ((r : ℝ) + 1) ^ 2 ≤ 4 ^ r := by
  have h : (r : ℝ) + 1 ≤ 2 ^ r := by
    induction r with
    | zero => norm_num
    | succ n ih =>
      push_cast
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)
      rw [pow_succ]; linarith
  calc ((r : ℝ) + 1) ^ 2 ≤ (2 ^ r) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    _ = 4 ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma sq_sum_abs_le_card_mul (r : ℕ) (f : Fin (r + 1) → ℝ) :
    (∑ i, |f i|) ^ 2 ≤ ((r : ℝ) + 1) * ∑ i, f i ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |f i|)
  simpa [sq_abs] using this

private lemma nodeMatrix_two_sq_upper (r : ℕ) (g : Fin (r + 1) → ℝ) :
    ∑ k, (weightedPowerCoeffMatrix r 2 *ᵥ g) k ^ 2 ≤ 64 ^ r * ∑ l, g l ^ 2 := by
  have hMatrixVecSqLe : ∀ k, (weightedPowerCoeffMatrix r 2 *ᵥ g) k ^ 2 ≤ 16 ^ r * (((r : ℝ) + 1) * ∑ l, g l ^ 2) := by
    intro k
    have h1 : |(weightedPowerCoeffMatrix r 2 *ᵥ g) k| ≤ 4 ^ r * ∑ l, |g l| := by
      simp only [Matrix.mulVec, dotProduct]
      calc |∑ l, weightedPowerCoeffMatrix r 2 k l * g l| ≤ ∑ l, |weightedPowerCoeffMatrix r 2 k l * g l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l, 4 ^ r * |g l| := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_nodeMatrix_two_le r k l) (abs_nonneg _)
        _ = 4 ^ r * ∑ l, |g l| := by rw [Finset.mul_sum]
    calc (weightedPowerCoeffMatrix r 2 *ᵥ g) k ^ 2 = |(weightedPowerCoeffMatrix r 2 *ᵥ g) k| ^ 2 := (sq_abs _).symm
      _ ≤ (4 ^ r * ∑ l, |g l|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 16 ^ r * (∑ l, |g l|) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
      _ ≤ 16 ^ r * (((r : ℝ) + 1) * ∑ l, g l ^ 2) :=
          mul_le_mul_of_nonneg_left (sq_sum_abs_le_card_mul r g) (by positivity)
  have hg : 0 ≤ ∑ l, g l ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ k, (weightedPowerCoeffMatrix r 2 *ᵥ g) k ^ 2
      ≤ ∑ _k : Fin (r + 1), 16 ^ r * (((r : ℝ) + 1) * ∑ l, g l ^ 2) :=
        Finset.sum_le_sum fun k _ => hMatrixVecSqLe k
    _ = ((r : ℝ) + 1) ^ 2 * 16 ^ r * ∑ l, g l ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ 4 ^ r * 16 ^ r * ∑ l, g l ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (succ_sq_le_four_pow r) (by positivity)) hg
    _ = 64 ^ r * ∑ l, g l ^ 2 := by rw [← mul_pow]; norm_num

private def shiftedWeightedReversePoly (r : ℕ) (g : Fin (r + 1) → ℝ) : ℝ[X] :=
  ∑ l : Fin (r + 1), C (g l * nodeTwoCoeff r l) * (X + C (3 / 2 : ℝ)) ^ (r - (l : ℕ))

private def weightedReversePoly (r : ℕ) (g : Fin (r + 1) → ℝ) : ℝ[X] :=
  ∑ l : Fin (r + 1), C (g l * nodeTwoCoeff r l) * X ^ (r - (l : ℕ))

private lemma coeff_shiftedPoly_eq_mulVec (r : ℕ) (g : Fin (r + 1) → ℝ) (k : Fin (r + 1)) :
    (shiftedWeightedReversePoly r g).coeff k = (weightedPowerCoeffMatrix r 2 *ᵥ g) k := by
  simp only [shiftedWeightedReversePoly, Matrix.mulVec, dotProduct, finsetSum_coeff, coeff_C_mul,
    coeff_X_add_C_pow, nodeMatrix_two_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma natDegree_shiftedPoly_lt (r : ℕ) (g : Fin (r + 1) → ℝ) :
    (shiftedWeightedReversePoly r g).natDegree < r + 1 := by
  have : (shiftedWeightedReversePoly r g).natDegree ≤ r := by
    apply natDegree_sum_le_of_forall_le
    intro l _
    calc _ ≤ ((X + C (3 / 2 : ℝ)) ^ (r - (l : ℕ))).natDegree := natDegree_C_mul_le _ _
      _ ≤ (r - (l : ℕ)) * (X + C (3 / 2 : ℝ)).natDegree := natDegree_pow_le
      _ ≤ r := by rw [natDegree_X_add_C]; omega
  omega

private lemma shiftedPoly_comp_eq_monomialPoly (r : ℕ) (g : Fin (r + 1) → ℝ) :
    (shiftedWeightedReversePoly r g).comp (X - C (3 / 2)) = weightedReversePoly r g := by
  have h : shiftedWeightedReversePoly r g = (weightedReversePoly r g).comp (X + C (3 / 2)) := by
    simp [shiftedWeightedReversePoly, weightedReversePoly, sum_comp]
  rw [h, comp_assoc]
  simp

private lemma monomialPoly_coeff (r : ℕ) (g : Fin (r + 1) → ℝ) (l : Fin (r + 1)) :
    (weightedReversePoly r g).coeff (r - (l : ℕ)) = g l * nodeTwoCoeff r l := by
  simp only [weightedReversePoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have : r - (l : ℕ) ≠ r - (b : ℕ) := by
      have := l.isLt; have := b.isLt; have := Fin.val_ne_of_ne hb; omega
    simp [this]
  · simp

private lemma abs_shift_binomial_le {r k : ℕ} (hk : k ≤ r) (m : ℕ) :
    |(-(3 / 2 : ℝ)) ^ (k - m) * (k.choose m : ℝ)| ≤ 3 ^ r := by
  rw [abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), Nat.abs_cast]
  have h1 : (3 / 2 : ℝ) ^ (k - m) ≤ (3 / 2) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 := choose_le_two_pow_of_le hk m
  calc (3 / 2 : ℝ) ^ (k - m) * (k.choose m : ℝ) ≤ (3 / 2) ^ r * 2 ^ r := by gcongr
    _ = 3 ^ r := by rw [← mul_pow]; norm_num

private lemma abs_comp_coeff_le (r : ℕ) (g : Fin (r + 1) → ℝ) (m : ℕ) :
    |((shiftedWeightedReversePoly r g).comp (X - C (3 / 2))).coeff m| ≤ 3 ^ r * ∑ k, |(weightedPowerCoeffMatrix r 2 *ᵥ g) k| := by
  rw [comp, eval₂_eq_sum_range' C (natDegree_shiftedPoly_lt r g), finsetSum_coeff,
    ← Fin.sum_univ_eq_sum_range]
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [coeff_C_mul, abs_mul, coeff_shiftedPoly_eq_mulVec, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_shift_binomial_le (Nat.lt_succ_iff.mp k.isLt) m)
    (abs_nonneg _)

private lemma nodeTwoCoeff_sq_ge (r l : ℕ) (hl : l ≤ r) : (4 / 25 : ℝ) ^ r ≤ nodeTwoCoeff r l ^ 2 := by
  have hc : (1 : ℝ) ≤ (r.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hl
  have e1 : ((2 / 5 : ℝ) ^ (r - l)) ^ 2 = (4 / 25) ^ (r - l) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e2 : (complementConst ^ l) ^ 2 = (1 / 5) ^ l := by rw [← pow_mul, mul_comm, pow_mul, complementConst_sq]
  have h : nodeTwoCoeff r l ^ 2 = (r.choose l : ℝ) * (4 / 25) ^ (r - l) * (1 / 5) ^ l := by
    rw [nodeTwoCoeff, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), e1, e2]
  rw [h]
  calc (4 / 25 : ℝ) ^ r = 1 * (4 / 25) ^ (r - l) * (4 / 25) ^ l := by
        rw [one_mul, ← pow_add, Nat.sub_add_cancel hl]
    _ ≤ (r.choose l : ℝ) * (4 / 25) ^ (r - l) * (1 / 5) ^ l :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity))
          (pow_le_pow_left₀ (by norm_num) (by norm_num) l) (by positivity) (by positivity)

private lemma nodeMatrix_two_sq_lower (r : ℕ) (g : Fin (r + 1) → ℝ) :
    ∑ l, g l ^ 2 ≤ 225 ^ r * ∑ k, (weightedPowerCoeffMatrix r 2 *ᵥ g) k ^ 2 := by
  have hY : 0 ≤ ∑ k, (weightedPowerCoeffMatrix r 2 *ᵥ g) k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcol : ∀ l : Fin (r + 1),
      g l ^ 2 ≤ (25 / 4) ^ r * 9 ^ r * (((r : ℝ) + 1) * ∑ k, (weightedPowerCoeffMatrix r 2 *ᵥ g) k ^ 2) := by
    intro l
    have hl : (l : ℕ) ≤ r := Nat.lt_succ_iff.mp l.isLt
    have h1 : |g l * nodeTwoCoeff r l| ≤ 3 ^ r * ∑ k, |(weightedPowerCoeffMatrix r 2 *ᵥ g) k| := by
      rw [← monomialPoly_coeff, ← shiftedPoly_comp_eq_monomialPoly]; exact abs_comp_coeff_le r g _
    have h2 : (g l * nodeTwoCoeff r l) ^ 2 ≤ 9 ^ r * (((r : ℝ) + 1) * ∑ k, (weightedPowerCoeffMatrix r 2 *ᵥ g) k ^ 2) := by
      calc (g l * nodeTwoCoeff r l) ^ 2 = |g l * nodeTwoCoeff r l| ^ 2 := (sq_abs _).symm
        _ ≤ (3 ^ r * ∑ k, |(weightedPowerCoeffMatrix r 2 *ᵥ g) k|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 9 ^ r * (∑ k, |(weightedPowerCoeffMatrix r 2 *ᵥ g) k|) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (sq_sum_abs_le_card_mul r _) (by positivity)
    have h4 : g l ^ 2 * (4 / 25) ^ r ≤ 9 ^ r * (((r : ℝ) + 1) * ∑ k, (weightedPowerCoeffMatrix r 2 *ᵥ g) k ^ 2) :=
      (mul_le_mul_of_nonneg_left (nodeTwoCoeff_sq_ge r l hl) (sq_nonneg _)).trans
        (by rw [← mul_pow]; exact h2)
    calc g l ^ 2 = g l ^ 2 * (4 / 25) ^ r * (25 / 4) ^ r := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ 9 ^ r * (((r : ℝ) + 1) * ∑ k, (weightedPowerCoeffMatrix r 2 *ᵥ g) k ^ 2) * (25 / 4) ^ r :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring
  calc ∑ l, g l ^ 2
      ≤ ∑ _l : Fin (r + 1), (25 / 4) ^ r * 9 ^ r * (((r : ℝ) + 1) * ∑ k, (weightedPowerCoeffMatrix r 2 *ᵥ g) k ^ 2) :=
        Finset.sum_le_sum fun l _ => hcol l
    _ = ((r : ℝ) + 1) ^ 2 * ((25 / 4) ^ r * 9 ^ r) * ∑ k, (weightedPowerCoeffMatrix r 2 *ᵥ g) k ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ 4 ^ r * ((25 / 4) ^ r * 9 ^ r) * ∑ k, (weightedPowerCoeffMatrix r 2 *ᵥ g) k ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (succ_sq_le_four_pow r) (by positivity)) hY
    _ = 225 ^ r * ∑ k, (weightedPowerCoeffMatrix r 2 *ᵥ g) k ^ 2 := by rw [← mul_pow, ← mul_pow]; norm_num

theorem nodeMatrix_two_norm_equiv : ∃ K : ℝ, 1 ≤ K ∧ ∀ (r : ℕ) (g : Fin (r + 1) → ℝ),
    ∑ k, (weightedPowerCoeffMatrix r 2 *ᵥ g) k ^ 2 ≤ K ^ r * ∑ l, g l ^ 2 ∧
      ∑ l, g l ^ 2 ≤ K ^ r * ∑ k, (weightedPowerCoeffMatrix r 2 *ᵥ g) k ^ 2 := by
  refine ⟨1000, by norm_num, fun r g => ⟨?_, ?_⟩⟩
  · exact (nodeMatrix_two_sq_upper r g).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · exact (nodeMatrix_two_sq_lower r g).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end ZetaTheory.Filter.NodeTwoMatrixBounds
