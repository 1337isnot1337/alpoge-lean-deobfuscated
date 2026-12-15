/- Reading edition
Defines the integer polynomial ∏(X − i) for i below J, computes its degree and rational
image, and bounds its coefficients by (J+1)^J to give a growth-based height bound.
-/

module

public import P.Consequences.P.PowerfulValuesAndPolynomialRigidity
import P.Consequences.C.ConsecutiveRootPolynomialProperties

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open Polynomial ArithmeticCore.V.Vojta

private noncomputable def fallingFactorialInt (J : ℕ) : ℤ[X] := ∏ i ∈ Finset.range J, (X - C (i : ℤ))

private theorem map_fallingFactorialInt (J : ℕ) :
    (fallingFactorialInt J).map (Int.castRingHom ℚ) = initialSegmentPolynomial J := by
  simp [fallingFactorialInt, initialSegmentPolynomial, Polynomial.map_prod]

private theorem natDegree_fallingFactorialInt (J : ℕ) : (fallingFactorialInt J).natDegree = J := by
  rw [fallingFactorialInt, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]

private theorem abs_coeff_mul_X_le {p : ℤ[X]} {B : ℤ} (hB : 0 ≤ B) (h : ∀ k, |p.coeff k| ≤ B)
    (k : ℕ) : |(p * X).coeff k| ≤ B := by
  cases k with
  | zero => simpa using hB
  | succ k => simpa using h k

private theorem abs_coeff_fallingFactorialInt_le (J k : ℕ) :
    |(fallingFactorialInt J).coeff k| ≤ (((J + 1) ^ J : ℕ) : ℤ) := by
  induction J generalizing k with
  | zero => simp [fallingFactorialInt, coeff_one]; split_ifs <;> simp
  | succ J ih =>
    rw [fallingFactorialInt, Finset.prod_range_succ, ← fallingFactorialInt, mul_sub, coeff_sub, mul_comm _ (C _),
      coeff_C_mul]
    have hX := abs_coeff_mul_X_le (by positivity) ih k
    calc |(fallingFactorialInt J * X).coeff k - (J : ℤ) * (fallingFactorialInt J).coeff k|
        ≤ (((J + 1) ^ J : ℕ) : ℤ) + J * (((J + 1) ^ J : ℕ) : ℤ) := by
          refine (abs_sub _ _).trans (add_le_add hX ?_)
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (ih k) (Nat.cast_nonneg _)
      _ = (((J + 1) ^ (J + 1) : ℕ) : ℤ) := by push_cast; ring
      _ ≤ (((J + 1 + 1) ^ (J + 1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ _) _

private theorem fallingFactorialInt_bounded {g J : ℕ} (hIndexJ : J ≤ g) :
    IntPolynomialBound (max g ((g + 1) ^ g)) (fallingFactorialInt J) := by
  refine ⟨(natDegree_fallingFactorialInt J).le.trans (hIndexJ.trans (le_max_left _ _)), fun k => ?_⟩
  refine (abs_coeff_fallingFactorialInt_le J k).trans ?_
  have : (J + 1) ^ J ≤ (g + 1) ^ g :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hIndexJ)
  exact_mod_cast this.trans (le_max_right _ _)

theorem falling_factorial_height_bound : AuxiliaryDiscrReduction := by
  intro G G' hL hS g d J hd hIndexJ F _ _ hF x hx
  have hGrowth9 := hL.1
  have hg₁ : max g ((g + 1) ^ g) ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine max_le (hGrowth9.le_growth_iterate 1 g) (le_trans ?_ (hGrowth9.2 g))
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hG : (G (max g ((g + 1) ^ g)) : ℝ) ≤ G' g := by
    exact_mod_cast hL.le (hGrowth9.growth_le_step hg₁) (by norm_num)
  have hMapEq12 := map_fallingFactorialInt J
  have h := hS _ d (fallingFactorialInt J) (hd.trans (le_max_left _ _)) (fallingFactorialInt_bounded hIndexJ)
    (hMapEq12 ▸ (consecutive_roots_separable_and_degree J).1) F hF x (by rwa [hMapEq12])
  rw [hMapEq12] at h
  have hε : 1 / ((max g ((g + 1) ^ g) : ℕ) + 1 : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (max g ((g + 1) ^ g))])
      (by positivity)
  have hx0 := ht_nonneg x
  dsimp only at h ⊢
  nlinarith [mul_le_mul_of_nonneg_right hε hx0]

end ArithmeticResults.HomogeneousMap
