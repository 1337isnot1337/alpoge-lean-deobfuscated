/- Reading edition
For a prime p and a field of characteristic p, a weighted homogeneous polynomial
over Witt vectors has first two evaluated coordinates given by the reduced
polynomial and its partial derivatives plus a correction term. The correction term
is weighted homogeneous of degree p times the original degree, and its partial
derivatives are identified.
-/

import P.ExplicitBounds.S.SecondWittCoordinateFormulas
import P.ExplicitBounds.W.WittCurveCoordinatesAndHomogenization

noncomputable section
namespace ArithBounds.Curves2
open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] {a : ℕ}

private theorem lift_eval_int_binary (c : MvPolynomial (Fin 2) ℤ) (g h : MvPolynomial (Fin 3) K) :
    renameToZerothCoordinates2 K (eval₂Hom (Int.castRingHom _) ![g, h] c) =
      eval₂Hom (Int.castRingHom _) ![renameToZerothCoordinates2 K g, renameToZerothCoordinates2 K h] c :=
  ringHom_apply_bivariate_eval (renameToZerothCoordinates2 K).toRingHom c g h

private def hasWittCoordinateExpansion (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (map wittReduction f).IsWeightedHomogeneous (curveWeights a) e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (curveWeights a) (p * e) ∧
    (eval₂ (WittVector.map C) (twoTermWittVariables p K) f).coeff 0 =
      renameToZerothCoordinates2 K (map wittReduction f) ∧
    (eval₂ (WittVector.map C) (twoTermWittVariables p K) f).coeff 1 =
      ∑ j, renameToZerothCoordinates2 K (pderiv j (map wittReduction f) ^ p) * X (j, 1) + renameToZerothCoordinates2 K C0 ∧
    ∀ j, pderiv j C0 = pderiv j (map wittReduction f) ^ p * X j ^ (p - 1) -
      map wittReduction f ^ (p - 1) * pderiv j (map wittReduction f)

private theorem witt_expansion_zero (e : ℕ) : hasWittCoordinateExpansion p K a e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0,
    isWeightedHomogeneous_zero _ _ _, by simp, by simp [hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩

private theorem witt_expansion_constant (c : WittVector p K) : hasWittCoordinateExpansion p K a 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, by simp [renameToZerothCoordinates2, hp.out.ne_zero],
    fun j => by simp [hp.out.ne_zero]⟩
  simp only [eval₂_C, WittVector.map_coeff, map_C, renameToZerothCoordinates2, rename_C]
  rfl

private theorem witt_expansion_variable (i : Fin 3) : hasWittCoordinateExpansion p K a (curveWeights a i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    by simp [twoTermWittVariables, renameToZerothCoordinates2], ?_, fun j => ?_⟩
  · fin_cases i <;>
      simp [twoTermWittVariables, renameToZerothCoordinates2, pderiv_X, Pi.single_apply, hp.out.ne_zero]
  · fin_cases i <;> fin_cases j <;> simp [pderiv_X, hp.out.ne_zero]

variable [CharP K p]

private theorem hasWittCoordinateExpansion.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : hasWittCoordinateExpansion p K a e g) (hh : hasWittCoordinateExpansion p K a e h) :
    hasWittCoordinateExpansion p K a e (g + h) := by
  obtain ⟨hg0, C1, hC1Homogeneous, hg1, hg2, hg3⟩ := hg
  obtain ⟨hhReductionHomogeneous, C2, hCRightHomogeneous, hhCoeffZero, hhCoeffOne, hhPderiv⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add hhReductionHomogeneous,
    C1 + C2 + eval₂Hom (Int.castRingHom _) ![map wittReduction g, map wittReduction h]
      (wittAddCarry p), ?_, ?_, ?_, fun j => ?_⟩
  · exact (hC1Homogeneous.add hCRightHomogeneous).add
      (is_weighted_homogeneous_eval_binary (witt_add_carry_is_homogeneous p) hg0 hhReductionHomogeneous)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, hhCoeffZero, map_add, map_add]
  · rw [eval₂_add, witt_add_coeff_one, hg1, hhCoeffZero, hg2, hhCoeffOne, map_add (map wittReduction),
      ← lift_eval_int_binary]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · rw [map_add (map wittReduction), map_add, map_add, hg3, hhPderiv, pderiv_bivariate_comp_chain_rule,
      pderiv_zero_wittCarry, pderiv_one_witt_add_carry]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_pow_char]
    ring

private theorem hasWittCoordinateExpansion.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : hasWittCoordinateExpansion p K a e₁ g) (hh : hasWittCoordinateExpansion p K a e₂ h) :
    hasWittCoordinateExpansion p K a (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, hC1Homogeneous, hg1, hg2, hg3⟩ := hg
  obtain ⟨hhReductionHomogeneous, C2, hCRightHomogeneous, hhCoeffZero, hhCoeffOne, hhPderiv⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul hhReductionHomogeneous,
    map wittReduction g ^ p * C2 + map wittReduction h ^ p * C1, ?_, ?_, ?_, fun j => ?_⟩
  · have hGPowC2Homogeneous := (hg0.pow p).mul hCRightHomogeneous
    have hHPowC1Homogeneous := (hhReductionHomogeneous.pow p).mul hC1Homogeneous
    rw [smul_eq_mul, ← mul_add] at hGPowC2Homogeneous
    rw [smul_eq_mul, ← mul_add, add_comm e₂] at hHPowC1Homogeneous
    exact hGPowC2Homogeneous.add hHPowC1Homogeneous
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, hhCoeffZero, map_mul, map_mul]
  · rw [eval₂_mul, witt_mul_coeff_one_of_char_p, hg1, hhCoeffZero, hg2, hhCoeffOne]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · have hz (q : MvPolynomial (Fin 3) K) : pderiv j (q ^ p) = 0 := by
      simp [Derivation.leibniz_pow]
    have hPowSplit (x : MvPolynomial (Fin 3) K) : x ^ p = x ^ (p - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    rw [map_mul (map wittReduction)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, hhPderiv, mul_zero, add_zero,
      add_pow_char]
    simp only [hPowSplit]
    ring

private theorem hasWittCoordinateExpansion.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)}
    (hg : hasWittCoordinateExpansion p K a e g) (n : ℕ) : hasWittCoordinateExpansion p K a (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using witt_expansion_constant (p := p) (K := K) (a := a) 1
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hg

private theorem witt_expansion_monomial (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    hasWittCoordinateExpansion p K a (Finsupp.weight (curveWeights a) m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight (curveWeights a) m =
      0 + (m 0 * curveWeights a 0 + m 1 * curveWeights a 1 + m 2 * curveWeights a 2) := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three]
  rw [h, hw]
  exact (witt_expansion_constant c).mul ((((witt_expansion_variable 0).pow _).mul ((witt_expansion_variable 1).pow _)).mul
    ((witt_expansion_variable 2).pow _))

theorem exists_witt_coordinate_correction {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {a e : ℕ} {f : MvPolynomial (Fin 3) (WittVector p K)}
    (hf : f.IsWeightedHomogeneous (curveWeights a) e) :
    ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (curveWeights a) (p * e) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoTermWittVariables p K) f).coeff 0 =
        renameToZerothCoordinates2 K (MvPolynomial.map wittReduction f) ∧
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoTermWittVariables p K) f).coeff 1 =
        ∑ j, renameToZerothCoordinates2 K (MvPolynomial.pderiv j (MvPolynomial.map wittReduction f) ^ p) *
          MvPolynomial.X (j, 1) + renameToZerothCoordinates2 K C0 ∧
      ∀ j, MvPolynomial.pderiv j C0 =
        MvPolynomial.pderiv j (MvPolynomial.map wittReduction f) ^ p * MvPolynomial.X j ^ (p - 1) -
          MvPolynomial.map wittReduction f ^ (p - 1) *
            MvPolynomial.pderiv j (MvPolynomial.map wittReduction f) := by
  have key : hasWittCoordinateExpansion p K a e f := by
    rw [f.as_sum]
    refine Finset.sum_induction _ _ (fun _ _ => hasWittCoordinateExpansion.add) (witt_expansion_zero e) ?_
    intro m hm
    simpa [hf (mem_support_iff.mp hm)] using witt_expansion_monomial (a := a) m (f.coeff m)
  obtain ⟨-, C0, h0, h1, h2, h3⟩ := key
  exact ⟨C0, h0, h1, h2, h3⟩

end ArithBounds.Curves2
