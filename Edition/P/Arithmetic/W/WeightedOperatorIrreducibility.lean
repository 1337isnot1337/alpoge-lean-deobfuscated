/- Reading edition
Proves irreducibility of a monic bivariate polynomial from degree and characteristic
bounds and a trivial kernel condition for the weighted curve operator modulo the
polynomial.
-/

module
public import P.Arithmetic.B.BivariateCurveDerivationRules

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k : Type} [Field k]

private theorem coeff_coeff_swap4 {R : Type} [CommRing R] (u : R[X][Y]) (i j : ℕ) :
    ((Bivariate.swap u).coeff i).coeff j = (u.coeff j).coeff i := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

private theorem nat_degree_swap_le_iff (u : k[X][Y]) (m : ℕ) :
    (Bivariate.swap u).natDegree ≤ m ↔ ∀ j, (u.coeff j).natDegree ≤ m := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j i hi
    rw [← coeff_coeff_swap4, h i hi, coeff_zero]
  · intro h i hi
    ext j
    rw [coeff_coeff_swap4, h j i hi, coeff_zero]

private theorem swap_ne_zero {u : k[X][Y]} (hu : u ≠ 0) : Bivariate.swap u ≠ 0 := by
  rwa [Ne, AddEquivClass.map_eq_zero_iff]

private theorem factor_coeff_nat_degree_le {n : ℕ} {G A B : k[X][Y]} (h : G = A * B) (hG : G ≠ 0)
    (hX : ∀ j, (G.coeff j).natDegree ≤ n) (j : ℕ) : (A.coeff j).natDegree ≤ n := by
  have hA : A ≠ 0 := by rintro rfl; exact hG (by rw [h, zero_mul])
  have hB : B ≠ 0 := by rintro rfl; exact hG (by rw [h, mul_zero])
  rw [← nat_degree_swap_le_iff] at hX
  revert j
  rw [← nat_degree_swap_le_iff]
  rw [h, map_mul, natDegree_mul (swap_ne_zero hA) (swap_ne_zero hB)] at hX
  omega

private theorem nat_degree_coeff_derivative_le3 {m : ℕ} {A : k[X][Y]} (h : ∀ j, (A.coeff j).natDegree ≤ m)
    (j : ℕ) : ((derivative A).coeff j).natDegree ≤ m := by
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((j : k[X]) + 1).natDegree = 0 := by exact_mod_cast natDegree_natCast (R := k) (j + 1)
  rw [this, add_zero]
  exact h _

private theorem one_le_nat_degree_of_nonunit_dvd {G A : k[X][Y]} (hm : G.Monic) (hA : A ∣ G) (hu : ¬IsUnit A) :
    1 ≤ A.natDegree := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  apply hu
  have hl := hm.isUnit_leadingCoeff_of_dvd hA
  rw [leadingCoeff, h0] at hl
  rw [eq_C_of_natDegree_eq_zero h0]
  exact hl.map C

theorem irreducible_of_weighted_kernel {n : ℕ} {G : k[X][Y]} (hm : G.Monic) (hn : G.natDegree = n) (hnNonneg : 0 < n)
    (hX : ∀ j, (G.coeff j).natDegree ≤ n) (hchar : ∀ i : ℕ, 0 < i → i ≤ n → (i : k) ≠ 0)
    (hKer : ∀ u : k[X][Y], u.natDegree + 2 ≤ n → (∀ j, (u.coeff j).natDegree ≤ n) →
      G ∣ weightedCurveOperator G (derivative G) u → u = 0) : Irreducible G := by
  have hGNonneg : G ≠ 0 := hm.ne_zero
  have hSwap3 : ¬IsUnit G := fun h => by
    have := natDegree_eq_zero_of_isUnit h
    omega
  by_contra hirr
  obtain ⟨A, hIrreducible4, B, hAB⟩ := WfDvdMonoid.exists_irreducible_factor hSwap3 hGNonneg
  have hNonneg : A ≠ 0 := hIrreducible4.ne_zero
  have hB0 : B ≠ 0 := by rintro rfl; exact hGNonneg (by rw [hAB, mul_zero])
  have hn1 : 1 ≤ A.natDegree := one_le_nat_degree_of_nonunit_dvd hm ⟨B, hAB⟩ hIrreducible4.not_isUnit
  have hdeg : n = A.natDegree + B.natDegree := by rw [← hn, hAB, natDegree_mul hNonneg hB0]
  by_cases hDivEq2 : A ∣ B
  ·
    obtain ⟨Q, rfl⟩ := hDivEq2
    have hQNonneg : Q ≠ 0 := by rintro rfl; exact hB0 (mul_zero A)
    have hQAux : Q.natDegree + 2 ≤ n := by rw [natDegree_mul hNonneg hQNonneg] at hdeg; omega
    have hQLe6 := factor_coeff_nat_degree_le (show G = Q * (A * A) by rw [hAB]; ring) hGNonneg hX
    refine hQNonneg (hKer Q hQAux hQLe6 ⟨A ^ 2 * (partialX2 Q * derivative (derivative Q) -
        derivative Q * partialX2 (derivative Q)) + A * Q * (2 * partialX2 A * derivative (derivative Q) -
        2 * derivative A * partialX2 (derivative Q) - 2 * partialX2 (derivative A) * derivative Q +
        2 * derivative (derivative A) * partialX2 Q) + A * (-4 * partialX2 A * derivative Q ^ 2 +
        4 * derivative A * partialX2 Q * derivative Q) + Q ^ 2 * (4 * partialX2 A * derivative (derivative A) -
        4 * derivative A * partialX2 (derivative A)) + Q * (-2 * partialX2 A * derivative A * derivative Q +
        2 * derivative A ^ 2 * partialX2 Q), ?_⟩)
    rw [hAB]
    simp only [weightedCurveOperator, curveDerivation2, derivative_mul, derivative_add, partialX_mul, partialX_add]
    ring
  ·
    have hBAux3 : ¬IsUnit B := fun h => hirr (hAB ▸ (irreducible_mul_isUnit h).mpr hIrreducible4)
    have hn2 : 1 ≤ B.natDegree := one_le_nat_degree_of_nonunit_dvd hm ⟨A, by rw [hAB, mul_comm]⟩ hBAux3
    set n1 := A.natDegree with hDegreeA
    set hFirstBound4 := B.natDegree with hDegreeB
    obtain ⟨m, hmn⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    set u0 : k[X][Y] := C (hFirstBound4 : k[X]) * (derivative A * B) - C (n1 : k[X]) * (A * derivative B) with hu0
    have hMemA : (derivative A).coeff (n1 - 1) = A.leadingCoeff * (n1 : k[X]) := by
      rw [coeff_derivative, Nat.sub_add_cancel hn1, ← Nat.cast_add_one, Nat.sub_add_cancel hn1]
      rfl
    have hB3 : (derivative B).coeff (hFirstBound4 - 1) = B.leadingCoeff * (hFirstBound4 : k[X]) := by
      rw [coeff_derivative, Nat.sub_add_cancel hn2, ← Nat.cast_add_one, Nat.sub_add_cancel hn2]
      rfl
    have hdBound := natDegree_derivative_le A
    have hBBound2 := natDegree_derivative_le B
    have hdu : (derivative A * B).natDegree ≤ m + 1 := natDegree_mul_le.trans (by omega)
    have hWeightEq : (A * derivative B).natDegree ≤ m + 1 := natDegree_mul_le.trans (by omega)
    have hDegreeU : u0.natDegree + 2 ≤ n := by
      suffices u0.natDegree ≤ m by omega
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hu0, coeff_sub, coeff_C_mul, coeff_C_mul]
      rcases (Nat.succ_le_of_lt hN).eq_or_lt with h | h
      · have hcu : (derivative A * B).coeff N = (derivative A).coeff (n1 - 1) * B.coeff hFirstBound4 := by
          rw [show N = n1 - 1 + hFirstBound4 by omega]
          exact coeff_mul_add_eq_of_natDegree_le hdBound le_rfl
        have hcSpec : (A * derivative B).coeff N = A.coeff n1 * (derivative B).coeff (hFirstBound4 - 1) := by
          rw [show N = n1 + (hFirstBound4 - 1) by omega]
          exact coeff_mul_add_eq_of_natDegree_le le_rfl hBBound2
        rw [hcu, hcSpec, hMemA, hB3]
        simp only [leadingCoeff]
        ring
      · rw [coeff_eq_zero_of_natDegree_lt (hdu.trans_lt h), coeff_eq_zero_of_natDegree_lt (hWeightEq.trans_lt h)]
        ring
    have hNondeg2 : ∀ j, (u0.coeff j).natDegree ≤ n := by
      rw [← nat_degree_swap_le_iff]
      have hGProperty := (nat_degree_swap_le_iff G n).mpr hX
      rw [hAB, map_mul, natDegree_mul (swap_ne_zero hNonneg) (swap_ne_zero hB0)] at hGProperty
      have hsA := (nat_degree_swap_le_iff _ _).mpr
        (nat_degree_coeff_derivative_le3 ((nat_degree_swap_le_iff A _).mp le_rfl))
      have hsB := (nat_degree_swap_le_iff _ _).mpr
        (nat_degree_coeff_derivative_le3 ((nat_degree_swap_le_iff B _).mp le_rfl))
      have key : ∀ (c : ℕ) (p q : k[X][Y]), (Bivariate.swap (C (c : k[X]) * (p * q))).natDegree ≤
          (Bivariate.swap p).natDegree + (Bivariate.swap q).natDegree := by
        intro c p q
        rw [map_mul, map_mul, Bivariate.swap_C, Polynomial.map_natCast]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_natCast, zero_add]
        exact natDegree_mul_le
      rw [hu0, map_sub]
      exact (natDegree_sub_le _ _).trans (max_le ((key _ _ _).trans (by omega)) ((key _ _ _).trans (by omega)))
    have hW : G ∣ weightedCurveOperator G (derivative G) u0 := by
      refine ⟨(C (n1 : k[X]) + C (hFirstBound4 : k[X])) * (A * derivative A * partialX2 B * derivative (derivative B) -
        A * derivative A * derivative B * partialX2 (derivative B) +
        A * partialX2 (derivative A) * derivative B ^ 2 -
        A * derivative (derivative A) * partialX2 B * derivative B +
        partialX2 A * derivative A * B * derivative (derivative B) -
        2 * partialX2 A * derivative A * derivative B ^ 2 -
        partialX2 A * derivative (derivative A) * B * derivative B -
        derivative A ^ 2 * B * partialX2 (derivative B) + 2 * derivative A ^ 2 * partialX2 B * derivative B +
        derivative A * partialX2 (derivative A) * B * derivative B), ?_⟩
      rw [hu0, hAB]
      simp only [weightedCurveOperator, curveDerivation2, derivative_mul, derivative_add, derivative_sub, derivative_C,
        partialX_mul, partialX_add, partialX_sub, partialX_C, derivative_natCast, C_0]
      ring
    have h0 := hKer u0 hDegreeU hNondeg2 hW
    rw [hu0, sub_eq_zero] at h0
    have hdvd : A ∣ C (hFirstBound4 : k[X]) * (derivative A * B) := by
      rw [h0]
      exact ⟨C (n1 : k[X]) * derivative B, by ring⟩
    have hcast : ∀ i : ℕ, 0 < i → i ≤ n → (i : k[X]) ≠ 0 := fun i hi hBounds2 => by
      rw [← map_natCast C i]
      exact C_ne_zero.mpr (hchar i hi hBounds2)
    have hunit : IsUnit (C (hFirstBound4 : k[X]) : k[X][Y]) := by
      rw [← map_natCast C hFirstBound4]
      exact isUnit_C.mpr (isUnit_C.mpr (hchar hFirstBound4 (by omega) (by omega)).isUnit)
    rcases hIrreducible4.prime.dvd_or_dvd hdvd with h | h
    · exact hIrreducible4.not_isUnit (isUnit_of_dvd_unit h hunit)
    rcases hIrreducible4.prime.dvd_or_dvd h with h | h
    · have hDerivAux8 : derivative A ≠ 0 := by
        intro h'
        rw [h', coeff_zero] at hMemA
        exact mul_ne_zero (leadingCoeff_ne_zero.mpr hNonneg) (hcast n1 (by omega) (by omega)) hMemA.symm
      have h1 := natDegree_le_of_dvd h hDerivAux8
      have h2 := natDegree_derivative_lt (p := A) (by omega)
      omega
    · exact hDivEq2 h

end ArithmeticCore.FrobeniusProjectiveFiltration
