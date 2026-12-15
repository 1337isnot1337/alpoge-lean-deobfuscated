/- Reading edition
Shows that polynomials whose squares sum to a constant must be constant, comparing degrees
and nonnegative leading coefficients, so no nonconstant polynomial curve lies on a
specialized sphere fibre.
-/

module
public import P.Arithmetic.S.SphereCapCountingSetup

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SphereCaps
open MvPolynomial ArithmeticCore.IntegralPointCounting2.CellDecomposition

namespace NoPolynomialCurveOnFibre

theorem natDegree_add_of_nonneg_leading {f g : Polynomial ℚ} (hf : 0 ≤ f.leadingCoeff)
    (hg : 0 ≤ g.leadingCoeff) :
    (f + g).natDegree = max f.natDegree g.natDegree ∧ 0 ≤ (f + g).leadingCoeff := by
  rcases eq_or_ne f 0 with rfl | hfNeZero2
  · simpa using hg
  rcases eq_or_ne g 0 with rfl | hg0
  · simpa using hf
  have hf' : 0 < f.leadingCoeff := lt_of_le_of_ne hf (Ne.symm (Polynomial.leadingCoeff_ne_zero.2 hfNeZero2))
  have hg' : 0 < g.leadingCoeff := lt_of_le_of_ne hg (Ne.symm (Polynomial.leadingCoeff_ne_zero.2 hg0))
  rcases lt_trichotomy f.natDegree g.natDegree with h | h | h
  · refine ⟨by rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h, max_eq_right h.le], ?_⟩
    rw [Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree h)]
    exact hg
  · have hLeadingSumNeZero : f.leadingCoeff + g.leadingCoeff ≠ 0 := (add_pos hf' hg').ne'
    have hDegreeEq : f.degree = g.degree := by
      rw [Polynomial.degree_eq_natDegree hfNeZero2, Polynomial.degree_eq_natDegree hg0, h]
    refine ⟨?_, ?_⟩
    · have hsum := Polynomial.degree_add_eq_of_leadingCoeff_add_ne_zero hLeadingSumNeZero
      rw [hDegreeEq, max_self] at hsum
      rw [Polynomial.natDegree_eq_of_degree_eq hsum, h, max_self]
    · rw [Polynomial.leadingCoeff_add_of_degree_eq hDegreeEq hLeadingSumNeZero]
      exact (add_pos hf' hg').le
  · refine ⟨by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h, max_eq_left h.le], ?_⟩
    rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree h)]
    exact hf

theorem natDegree_sq_nonneg_leading (f : Polynomial ℚ) :
    (f ^ 2).natDegree = 2 * f.natDegree ∧ 0 ≤ (f ^ 2).leadingCoeff := by
  refine ⟨Polynomial.natDegree_pow f 2, ?_⟩
  rw [Polynomial.leadingCoeff_pow]
  exact sq_nonneg _

theorem sum_three_sq_const_natDegree_zero {u : Fin 3 → Polynomial ℚ} {a : ℚ}
    (h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = Polynomial.C a) (i : Fin 3) : (u i).natDegree = 0 := by
  obtain ⟨d0, hFirstSqLeadingNonneg⟩ := natDegree_sq_nonneg_leading (u 0)
  obtain ⟨d1, l1⟩ := natDegree_sq_nonneg_leading (u 1)
  obtain ⟨d2, hThirdSqLeadingNonneg⟩ := natDegree_sq_nonneg_leading (u 2)
  obtain ⟨hPairNatDegree, hPairLeadingNonneg⟩ := natDegree_add_of_nonneg_leading hFirstSqLeadingNonneg l1
  obtain ⟨hDegreeConstraint, -⟩ := natDegree_add_of_nonneg_leading hPairLeadingNonneg hThirdSqLeadingNonneg
  rw [h, Polynomial.natDegree_C, hPairNatDegree, d0, d1, d2] at hDegreeConstraint
  fin_cases i <;> simp <;> omega

theorem aeval_rename_specialize (p : Fin (2 + 10) → Polynomial ℚ) (z : Fin 4 → ℚ)
    (f : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    aeval p (rename finSumFinEquiv (aeval (Sum.elim (fun j => C (z j)) X) f)) =
      aeval (Sum.elim (fun j => Polynomial.C (z j)) (fun l => p (finSumFinEquiv l))) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f n h =>
    simp only [map_mul, h]
    congr 1
    cases n <;> simp

end NoPolynomialCurveOnFibre

theorem no_polynomial_curve_on_fibre : NoPolynomialCurveOnFibre := by
  rintro c m x₀ H y ⟨p, ⟨i, hi⟩, -, hF⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin 2 ⊕ Fin 10 → Polynomial ℚ, p = fun i => q (finSumFinEquiv.symm i) :=
    ⟨fun l => p (finSumFinEquiv l), by simp⟩
  have heq : ∀ k, aeval (Sum.elim (fun j => Polynomial.C (paramPoint m x₀ j)) q) (sphereSystem c k) = 0 := by
    intro k
    have h := hF _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
    rw [NoPolynomialCurveOnFibre.aeval_rename_specialize] at h
    simpa using h
  have h0 := heq 0
  have h1 := heq 1
  have h2 := heq 2
  have h3 := heq 3
  have h4 := heq 4
  have h5 := heq 5
  have hEqSix := heq 6
  have h7 := heq 7
  have hEqEight := heq 8
  have hEqNine := heq 9
  simp [sphereSystem, paramPoint] at h0 h1 h2 h3 h4 h5 hEqSix h7 hEqEight hEqNine
  have hu : ∀ j, (q (chartCoordinateIndex c j)).natDegree = 0 :=
    NoPolynomialCurveOnFibre.sum_three_sq_const_natDegree_zero (u := fun j => q (chartCoordinateIndex c j)) (a := m)
      (by rw [map_natCast]; linear_combination h0)
  choose a ha using fun j => Polynomial.natDegree_eq_zero.1 (hu j)
  have ha0 := ha 0
  have hAtOne := ha 1
  have hAtTwo := ha 2
  have hc : ∀ l, ∃ b : ℚ, Polynomial.C b = q l := by
    rintro (l | k)
    · fin_cases c <;> fin_cases l <;> simp [chartCoordinateIndex] at ha0 hAtOne hAtTwo ⊢ <;>
        first | exact ⟨_, ha0⟩ | exact ⟨_, hAtOne⟩ | exact ⟨_, hAtTwo⟩
    · fin_cases k <;> simp only [Fin.reduceFinMk, Fin.isValue]
      · fin_cases c <;> simp [chartCoordinateIndex] at ha0 hAtOne hAtTwo ⊢ <;>
          first | exact ⟨_, ha0⟩ | exact ⟨_, hAtOne⟩ | exact ⟨_, hAtTwo⟩
      · exact ⟨a 0 - x₀ 0, by simp only [map_sub, map_intCast]; linear_combination ha 0 - h1⟩
      · exact ⟨a 1 - x₀ 1, by simp only [map_sub, map_intCast]; linear_combination ha 1 - h2⟩
      · exact ⟨a 2 - x₀ 2, by simp only [map_sub, map_intCast]; linear_combination ha 2 - h3⟩
      · exact ⟨a 0 + 1, by simp only [map_add, map_one]; linear_combination ha 0 - h4⟩
      · exact ⟨a 1 + 1, by simp only [map_add, map_one]; linear_combination ha 1 - h5⟩
      · exact ⟨a 2 + 1, by simp only [map_add, map_one]; linear_combination ha 2 - hEqSix⟩
      · exact ⟨a 0 - x₀ 0 + 1, by simp only [map_add, map_sub, map_one, map_intCast]; linear_combination ha 0 - h7⟩
      · exact ⟨a 1 - x₀ 1 + 1, by simp only [map_add, map_sub, map_one, map_intCast]; linear_combination ha 1 - hEqEight⟩
      · exact ⟨a 2 - x₀ 2 + 1, by simp only [map_add, map_sub, map_one, map_intCast]; linear_combination ha 2 - hEqNine⟩
  obtain ⟨b, hb⟩ := hc (finSumFinEquiv.symm i)
  simp only [← hb, Polynomial.natDegree_C] at hi
  exact lt_irrefl 0 hi

end ArithmeticCore.IntegralPointCounting2.SphereCaps
