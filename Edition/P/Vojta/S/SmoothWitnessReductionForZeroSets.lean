/- Reading edition
Shows every zero of a nonzero integer polynomial is a zero of some polynomial with
nonvanishing gradient from a finite family, with complexity bounded by the original
complexity times a factorial.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.Vojta.I.IntegerPolynomialComplexity
import P.SurfaceInequalities.N.NonsingularWitnessPolynomials

noncomputable section

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.TangentFrame Module NumberField Coordinates4 MvPolynomial
open scoped Classical

namespace SmoothWitnessReduction

open nonsingular_witness_finset

lemma exists_finite_cover_by_regular_zeros (N : ℕ) : ∀ {n : ℕ} (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → q.totalDegree < N →
    ∃ Y : Finset (MvPolynomial (Fin n) ℤ), (∀ q' ∈ Y, polynomialSize3 q' ≤ polynomialSize3 q * N.factorial) ∧
      ∀ b : Fin n → Qbar, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ evalPartialDeriv2 b q' ≠ 0 := by
  induction N with
  | zero => intro n q _ h; omega
  | succ N ih =>
    intro n q hq hQBound
    have hY : ∀ i, ∃ Y : Finset (MvPolynomial (Fin n) ℤ), (∀ q' ∈ Y, polynomialSize3 q' ≤ polynomialSize3 q * (N + 1).factorial) ∧
        (pderiv i q ≠ 0 → ∀ b : Fin n → Qbar, aeval b (pderiv i q) = 0 →
          ∃ q' ∈ Y, aeval b q' = 0 ∧ evalPartialDeriv2 b q' ≠ 0) := by
      intro i
      by_cases hi : pderiv i q = 0
      · exact ⟨∅, by simp, fun h => (h hi).elim⟩
      · have hlt := total_degree_pderiv_lt_of_ne_zero10 q i hi
        obtain ⟨Y, hb, hY⟩ := ih (pderiv i q) hi (by omega)
        refine ⟨Y, fun q' hq' => (hb q' hq').trans ?_, fun _ => hY⟩
        rw [Nat.factorial_succ, ← mul_assoc]
        refine Nat.mul_le_mul_right _ ?_
        rw [IntPolyComplexity.complexity_eq_degree_add_count, IntPolyComplexity.complexity_eq_degree_add_count, add_mul]
        exact Nat.add_le_add (hlt.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
          ((IntPolyComplexity.coeff_count_pderiv_le i q).trans (Nat.mul_le_mul_left _ hQBound.le))
    choose Y hB hY using hY
    refine ⟨insert q (Finset.univ.biUnion Y), fun q' hq' => ?_, fun b hb => ?_⟩
    · rcases Finset.mem_insert.1 hq' with rfl | h
      · exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
      · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
        exact hB i q' hi
    by_cases hg : evalPartialDeriv2 b q = 0
    · have hd : ∃ i, pderiv i q ≠ 0 := by
        by_contra hc
        push Not at hc
        have hc' := eq_C_of_pderiv_eq_zero2 q hc
        rw [hc', aeval_C, eq_intCast, Int.cast_eq_zero] at hb
        exact hq (by rw [hc', hb, C_0])
      obtain ⟨i, hi⟩ := hd
      obtain ⟨q', hq', h1, h2⟩ := hY i hi b (congrFun hg i)
      exact ⟨q', Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq'⟩),
        h1, h2⟩
    · exact ⟨q, Finset.mem_insert_self _ _, hb, hg⟩

end SmoothWitnessReduction

theorem smooth_witness_reduction : SmoothWitnessReduction :=
  ⟨fun a => a * (a + 1).factorial, by fun_prop, fun _ q hq =>
    SmoothWitnessReduction.exists_finite_cover_by_regular_zeros (polynomialSize3 q + 1) q hq (Nat.lt_succ_of_le (Nat.le_add_right _ _))⟩

end ArithmeticCore.Vojta
