/- Reading edition
Uses coprimality and the positivity of the degree parameter to establish a nonvanishing
condition for every iterate at a field element.
-/

module

public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions
public import P.Consequences.I.IterateFormsEvaluationProof

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open MvPolynomial ProjectiveDynamics SquarefreeHomogeneousForm

theorem iterate_nonvanishing_of_pos_degree : DehomogenizedTargetNonzero := by
  intro F _ d f β i hd h
  have hpos : d ^ i ≠ 0 := pow_ne_zero _ (by omega)
  have hc := isCoprime_preimage_denominator f β i
  rw [h, isCoprime_zero_left] at hc
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hc
  have hA : dehomogenize4 (f.iterateForms i 0) = Polynomial.C β * dehomogenize4 (f.iterateForms i 1) := by
    rw [← sub_eq_zero, ← h]
    simp [dehomogenize4, preimageForm, Polynomial.C_eq_algebraMap]
  have h1 : eval ![1, 0] (f.iterateForms i 1) = 0 := by
    rw [← coeff_dehomogenize_one_eq_eval (iterate_forms_isHomogeneous f i 1), ← hr,
      Polynomial.coeff_C_of_ne_zero hpos]
  have h0 : eval ![1, 0] (f.iterateForms i 0) = 0 := by
    rw [← coeff_dehomogenize_one_eq_eval (iterate_forms_isHomogeneous f i 0), hA, ← hr,
      ← Polynomial.C_mul, Polynomial.coeff_C_of_ne_zero hpos]
  have hx : (![1, 0] : Fin 2 → F) ≠ 0 := fun h => by simpa using congrFun h 0
  apply f.iterate_apply_ne_zero hx i
  rw [iterate_forms_evaluation]
  funext e
  fin_cases e <;> simp [h0, h1]

end ArithmeticResults.HomogeneousMap
