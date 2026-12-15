/- Reading edition
Uses Vandermonde matrices to factor the characteristic polynomial of a power basis
multiplication matrix over evaluations at the ℓth roots of a nonzero complex ℓth power.
-/

module
public import P.Consequences.Q.QSeriesSectionsAndFrickeScalingPart2

@[expose] public section
namespace ArithmeticResults

private theorem vandermonde_mul_shift_eq_diagonal_mul {R : Type*} [CommRing R] {l : ℕ} (hl : 0 < l)
    (v : Fin l → R) (t : R) (hWitness : ∀ j, v j ^ l = t) :
    Matrix.vandermonde v * twistedShiftMatrix l t = Matrix.diagonal v * Matrix.vandermonde v := by
  ext j i
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply, ← pow_succ']
  simp only [Matrix.vandermonde_apply, twistedShiftMatrix, Matrix.of_apply]
  by_cases h : (i : ℕ) + 1 < l
  · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩]
    · simp
    · intro s _ hs
      have h1 : (s : ℕ) ≠ i + 1 := fun e => hs (Fin.ext e)
      have h2 : (i : ℕ) + 1 ≠ l := by omega
      simp [h1, h2]
    · simp
  · have hIL : (i : ℕ) + 1 = l := by omega
    rw [Finset.sum_eq_single ⟨0, hl⟩]
    · simp [hIL, hWitness, hl.ne]
    · intro s _ hs
      have h1 : (s : ℕ) ≠ 0 := fun e =>   hs (Fin.ext e)
      have h2 : (s : ℕ) ≠ i + 1 := by     omega
      simp [h1, h2]
    · simp

private theorem vandermonde_mul_shift_pow {R : Type*} [CommRing R] {l : ℕ} (hl : 0 < l)
    (v : Fin l → R) (t : R) (hWitness : ∀ j, v j ^ l = t) (n : ℕ) :
    Matrix.vandermonde v * twistedShiftMatrix l t ^ n = Matrix.diagonal v ^ n * Matrix.vandermonde v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, vandermonde_mul_shift_eq_diagonal_mul hl v t hWitness, ← mul_assoc,
      ← pow_succ]

theorem prod_linear_eq_power_basis_charpoly {R : Type*} [CommRing R] [Algebra ℂ R] {l : ℕ}
    (hl : 0 < l) {x : ℂ} (hx : x ≠ 0) (g : Fin l → R) :
    ∏ j : Fin l, (Polynomial.X - Polynomial.C (∑ r : Fin l,
      (Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / l) * x) ^ (r : ℕ) • g r)) =
    (twistedCirculantMatrix l (algebraMap ℂ R (x ^ l)) g).charpoly := by
  classical
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / l) with hExpDef
  have hω : IsPrimitiveRoot ω l := Complex.isPrimitiveRoot_exp l hl.ne'
  set y : Fin l → ℂ := fun j => Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / l) * x with hy
  have hYPow3 : ∀ j : Fin l, y j = ω ^ (j : ℕ) * x := by
    intro j
    simp only [hy, hExpDef, ← Complex.exp_nat_mul]
    congr 2
    ring
  have general_type_specialization_of_inputs : ∀ j, y j ^ l = x ^ l := by
    intro j
    rw [hYPow3, mul_pow, ← pow_mul, mul_comm (j : ℕ) l, pow_mul, hω.pow_eq_one, one_pow, one_mul]
  have hinj : Function.Injective y := by
    intro i j h
    rw [hYPow3, hYPow3] at h
    exact Fin.ext (hω.pow_inj i.isLt j.isLt (mul_right_cancel₀ hx h))
  set v : Fin l → R := fun j => algebraMap ℂ R (y j) with hvDef
  have hWitness : ∀ j, v j ^ l = algebraMap ℂ R (x ^ l) := by
    intro j
    simp only [hvDef, ← map_pow, general_type_specialization_of_inputs]
  have hW : Matrix.vandermonde v = (algebraMap ℂ R).mapMatrix (Matrix.vandermonde y) := by
    ext i j
    simp [hvDef, Matrix.vandermonde_apply, map_pow]
  have hDetAux4 : IsUnit (Matrix.vandermonde v).det := by
    rw [hW, ← RingHom.map_det]
    exact (Ne.isUnit (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)).map _
  set d : Fin l → R := fun j => ∑ r : Fin l, y j ^ (r : ℕ) • g r with hd
  have hD : Matrix.vandermonde v * twistedCirculantMatrix l (algebraMap ℂ R (x ^ l)) g =
      Matrix.diagonal d * Matrix.vandermonde v := by
    rw [twistedCirculantMatrix, Finset.mul_sum]
    simp_rw [Matrix.mul_smul, vandermonde_mul_shift_pow hl v _ hWitness, Matrix.diagonal_pow,
      ← Matrix.smul_mul]
    rw [← Finset.sum_mul]
    congr 1
    ext i k
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst h
      simp [hd, hvDef, Algebra.smul_def, map_pow, mul_comm]
    · simp
  have hN : twistedCirculantMatrix l (algebraMap ℂ R (x ^ l)) g =
      (Matrix.vandermonde v)⁻¹ * Matrix.diagonal d * Matrix.vandermonde v := by
    calc twistedCirculantMatrix l (algebraMap ℂ R (x ^ l)) g
        = (Matrix.vandermonde v)⁻¹ * Matrix.vandermonde v *
            twistedCirculantMatrix l (algebraMap ℂ R (x ^ l)) g := by
          rw [Matrix.nonsing_inv_mul _ hDetAux4, one_mul]
      _ = (Matrix.vandermonde v)⁻¹ * Matrix.diagonal d * Matrix.vandermonde v := by
          rw [mul_assoc, hD, ← mul_assoc]
  have hconj := Matrix.charpoly_units_conj' ((Matrix.isUnit_iff_isUnit_det _).mpr hDetAux4).unit
    (Matrix.diagonal d)
  rw [IsUnit.unit_spec] at hconj
  rw [hN, hconj, Matrix.charpoly_diagonal]

end ArithmeticResults
