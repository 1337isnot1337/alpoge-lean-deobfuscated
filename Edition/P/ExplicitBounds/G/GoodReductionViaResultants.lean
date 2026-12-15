/- Reading edition
Uses resultants of a dehomogenized form and its derivative, bounded through Sylvester
determinants, to find a nonzero integer of controlled height outside whose prime divisors
the form stays squarefree modulo p.
-/

import P.ExplicitBounds.B.BinaryFormResultantHomogeneity

noncomputable section
namespace ArithBounds.RothTheorem2
open ArithmeticCore ArithmeticCore.WeightedFormValues
namespace SquarefreeHomogeneousForm
open Polynomial

theorem finSuccEquiv_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.finSuccEquiv S 1 (MvPolynomial.map φ f) =
      (MvPolynomial.finSuccEquiv R 1 f).map (MvPolynomial.map φ) := by
  ext i d
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map, MvPolynomial.coeff_map]

theorem squarefree_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {x : A}
    (hx : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have h1 : e.symm y * e.symm y ∣ x := by
    have := map_dvd e.symm hy
    simpa only [map_mul, RingEquiv.symm_apply_apply] using this
  have h2 := (hx _ h1).map e
  simpa using h2

theorem resultant_derivative_ne_zero_of_squarefree {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) (ha : evalBinaryPoly F 1 0 ≠ 0) :
    resultant (MvPolynomial.finSuccEquiv ℤ 1 F) (derivative (MvPolynomial.finSuccEquiv ℤ 1 F)) d
        (d - 1) ≠ 0 := by
  have hQ : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.map (Int.castRingHom ℚ) F) =
      (MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ)) :=
          finSuccEquiv_map _ F
  have hSquarefree : Squarefree
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))) := by
    rw [← hQ]; exact squarefree_ringEquiv (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv hsq
  have hlead :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d =
      MvPolynomial.C ((evalBinaryPoly F 1 0 : ℤ) : ℚ) := by
    rw [coeff_map, fin_succ_top_coeff_eq_constant hF, eval_one_zero_eq_top_coeff hF, MvPolynomial.map_C]
    rfl
  have hIndexWeightEq :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ))).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk
        => by rw [coeff_map, fin_succ_coeff_eq_zero_of_degree_lt hF hk, map_zero]
  have hCoeffEq : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff
      d ≠ 0 := by
    rw [hlead, Ne, map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
    exact_mod_cast ha
  have hMapEq :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ))).natDegree = d :=
    le_antisymm hIndexWeightEq (le_natDegree_of_ne_zero hCoeffEq)
  have hDerivEq : (derivative ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ)))).natDegree = d - 1 := by
    rw [nat_degree_derivative_eq_sub_one, hMapEq]
  intro h0
  apply resultant_ne_zero_of_no_common_prime (fun h => hCoeffEq (by rw [h, coeff_zero]))
    (squarefree_derivative_no_common_prime _ hSquarefree)
  have := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) h0
  rw [map_zero, ← resultant_map_map, ← derivative_map, ← hDerivEq, ← hMapEq] at this
  exact this

theorem intCast_ne_zero_of_not_dvd (p : ℕ) [Fact p.Prime] {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    Int.castRingHom (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) c ≠ 0 := by
  have : CharP (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)).injective p
  rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) p]
  exact hc

theorem squarefree_map_of_resultant_ne_zero {K : Type*} [Field K] (ψ : ℤ →+* K) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (hIndexWeightEq : ∀ k, d < k → P.coeff k = 0) (hlead : P.coeff d = MvPolynomial.C (evalBinaryPoly F 1 0))
    (ha : ψ (evalBinaryPoly F 1 0) ≠ 0) (hr : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) ≠ 0) :
    Squarefree (MvPolynomial.map ψ F) := by
  have hFinSucc : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map ψ F) = P.map (MvPolynomial.map ψ) := by
    rw [finSuccEquiv_map, hP]
  have hres : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) =
      resultant (P.map (MvPolynomial.map ψ)) (derivative (P.map (MvPolynomial.map ψ))) d
          (d - 1) := by
    rw [derivative_map, resultant_map_map]
  have hLeadCoeff : (P.map (MvPolynomial.map ψ)).coeff d = MvPolynomial.C (ψ (evalBinaryPoly F 1 0)) := by
    rw [coeff_map, hlead, MvPolynomial.map_C]
  have hDegLe : (P.map (MvPolynomial.map ψ)).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [coeff_map, hIndexWeightEq k hk, map_zero]
  generalize P.map (MvPolynomial.map ψ) = Q at hFinSucc hres hLeadCoeff hDegLe
  have hDerivDeg : (derivative Q).natDegree ≤ d - 1 :=
    (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right hDegLe 1)
  obtain ⟨A, B, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant Q (derivative Q) hDegLe hDerivDeg
    (Or.inl (by omega))
  have hr' : resultant Q (derivative Q) d (d - 1) ≠ 0 := hres ▸ hr
  intro x hx
  have hSqDvd : MvPolynomial.finSuccEquiv K 1 x * MvPolynomial.finSuccEquiv K 1 x ∣ Q := by
    have hx' := map_dvd (MvPolynomial.finSuccEquiv K 1) hx
    rw [map_mul] at hx'
    rw [← hFinSucc]
    exact hx'
  obtain ⟨h, hh⟩ := hSqDvd
  have h1 : MvPolynomial.finSuccEquiv K 1 x ∣ Q :=
      ⟨MvPolynomial.finSuccEquiv K 1 x * h, by rw [hh]; ring⟩
  have h2 : MvPolynomial.finSuccEquiv K 1 x ∣ derivative Q :=
    ⟨2 * derivative (MvPolynomial.finSuccEquiv K 1 x) * h + MvPolynomial.finSuccEquiv K 1 x
        * derivative h,
      by rw [hh, derivative_mul, derivative_mul]; ring⟩
  have h3 : MvPolynomial.finSuccEquiv K 1 x ∣ Polynomial.C
      (resultant Q (derivative Q) d (d - 1)) := by
    rw [← hAB]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have h4 : (MvPolynomial.finSuccEquiv K 1 x).natDegree = 0 := by
    have := natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.mpr hr')
    rwa [natDegree_C, Nat.le_zero] at this
  have h5 := eq_C_of_natDegree_eq_zero h4
  have hCoeffDvd : (MvPolynomial.finSuccEquiv K 1 x).coeff 0 ∣ MvPolynomial.C (ψ (evalBinaryPoly F 1 0)) := by
    rw [← hLeadCoeff]
    have hCDvd : Polynomial.C ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) ∣ Q :=
        by rw [← h5]; exact h1
    exact (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hCDvd d
  have h7 : IsUnit ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) :=
    isUnit_of_dvd_unit hCoeffDvd ((Ne.isUnit ha).map MvPolynomial.C)
  have hUnit : IsUnit (MvPolynomial.finSuccEquiv K 1 x) := by rw [h5]; exact h7.map Polynomial.C
  have hMapSymm := hUnit.map (MvPolynomial.finSuccEquiv K 1).symm
  simpa using hMapSymm

theorem resultant_eq_det_sylvester {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) :
    resultant f g m n = (sylvester f g m n).det := rfl

theorem resultant_eval_one_eq_single_coeff {R : Type*} [CommRing R] {D : ℤ} {P : (MvPolynomial (Fin 1) R)[X]}
    (hP : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - k)) (m n : ℕ) :
    ∃ m0, MvPolynomial.eval (fun _ => (1 : R)) (resultant P (derivative P) m n) =
        (resultant P (derivative P) m n).coeff m0 ∧
      ∀ m', (resultant P (derivative P) m n).coeff m' ≠ 0 → m' = m0 := by
  have hW := det_weighted_homogeneous_of_entries (sylvester P (derivative P) m n) (fun _ => (1 : ℤ)) _
    (sylvester_entry_weighted_homogeneous m n hP (derivative_coeff_weighted_homogeneous hP))
  rw [← resultant_eq_det_sylvester] at hW
  exact exists_unique_support_eval_one _ _ hW

theorem abs_coeff_le_coeffNorm (F : MvPolynomial (Fin 2) ℤ)
    (μ : Fin 2 →₀ ℕ) : |(F.coeff μ : ℝ)| ≤ binaryPolyCoeffL1Norm F := by
  by_cases h : μ ∈ F.support
  · exact Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun m _ => abs_nonneg _) h
  · rw [MvPolynomial.mem_support_iff, not_not] at h
    rw [h, Int.cast_zero, abs_zero]
    unfold binaryPolyCoeffL1Norm
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_sylvester_entry_le (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) (i j : Fin (m + n)) : |((sylvester f g m n i j : ℤ) : ℝ)| ≤
        B := by
  induction j using Fin.addCases <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;> split_ifs <;>
    first | exact hf _ | exact hg _ | simpa using hB

theorem abs_resultant_le (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) :
    |((resultant f g m n : ℤ) : ℝ)| ≤ ((m + n).factorial : ℝ) * B ^ (m + n) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := (Int.castRingHom ℝ).mapMatrix (sylvester f g m n)) (x := B)
    (fun i j => by simpa using abs_sylvester_entry_le f g m n hB hf hg i j)
  rw [← RingHom.map_det] at h
  simpa [resultant] using h

theorem log_mul_le_of_factorial_bound {d N : ℕ} {A bound10 L : ℝ} (hd : 1 ≤ d) (hN : N ≤ 2 * d) (hA1 : 1 ≤ A) (hALeL3 : A ≤ L)
    (hOneLe2 : 1 ≤ bound10) (hC : bound10 ≤ (N.factorial : ℝ) * ((d : ℝ) * L) ^ N) :
    Real.log (A * bound10) ≤ (2 * (d : ℝ)) ^ 3 * (1 + Real.log L) := by
  have hOneLeL : 1 ≤ L := hA1.trans hALeL3
  have hdOne3 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hNLe : (N : ℝ) ≤ 2 * d := by exact_mod_cast hN
  have hLogLNonneg : 0 ≤ Real.log L := Real.log_nonneg hOneLeL
  have hLogDLe : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogDNonneg : 0 ≤ Real.log d := Real.log_nonneg hdOne3
  have hfac : Real.log (N.factorial : ℝ) ≤ N * (2 * d) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · have hNPos : (0 : ℝ) < N := by exact_mod_cast hpos
      have h1 : (N.factorial : ℝ) ≤ (N  : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      have h2 : Real.log (N.factorial   : ℝ) ≤ N * Real.log N := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      have h3 : Real.log N ≤ 2 * d :=   (Real.log_le_sub_one_of_pos hNPos).trans (by linarith)
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hNPos.le)
  have hFactPos : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hLPos4 : (0 : ℝ) < L := by linarith
  have hDPos : (0 : ℝ) < d := by linarith
  have hLogGateBound : Real.log bound10 ≤ Real.log (N.factorial : ℝ) + N * (Real.log d + Real.log L) := by
    have := Real.log_le_log (by linarith) hC
    rw [Real.log_mul hFactPos.ne' (by positivity), Real.log_pow, Real.log_mul hDPos.ne' hLPos4.ne'] at this
    exact this
  have hLogALe : Real.log A ≤ Real.log L := Real.log_le_log (by linarith) hALeL3
  rw [Real.log_mul (by linarith : (0 : ℝ) < A).ne' (by linarith : (0 : ℝ) < bound10).ne']
  have e1 : (N : ℝ) * (Real.log d + Real.log L) ≤ 2 * d * (d + Real.log L) :=
    mul_le_mul hNLe (by linarith) (by positivity) (by positivity)
  have e2 : (N : ℝ) * (2 * d) ≤ 2 * d * (2 * d) := mul_le_mul_of_nonneg_right hNLe (by positivity)
  have hDLeSq : (d : ℝ) ≤ d ^ 2 := by nlinarith
  have hSqLeCube : (d : ℝ) ^ 2 ≤ d ^ 3 := by nlinarith
  have hLinLeCube : 2 * (d : ℝ) + 1 ≤ 8 * d ^ 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hLinLeCube hLogLNonneg]

theorem log_height_discriminant_le {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} {P : (MvPolynomial (Fin 1) ℤ)[X]}
    (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d) (hhom : F.IsHomogeneous d)
        (ha : evalBinaryPoly F 1 0 ≠ 0)
    (m0 : Fin 1 →₀ ℕ)
    (homogeneousEvaluation : MvPolynomial.eval (fun _ => (1 : ℤ)) (resultant P (derivative P) d (d - 1)) =
      (resultant P (derivative P) d (d - 1)).coeff m0)
    (hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0) :
    ArithmeticCore.integerLogHeight (evalBinaryPoly F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0) ≤
      (2 * (d : ℝ)) ^ 3 * (1 + Real.log (binaryPolyCoeffL1Norm F)) := by
  have hHomog6 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact fin_succ_coeff_weighted_homogeneous hhom k
  generalize hf : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)) = f
  have hcf : (resultant P (derivative P) d (d - 1)).coeff m0 = resultant f (derivative f) d
      (d - 1) := by
    rw [← homogeneousEvaluation, ← hf, derivative_map, resultant_map_map]
  generalize (resultant P (derivative P) d (d - 1)).coeff m0 = c at hcf hc
  have hLPos4 : 0 ≤ binaryPolyCoeffL1Norm F := by unfold binaryPolyCoeffL1Norm; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdOne3 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hfB : ∀ k, |((f.coeff k : ℤ) : ℝ)| ≤ binaryPolyCoeffL1Norm F := by
    intro k
    obtain ⟨m, hm, -⟩ := exists_unique_support_eval_one (P.coeff k) _ (hHomog6 k)
    rw [← hf, coeff_map, hm, ← hP, MvPolynomial.finSuccEquiv_coeff_coeff]
    exact abs_coeff_le_coeffNorm F _
  have hCoeffZero : ∀ k, d < k → f.coeff k = 0 := by
    intro k hk
    rw [← hf, coeff_map, ← hP, fin_succ_coeff_eq_zero_of_degree_lt hhom hk, map_zero]
  have hDerivBound : ∀ k, |(((derivative f).coeff k : ℤ) : ℝ)| ≤ d * binaryPolyCoeffL1Norm F := by
    intro k
    rw [coeff_derivative, Int.cast_mul, abs_mul]
    by_cases hk : k + 1 ≤ d
    · have hk' : |(((k : ℤ) + 1 : ℤ) : ℝ)| ≤ d := by
        push_cast
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk
      calc _ ≤ binaryPolyCoeffL1Norm F * d := mul_le_mul (hfB _) hk' (abs_nonneg _) hLPos4
        _ = d * binaryPolyCoeffL1Norm F := mul_comm _ _
    · rw [hCoeffZero (k + 1) (by omega), Int.cast_zero, abs_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hLPos4
  have hres := abs_resultant_le f (derivative f) d (d - 1) (mul_nonneg (Nat.cast_nonneg _) hLPos4)
    (fun k => (hfB k).trans (le_mul_of_one_le_left hLPos4 hdOne3)) hDerivBound
  rw [← hcf] at hres
  have hA1 : (1 : ℝ) ≤ |((evalBinaryPoly F 1 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have hALeL3 : |((evalBinaryPoly F 1 0 : ℤ) : ℝ)| ≤ binaryPolyCoeffL1Norm F := by rw [eval_one_zero_eq_top_coeff hhom]; exact abs_coeff_le_coeffNorm F _
  have hOneLe2 : (1 : ℝ) ≤ |((c : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  unfold ArithmeticCore.integerLogHeight
  rw [Int.cast_mul, abs_mul, max_eq_right (one_le_mul_of_one_le_of_one_le hA1 hOneLe2)]
  exact log_mul_le_of_factorial_bound hd (by omega) hA1 hALeL3 hOneLe2 hres

theorem squarefree_mod_p_of_not_dvd (p : ℕ) [Fact p.Prime] {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (hhom : F.IsHomogeneous d) (m0 : Fin 1 →₀ ℕ) (hpa : ¬ (p : ℤ) ∣ evalBinaryPoly F 1 0)
    (hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0) :
    Squarefree (MvPolynomial.map (Int.castRingHom (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) F) := by
  refine squarefree_map_of_resultant_ne_zero (K := AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (Int.castRingHom _) hP hd
    (fun k hk => by rw [← hP]; exact fin_succ_coeff_eq_zero_of_degree_lt hhom hk)
    (by rw [← hP, fin_succ_top_coeff_eq_constant hhom, eval_one_zero_eq_top_coeff hhom]) (intCast_ne_zero_of_not_dvd p hpa) ?_
  intro h
  apply intCast_ne_zero_of_not_dvd p hpc
  rw [← MvPolynomial.coeff_map, h]
  simp

end SquarefreeHomogeneousForm

open Polynomial SquarefreeHomogeneousForm in
theorem good_reduction_holds : goodReductionStatement := by
  intro d F hd hF ha
  obtain ⟨hhom, hsq⟩ := hF
  obtain ⟨P, hP⟩ : ∃ P, MvPolynomial.finSuccEquiv ℤ 1 F = P := ⟨_, rfl⟩
  have hHomog6 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact fin_succ_coeff_weighted_homogeneous hhom k
  have hr0 := SquarefreeHomogeneousForm.resultant_derivative_ne_zero_of_squarefree hhom hsq ha
  rw [hP] at hr0
  obtain ⟨m0, homogeneousEvaluation, huniq⟩ := resultant_eval_one_eq_single_coeff hHomog6 d (d - 1)
  have hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hr0
    rw [← huniq m hm]
    exact hm
  refine ⟨evalBinaryPoly F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0, mul_ne_zero ha hc,
    log_height_discriminant_le hP hd hhom ha m0 homogeneousEvaluation hc, ?_⟩
  intro p _ hNotDvd
  have hpa : ¬ (p : ℤ) ∣ evalBinaryPoly F 1 0 := fun h => hNotDvd (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0 :=
    fun h => hNotDvd (dvd_mul_of_dvd_right h _)
  exact ⟨hpa, squarefree_mod_p_of_not_dvd p hP hd hhom m0 hpa hpc⟩

end ArithBounds.RothTheorem2

end
