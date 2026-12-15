/- Reading edition
Uses implicit differentiation, polynomial degree bounds and a formal lifting step to force
exact vanishing from sufficiently high contact at 0 or 1728.
-/

module
public import P.Consequences.B.BivariateResultantsAndVanishingBounds
public import P.Consequences.S.SchwarzianLiftPrecisionAtEllipticValues

@[expose] public section

namespace ArithmeticResults

open PowerSeries ArithmeticResults.BivariateElimination

variable {K : Type} [Field K]

private noncomputable def shiftedSeriesEval (j₀ : K) (ψ : K⟦X⟧) : MvPolynomial (Fin 2) K →ₐ[K] K⟦X⟧ :=
  MvPolynomial.aeval ![C j₀ + X, C j₀ + ψ]

private theorem shifted_series_eval_x (j₀ : K) (ψ : K⟦X⟧) :
    shiftedSeriesEval j₀ ψ (MvPolynomial.X 0) = C j₀ + X := by
  simp [shiftedSeriesEval]

private theorem shifted_series_eval_y (j₀ : K) (ψ : K⟦X⟧) :
    shiftedSeriesEval j₀ ψ (MvPolynomial.X 1) = C j₀ + ψ := by
  simp [shiftedSeriesEval]

private theorem derivative_shifted_series_eval (j₀ : K) (ψ : K⟦X⟧) (P : MvPolynomial (Fin 2) K) :
    derivative (shiftedSeriesEval j₀ ψ P) = shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 0 P) +
      shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 P) * derivative ψ := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · simp only [map_add, hp, hq]; ring
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp [Derivation.leibniz, MvPolynomial.pderiv_X, shifted_series_eval_x, hp]; ring
    · simp [Derivation.leibniz, MvPolynomial.pderiv_X, shifted_series_eval_y, hp]; ring

private theorem shifted_series_eval_congr_mod_pow (j₀ : K) {ψ χ : K⟦X⟧} {N : ℕ} (h : (X : K⟦X⟧) ^ N ∣ ψ - χ)
    (P : MvPolynomial (Fin 2) K) : (X : K⟦X⟧) ^ N ∣ shiftedSeriesEval j₀ ψ P - shiftedSeriesEval j₀ χ P := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [map_mul, shifted_series_eval_x]
      rw [← sub_mul]; exact dvd_mul_of_dvd_left hp _
    · simp only [map_mul, shifted_series_eval_y]
      have : shiftedSeriesEval j₀ ψ p * (C j₀ + ψ) - shiftedSeriesEval j₀ χ p * (C j₀ + χ) =
          (shiftedSeriesEval j₀ ψ p - shiftedSeriesEval j₀ χ p) * (C j₀ + ψ) + shiftedSeriesEval j₀ χ p * (ψ - χ) := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right h _)

private theorem sq_dvd_shifted_eval_remainder (j₀ : K) (ψ t : K⟦X⟧) (P : MvPolynomial (Fin 2) K) :
    t ^ 2 ∣ shiftedSeriesEval j₀ (ψ + t) P - shiftedSeriesEval j₀ ψ P - shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 P) * t := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · have : shiftedSeriesEval j₀ (ψ + t) (p + q) - shiftedSeriesEval j₀ ψ (p + q) -
        shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 (p + q)) * t =
        (shiftedSeriesEval j₀ (ψ + t) p - shiftedSeriesEval j₀ ψ p - shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 p) * t) +
        (shiftedSeriesEval j₀ (ψ + t) q - shiftedSeriesEval j₀ ψ q - shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 q) * t) := by
      simp only [map_add]; ring
    rw [this]; exact dvd_add hp hq
  · obtain ⟨r, hr⟩ := hp
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · refine ⟨r * (C j₀ + X), ?_⟩
      simp only [map_mul, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, shifted_series_eval_x,
        smul_eq_mul]
      simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
        Pi.single_eq_of_ne, map_zero, mul_zero, zero_add]
      linear_combination (C j₀ + X) * hr
    · refine ⟨shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 p) + r * (C j₀ + ψ + t), ?_⟩
      simp only [map_mul, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, shifted_series_eval_y,
        smul_eq_mul, Pi.single_eq_same, mul_one]
      linear_combination (C j₀ + ψ + t) * hr

private noncomputable def implicitDerivativeStep (A P : MvPolynomial (Fin 2) K) (m : ℕ) :
    MvPolynomial (Fin 2) K :=
  MvPolynomial.pderiv 1 A * (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 P -
      MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 P) -
    (m : MvPolynomial (Fin 2) K) * P * (MvPolynomial.pderiv 1 A *
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A) -
      MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))

private noncomputable def firstDerivativeNumerator (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  -MvPolynomial.pderiv 0 A

private noncomputable def secondDerivativeNumerator (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  implicitDerivativeStep A (firstDerivativeNumerator A) 1

private noncomputable def thirdDerivativeNumerator (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  implicitDerivativeStep A (secondDerivativeNumerator A) 3

private noncomputable def schwarzianPolynomial (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  let x : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  let a := MvPolynomial.pderiv 1 A
  (2 * firstDerivativeNumerator A * thirdDerivativeNumerator A - 3 * secondDerivativeNumerator A ^ 2) *
      (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
    firstDerivativeNumerator A ^ 4 * a ^ 2 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
    firstDerivativeNumerator A ^ 2 * a ^ 4 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

private theorem pow_pred_dvd_derivative {f : K⟦X⟧} {n : ℕ} (h : (X : K⟦X⟧) ^ n ∣ f) :
    (X : K⟦X⟧) ^ (n - 1) ∣ derivative f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro m hm
  rw [coeff_derivative, h (m + 1) (by omega), zero_mul]

private theorem implicit_derivative_error_identity (A P : MvPolynomial (Fin 2) K) (j₀ : K) (ψ d : K⟦X⟧) (m : ℕ) :
    shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 3) * derivative d -
        shiftedSeriesEval j₀ ψ (implicitDerivativeStep A P (m + 1)) =
      shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 A) ^ 2 *
          derivative (shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - shiftedSeriesEval j₀ ψ P) +
        shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 A) * shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 P) *
          derivative (shiftedSeriesEval j₀ ψ A) -
        (m + 1) * (shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 A) *
            shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A)) -
          shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 0 A) *
            shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))) *
          (shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - shiftedSeriesEval j₀ ψ P) -
        (m + 1) * shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A)) *
          derivative (shiftedSeriesEval j₀ ψ A) *
          (shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - shiftedSeriesEval j₀ ψ P +
            shiftedSeriesEval j₀ ψ P) := by
  rw [map_sub, Derivation.leibniz, derivative_pow, derivative_shifted_series_eval j₀ ψ P,
    derivative_shifted_series_eval j₀ ψ A, derivative_shifted_series_eval j₀ ψ (MvPolynomial.pderiv 1 A)]
  simp only [implicitDerivativeStep, map_sub, map_mul, map_natCast, smul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

private theorem schwarzian_congr_mod_pow (A : MvPolynomial (Fin 2) K) (j₀ : K) (ψ : K⟦X⟧) {M : ℕ}
    (hM : (X : K⟦X⟧) ^ M ∣ shiftedSeriesEval j₀ ψ A) :
    (X : K⟦X⟧) ^ (M - 3) ∣ shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 A) ^ 6 * schwarzianResidual j₀ ψ -
      shiftedSeriesEval j₀ ψ (schwarzianPolynomial A) := by
  set a := shiftedSeriesEval j₀ ψ (MvPolynomial.pderiv 1 A) with ha
  set p1 := shiftedSeriesEval j₀ ψ (firstDerivativeNumerator A) with hp1
  set p2 := shiftedSeriesEval j₀ ψ (secondDerivativeNumerator A) with hp2
  set shiftedEval := shiftedSeriesEval j₀ ψ (thirdDerivativeNumerator A) with hp3
  have hE : (X : K⟦X⟧) ^ (M - 1) ∣ derivative (shiftedSeriesEval j₀ ψ A) := pow_pred_dvd_derivative hM
  have he1 : a ^ (0 + 1) * derivative ψ - p1 = derivative (shiftedSeriesEval j₀ ψ A) := by
    rw [derivative_shifted_series_eval, hp1, firstDerivativeNumerator, map_neg, ha]; ring
  have h1 : (X : K⟦X⟧) ^ (M - 1) ∣ a ^ (0 + 1) * derivative ψ - p1 := he1 ▸ hE
  have h2 : (X : K⟦X⟧) ^ (M - 2) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 := by
    have hs := implicit_derivative_error_identity A (firstDerivativeNumerator A) j₀ ψ (derivative ψ) 0
    rw [← ha, ← hp1] at hs
    rw [hp2, secondDerivativeNumerator, show (2 + 1 : ℕ) = 0 + 3 from rfl, hs]
    have hd := pow_pred_dvd_derivative h1
    have hDerivDvd : (X : K⟦X⟧) ^ (M - 2) ∣ derivative (shiftedSeriesEval j₀ ψ A) :=
      (pow_dvd_pow _ (by omega)).trans hE
    have hDvdFirstDiff : (X : K⟦X⟧) ^ (M - 2) ∣ a ^ (0 + 1) * derivative ψ - p1 :=
      (pow_dvd_pow _ (by omega)).trans h1
    have hd' : (X : K⟦X⟧) ^ (M - 2) ∣ derivative (a ^ (0 + 1) * derivative ψ - p1) :=
      (pow_dvd_pow _ (by omega)).trans hd
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right hDerivDvd _))
      (dvd_mul_of_dvd_right hDvdFirstDiff _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hDerivDvd _) _)
  have h3 : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (4 + 1) * derivative (derivative (derivative ψ)) - shiftedEval := by
    have hs := implicit_derivative_error_identity A (secondDerivativeNumerator A) j₀ ψ (derivative (derivative ψ)) 2
    rw [← ha, ← hp2] at hs
    rw [hp3, thirdDerivativeNumerator, show (4 + 1 : ℕ) = 2 + 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl, hs]
    have hd := pow_pred_dvd_derivative h2
    have hDerivDvd : (X : K⟦X⟧) ^ (M - 3) ∣ derivative (shiftedSeriesEval j₀ ψ A) :=
      (pow_dvd_pow _ (by omega)).trans hE
    have h2' : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 :=
      (pow_dvd_pow _ (by omega)).trans h2
    have hd' : (X : K⟦X⟧) ^ (M - 3) ∣
        derivative (a ^ (2 + 1) * derivative (derivative ψ) - p2) :=
      (pow_dvd_pow _ (by omega)).trans hd
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right hDerivDvd _))
      (dvd_mul_of_dvd_right h2' _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hDerivDvd _) _)
  have hDvdSharper : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (0 + 1) * derivative ψ - p1 :=
    (pow_dvd_pow _ (by omega)).trans h1
  have hDvdSecondDiff : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 :=
    (pow_dvd_pow _ (by omega)).trans h2
  set e1 := a ^ (0 + 1) * derivative ψ - p1 with hFirstRewrite
  set e2 := a ^ (2 + 1) * derivative (derivative ψ) - p2 with hSecondRewrite
  set thirdRemainder := a ^ (4 + 1) * derivative (derivative (derivative ψ)) - shiftedEval with hThirdRewrite
  have hx : shiftedSeriesEval j₀ ψ (MvPolynomial.X 0) = C j₀ + X := by simp [shiftedSeriesEval]
  have hy : shiftedSeriesEval j₀ ψ (MvPolynomial.X 1) = C j₀ + ψ := by simp [shiftedSeriesEval]
  set x := C j₀ + (X : K⟦X⟧) with hxd
  set y := C j₀ + ψ with hyStep
  have key : a ^ 6 * schwarzianResidual j₀ ψ - shiftedSeriesEval j₀ ψ (schwarzianPolynomial A) =
      e1 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * (2 * shiftedEval + 2 * thirdRemainder) +
          (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) * a ^ 2 *
            (4 * p1 ^ 3 + 6 * p1 ^ 2 * e1 + 4 * p1 * e1 ^ 2 + e1 ^ 3) -
          (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) * a ^ 4 * (2 * p1 + e1)) +
        e2 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * (-3) * (2 * p2 + e2)) +
        thirdRemainder * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * 2 * p1) := by
    simp only [schwarzianPolynomial, schwarzianResidual, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy,
      ← ha, ← hp1, ← hp2, ← hp3, hFirstRewrite, hSecondRewrite, hThirdRewrite]
    ring
  rw [key]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left hDvdSharper _) (dvd_mul_of_dvd_left hDvdSecondDiff _))
    (dvd_mul_of_dvd_left h3 _)

private theorem degree_of_numeral_eq_zero (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : MvPolynomial (Fin 2) K).degreeOf i = 0 := by
  rw [← map_ofNat (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) n]
  exact MvPolynomial.degreeOf_C _ _

private theorem degree_of_nat_cast_eq_zero (i : Fin 2) (n : ℕ) :
    (n : MvPolynomial (Fin 2) K).degreeOf i = 0 := by
  rw [← map_natCast (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) n]
  exact MvPolynomial.degreeOf_C _ _

private theorem degree_of_variable_le (i k : Fin 2) :
    (MvPolynomial.X k : MvPolynomial (Fin 2) K).degreeOf i ≤ if i = k then 1 else 0 := by
  rw [MvPolynomial.degreeOf_X]

private theorem degree_of_singular_quartic_le (i k : Fin 2) :
    ((MvPolynomial.X k : MvPolynomial (Fin 2) K) ^ 2 * (MvPolynomial.X k - 1728) ^ 2).degreeOf i ≤
      if i = k then 4 else 0 := by
  have h1 := degree_of_variable_le (K := K) i k
  have h2 : ((MvPolynomial.X k : MvPolynomial (Fin 2) K) - 1728).degreeOf i ≤
      if i = k then 1 else 0 :=
    (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le h1 (by rw [degree_of_numeral_eq_zero]; omega))
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have h3 := (MvPolynomial.degreeOf_pow_le i (MvPolynomial.X k : MvPolynomial (Fin 2) K) 2).trans
    (Nat.mul_le_mul_left 2 h1)
  have h4 := (MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 h2)
  split_ifs at h3 h4 ⊢ <;> omega

private theorem degree_of_schwarzian_quadratic_le (i k : Fin 2) :
    ((MvPolynomial.X k : MvPolynomial (Fin 2) K) ^ 2 - 1968 * MvPolynomial.X k +
      2654208).degreeOf i ≤ if i = k then 2 else 0 := by
  have h1 := degree_of_variable_le (K := K) i k
  have h3 := (MvPolynomial.degreeOf_pow_le i (MvPolynomial.X k : MvPolynomial (Fin 2) K) 2).trans
    (Nat.mul_le_mul_left 2 h1)
  have h4 := (MvPolynomial.degreeOf_mul_le i (1968 : MvPolynomial (Fin 2) K)
    (MvPolynomial.X k)).trans (Nat.add_le_add_left h1 _)
  rw [degree_of_numeral_eq_zero] at h4
  refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ (by rw [degree_of_numeral_eq_zero]; omega))
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_) <;>
    split_ifs at h3 h4 ⊢ <;> omega

private theorem degree_of_implicit_step_le {A P : MvPolynomial (Fin 2) K} {δ d : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ δ) (i : Fin 2) (hP : P.degreeOf i ≤ d) (m : ℕ) :
    (implicitDerivativeStep A P m).degreeOf i ≤ 2 * δ + d := by
  have ha := (degreeOf_pderiv_le i 1 A).trans (hA i)
  have hx := (degreeOf_pderiv_le i 0 A).trans (hA i)
  have hax := ((degreeOf_pderiv_le i 0 _).trans (degreeOf_pderiv_le i 1 A)).trans (hA i)
  have hay := ((degreeOf_pderiv_le i 1 _).trans (degreeOf_pderiv_le i 1 A)).trans (hA i)
  have hpx := (degreeOf_pderiv_le i 0 P).trans hP
  have hpy := (degreeOf_pderiv_le i 1 P).trans hP
  unfold implicitDerivativeStep
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have := (MvPolynomial.degreeOf_sub_le i (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 P)
      (MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 P)).trans
      (max_le ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hpx))
        ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add hx hpy)))
    omega
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have h1 := (MvPolynomial.degreeOf_mul_le i (m : MvPolynomial (Fin 2) K) P).trans
      (Nat.add_le_add_right (le_of_eq (degree_of_nat_cast_eq_zero i m)) _)
    have h2 := (MvPolynomial.degreeOf_sub_le i
      (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A))
      (MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))).trans
      (max_le ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hax))
        ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add hx hay)))
    omega

private theorem degree_of_schwarzian_polynomial_le {A : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ δ) (i : Fin 2) : (schwarzianPolynomial A).degreeOf i ≤ 6 * δ + 4 := by
  have ha := (degreeOf_pderiv_le i 1 A).trans (hA i)
  have h1 : (firstDerivativeNumerator A).degreeOf i ≤ δ := by
    unfold firstDerivativeNumerator
    rw [MvPolynomial.degreeOf_neg]
    exact (degreeOf_pderiv_le i 0 A).trans (hA i)
  have h2 : (secondDerivativeNumerator A).degreeOf i ≤ 2 * δ + δ := degree_of_implicit_step_le hA i h1 1
  have h3 : (thirdDerivativeNumerator A).degreeOf i ≤ 2 * δ + (2 * δ + δ) := degree_of_implicit_step_le hA i h2 3
  have qx := degree_of_singular_quartic_le (K := K) i 0
  have hDegreeIndexOne := degree_of_singular_quartic_le (K := K) i 1
  have hDegreeZero := degree_of_schwarzian_quadratic_le (K := K) i 0
  have hDegreeOne := degree_of_schwarzian_quadratic_le (K := K) i 1
  have hxy : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  unfold schwarzianPolynomial
  simp only
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have u1 : (2 * firstDerivativeNumerator A * thirdDerivativeNumerator A).degreeOf i ≤ 6 * δ := by
        have := (MvPolynomial.degreeOf_mul_le i (2 * firstDerivativeNumerator A) (thirdDerivativeNumerator A)).trans
          (Nat.add_le_add ((MvPolynomial.degreeOf_mul_le i 2 (firstDerivativeNumerator A)).trans
            (Nat.add_le_add (le_of_eq (degree_of_numeral_eq_zero i 2)) h1)) h3)
        omega
      have hDegreeOfSq : (3 * secondDerivativeNumerator A ^ 2).degreeOf i ≤ 6 * δ := by
        have := (MvPolynomial.degreeOf_mul_le i 3 (secondDerivativeNumerator A ^ 2)).trans
          (Nat.add_le_add (le_of_eq (degree_of_numeral_eq_zero i 3))
            ((MvPolynomial.degreeOf_pow_le i (secondDerivativeNumerator A) 2).trans (Nat.mul_le_mul_left 2 h2)))
        omega
      have t1 := (MvPolynomial.degreeOf_sub_le i (2 * firstDerivativeNumerator A * thirdDerivativeNumerator A)
        (3 * secondDerivativeNumerator A ^ 2)).trans (max_le u1 hDegreeOfSq)
      have t2 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add qx hDegreeIndexOne)
      rcases hxy with rfl | rfl <;> simp at t2 <;> omega
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have t1 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
        ((MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
          ((MvPolynomial.degreeOf_pow_le i _ 4).trans (Nat.mul_le_mul_left 4 h1))
          ((MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 ha)))) hDegreeOne)
      rcases hxy with rfl | rfl <;> simp at t1 qx <;> omega
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have t1 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
      ((MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
        ((MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 h1))
        ((MvPolynomial.degreeOf_pow_le i _ 4).trans (Nat.mul_le_mul_left 4 ha)))) hDegreeZero)
    rcases hxy with rfl | rfl <;> simp at t1 hDegreeIndexOne <;> omega

private theorem exists_improved_series_approximation (j₀ : K) (φ : K⟦X⟧) (A : MvPolynomial (Fin 2) K) {M k : ℕ}
    (hM : (X : K⟦X⟧) ^ M ∣ shiftedSeriesEval j₀ φ A) (hk : k ≤ M) {w : K⟦X⟧} (hw : IsUnit w)
    (ha : shiftedSeriesEval j₀ φ (MvPolynomial.pderiv 1 A) = X ^ k * w) :
    ∃ ψ : K⟦X⟧, (X : K⟦X⟧) ^ (M - k) ∣ ψ - φ ∧ (X : K⟦X⟧) ^ (2 * (M - k)) ∣ shiftedSeriesEval j₀ ψ A := by
  obtain ⟨e, he⟩ := hM
  obtain ⟨v, rfl⟩ := hw
  obtain ⟨r, hr⟩ := sq_dvd_shifted_eval_remainder j₀ φ (-(X ^ (M - k) * e * (↑(v⁻¹) : K⟦X⟧))) A
  refine ⟨φ + -(X ^ (M - k) * e * (↑(v⁻¹) : K⟦X⟧)), ⟨-(e * (↑(v⁻¹) : K⟦X⟧)), by ring⟩,
    ⟨(e * (↑(v⁻¹) : K⟦X⟧)) ^ 2 * r, ?_⟩⟩
  have hPowSplit : (X : K⟦X⟧) ^ M = X ^ k * X ^ (M - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have hUnitMulInv : (↑v : K⟦X⟧) * (↑(v⁻¹) : K⟦X⟧) = 1 := Units.mul_inv v
  rw [he, ha, hPowSplit] at hr
  have h2 : (X : K⟦X⟧) ^ (2 * (M - k)) = (X ^ (M - k)) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [h2]
  linear_combination hr - X ^ k * X ^ (M - k) * e * hUnitMulInv

theorem high_contact_implies_vanishing : AdaptedLiftContactOrderCriterion := by
  intro K _ _ j₀ u φ A δ hjZero hu hφ hA hMonicRelation hdvd
  change (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1) ∣ shiftedSeriesEval (j₀ : K) φ A at hdvd
  change shiftedSeriesEval (j₀ : K) φ A = 0
  have hPhiAux := schwarzian_residual_of_adapted_lift hφ
  have hEvalPoly : ∀ (ψ : K⟦X⟧) (R : Polynomial K), shiftedSeriesEval (j₀ : K) ψ
      (Polynomial.aeval (MvPolynomial.X 0) R) = Polynomial.aeval (C (j₀ : K) + X) R := by
    intro ψ R
    rw [← Polynomial.aeval_algHom_apply]
    simp [shiftedSeriesEval]
  have helim : ∀ {B : MvPolynomial (Fin 2) K} {b N : ℕ}, 0 < A.degreeOf 1 → ¬ A ∣ B →
      (∀ i, B.degreeOf i ≤ b) → (X : K⟦X⟧) ^ N ∣ shiftedSeriesEval (j₀ : K) φ A →
      (X : K⟦X⟧) ^ N ∣ shiftedSeriesEval (j₀ : K) φ B → N ≤ 2 * δ * b := by
    intro B b N hpos hAB hb hBDegree hNB
    obtain ⟨R, hRBound, hRAux, U, V, hUV⟩ := exists_nonzero_eliminant_degree_le hA hpos hAB hMonicRelation hb
    have hN : (X : K⟦X⟧) ^ N ∣ Polynomial.aeval (C (j₀ : K) + X) R := by
      rw [← hEvalPoly φ R, hUV, map_add, map_mul, map_mul]
      exact dvd_add (dvd_mul_of_dvd_right hBDegree _) (dvd_mul_of_dvd_right hNB _)
    exact (pow_dvd_shift_le_natDegree _ hRBound hN).trans hRAux
  by_cases h1 : A.degreeOf 1 = 0
  · exfalso
    obtain ⟨R, hRSpec, rfl⟩ := exists_univariate_of_degreeOf_y_zero h1
    have hR : R ≠ 0 := by
      rintro rfl
      simp at hA
    rw [hEvalPoly] at hdvd
    have := pow_dvd_shift_le_natDegree _ hR hdvd
    have := hMonicRelation 0
    nlinarith
  have hpos : 0 < A.degreeOf 1 := Nat.pos_of_ne_zero h1
  have hδ : 1 ≤ δ := hpos.trans_le (hMonicRelation 1)
  have hNotDvdPderiv : ¬ (X : K⟦X⟧) ^ (2 * δ * δ + 1) ∣
      shiftedSeriesEval (j₀ : K) φ (MvPolynomial.pderiv 1 A) := by
    intro h
    have := helim hpos (irreducible_not_dvd_pderiv_y hA hpos)
      (fun i => (degreeOf_pderiv_le i 1 A).trans (hMonicRelation i))
      ((pow_dvd_pow _ (by nlinarith)).trans hdvd) h
    omega
  obtain ⟨k, hk, w, hw, ha⟩ := exists_pow_mul_unit_of_not_dvd hNotDvdPderiv
  by_cases hB : A ∣ schwarzianPolynomial A
  · have step : ∀ M, 60 * δ ^ 2 + 1 ≤ M → (X : K⟦X⟧) ^ M ∣ shiftedSeriesEval (j₀ : K) φ A →
        (X : K⟦X⟧) ^ (M + 1) ∣ shiftedSeriesEval (j₀ : K) φ A := by
      intro M hM hMLarge
      have hLinearLeM : 8 * k + 5 ≤ M := by nlinarith
      obtain ⟨ψ, hψφ, hPsiProp⟩ := exists_improved_series_approximation (j₀ : K) φ A hMLarge (by omega) hw ha
      obtain ⟨w', hw', ha'⟩ : ∃ w' : K⟦X⟧, IsUnit w' ∧
          shiftedSeriesEval (j₀ : K) ψ (MvPolynomial.pderiv 1 A) = X ^ k * w' := by
        obtain ⟨r, hr⟩ := shifted_series_eval_congr_mod_pow (j₀ : K) hψφ (MvPolynomial.pderiv 1 A)
        refine ⟨w + X ^ (M - k - k) * r, ?_, ?_⟩
        · rw [PowerSeries.isUnit_iff_constantCoeff] at hw ⊢
          have : M - k - k ≠ 0 := by omega
          simpa [map_add, map_mul, map_pow, constantCoeff_X, zero_pow this] using hw
        · have e : (X : K⟦X⟧) ^ (M - k) = X ^ k * X ^ (M - k - k) := by
            rw [← pow_add]; congr 1; omega
          rw [e] at hr
          linear_combination hr + ha
      have happ := schwarzian_congr_mod_pow A (j₀ : K) ψ hPsiProp
      obtain ⟨hBDvd, hBAux⟩ := hB
      have hPowDvdSchwarzian : (X : K⟦X⟧) ^ (2 * (M - k)) ∣ shiftedSeriesEval (j₀ : K) ψ (schwarzianPolynomial A) := by
        rw [hBAux, map_mul]
        exact dvd_mul_of_dvd_left hPsiProp _
      have hDvdResidual : (X : K⟦X⟧) ^ (2 * (M - k) - 3) ∣ (X ^ k * w') ^ 6 * schwarzianResidual (j₀ : K) ψ := by
        rw [← ha']
        have := dvd_add happ ((pow_dvd_pow X (Nat.sub_le _ 3)).trans hPowDvdSchwarzian)
        simpa using this
      have hPowDvdSeries : (X : K⟦X⟧) ^ (2 * (M - k) - 3 - 6 * k) ∣ schwarzianResidual (j₀ : K) ψ := by
        have e1 : 2 * (M - k) - 3 = 6 * k + (2 * (M - k) - 3 - 6 * k) := by omega
        rw [e1, pow_add, mul_pow, ← pow_mul, mul_comm k 6, mul_assoc] at hDvdResidual
        have hDvdCancel := (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp hDvdResidual
        exact ((hw'.pow 6).dvd_mul_left).mp hDvdCancel
      have hc := PowerSeries.X_pow_dvd_iff.mp hψφ
      have h0 := hc 0 (by omega)
      have h1 := hc 1 (by omega)
      simp only [map_sub, sub_eq_zero] at h0 h1
      have hConstCoeffZero : constantCoeff ψ = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, h0, coeff_zero_eq_constantCoeff_apply, hφ.1]
      have hCoeffOne : coeff 1 ψ = u := by rw [h1, hφ.2.1]
      have huniq := sub_dvd_of_residual_precision hjZero hu hφ.1 hφ.2.1 hConstCoeffZero hCoeffOne hPhiAux hPowDvdSeries
      have hdiff := shifted_series_eval_congr_mod_pow (j₀ : K) huniq A
      have hfin : (X : K⟦X⟧) ^ (M + 1) ∣
          shiftedSeriesEval (j₀ : K) ψ A - (shiftedSeriesEval (j₀ : K) ψ A - shiftedSeriesEval (j₀ : K) φ A) :=
        dvd_sub ((pow_dvd_pow X (by omega)).trans hPsiProp) ((pow_dvd_pow X (by omega)).trans hdiff)
      simpa using hfin
    have hDvdAll : ∀ n, (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1 + n) ∣ shiftedSeriesEval (j₀ : K) φ A := by
      intro n
      induction n with
      | zero => simpa using hdvd
      | succ n ih => simpa [add_assoc] using step _ (by omega) ih
    ext n
    have := PowerSeries.X_pow_dvd_iff.mp (hDvdAll n)
    simpa using this n (by omega)
  · have hres := schwarzian_congr_mod_pow A (j₀ : K) φ hdvd
    rw [hPhiAux, mul_zero, zero_sub, dvd_neg] at hres
    have := helim hpos hB (degree_of_schwarzian_polynomial_le hMonicRelation)
      ((pow_dvd_pow X (Nat.sub_le _ 3)).trans hdvd) hres
    have h3 : 3 ≤ 60 * δ ^ 2 + 1 := by nlinarith
    zify [h3] at this
    nlinarith

end ArithmeticResults
