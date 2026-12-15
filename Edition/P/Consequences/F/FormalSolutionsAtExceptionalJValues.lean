/- Reading edition
Constructs unique normalized formal solutions by successive coefficient corrections and
expresses each solution coefficient at j0 equal to 0 or 1728 as a rational polynomial in
the scaling parameter.
-/

module
public import P.Consequences.D.DifferentialExpressionSupportDegreeDrop

@[expose] public section

namespace ArithmeticResults

open PowerSeries

section Bounds16

variable {R : Type*} [CommRing R] (s r₁ r₀ c : R) (coeffs6 : ℕ → R)

private noncomputable def solutionApproximation : ℕ → R⟦X⟧
  | 0 => X
  | k + 1 => solutionApproximation k + C (-(coeffs6 (k + 2) *
      coeff (k + 3) (schwarzianResidual2 s r₁ r₀ c (solutionApproximation k)))) * X ^ (k + 2)

private lemma approximation_succ_sub (k : ℕ) :
    solutionApproximation s r₁ r₀ c coeffs6 (k + 1) - solutionApproximation s r₁ r₀ c coeffs6 k =
      C (-(coeffs6 (k + 2) * coeff (k + 3) (schwarzianResidual2 s r₁ r₀ c (solutionApproximation s r₁ r₀ c coeffs6 k)))) *
        X ^ (k + 2) := by
  rw [solutionApproximation]; ring

private lemma X_pow_dvd_approximation_sub {k l : ℕ} (h : k ≤ l) :
    X ^ (k + 2) ∣ solutionApproximation s r₁ r₀ c coeffs6 l - solutionApproximation s r₁ r₀ c coeffs6 k := by
  induction l, h using Nat.le_induction with
  | base => simp
  | succ l hCeil ih =>
    have e : solutionApproximation s r₁ r₀ c coeffs6 (l + 1) - solutionApproximation s r₁ r₀ c coeffs6 k =
        (solutionApproximation s r₁ r₀ c coeffs6 (l + 1) - solutionApproximation s r₁ r₀ c coeffs6 l) +
          (solutionApproximation s r₁ r₀ c coeffs6 l - solutionApproximation s r₁ r₀ c coeffs6 k) := by ring
    rw [e, approximation_succ_sub]
    exact dvd_add (Dvd.dvd.mul_left (pow_dvd_pow X (by omega)) _) ih

private lemma X_sq_dvd_approximation_sub_X (k : ℕ) : X ^ 2 ∣ solutionApproximation s r₁ r₀ c coeffs6 k - X := by
  have := X_pow_dvd_approximation_sub s r₁ r₀ c coeffs6 (Nat.zero_le k)
  simpa [solutionApproximation] using this

private lemma X_dvd_of_normalized {ψ : R⟦X⟧} (h : X ^ 2 ∣ ψ - X) : X ∣ ψ := by
  have : ψ = (ψ - X) + X := by ring
  rw [this]
  exact dvd_add ((dvd_pow_self X two_ne_zero).trans h) (dvd_refl X)

private lemma normalized_initial_coeffs {ψ : R⟦X⟧} (h : X ^ 2 ∣ ψ - X) :
    constantCoeff ψ = 0 ∧ coeff 1 ψ = 1 := by
  rw [X_pow_dvd_iff] at h
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  simp only [map_sub, coeff_zero_eq_constantCoeff_apply, constantCoeff_X, sub_zero,
    coeff_one_X] at h0 h1
  exact ⟨h0, sub_eq_zero.1 h1⟩

variable (hL : ∀ n, 2 ≤ n → schwarzianVariationFactor s r₀ n * coeffs6 n = 1)
include hL

private lemma X_pow_dvd_approximation_residual (k : ℕ) :
    X ^ (k + 3) ∣ schwarzianResidual2 s r₁ r₀ c (solutionApproximation s r₁ r₀ c coeffs6 k) := by
  induction k with
  | zero => simpa [solutionApproximation] using X_cube_dvd_schwarzian_residual_X s r₁ r₀ c
  | succ k ih =>
    obtain ⟨h0, h1⟩ := normalized_initial_coeffs (X_sq_dvd_approximation_sub_X s r₁ r₀ c coeffs6 k)
    set A := solutionApproximation s r₁ r₀ c coeffs6 k
    set δ := -(coeffs6 (k + 2) * coeff (k + 3) (schwarzianResidual2 s r₁ r₀ c A))
    have hA : solutionApproximation s r₁ r₀ c coeffs6 (k + 1) = A + C δ * X ^ (k + 2) := by
      rw [solutionApproximation]
    have hd := schwarzian_residual_congr_succ s r₁ r₀ c
      (X_dvd_of_normalized (X_sq_dvd_approximation_sub_X s r₁ r₀ c coeffs6 (k + 1)))
      (X_dvd_of_normalized (X_sq_dvd_approximation_sub_X s r₁ r₀ c coeffs6 k)) (k + 2)
      (by rw [approximation_succ_sub]; exact Dvd.intro_left _ rfl)
    rw [X_pow_dvd_iff] at ih hd ⊢
    intro m hm
    rcases Nat.lt_or_ge m (k + 3) with hm' | hm'
    · have := hd m hm'
      rw [map_sub, ih m hm', sub_zero] at this
      exact this
    · have hAuxBound6 : m = k + 3 := by omega
      subst hAuxBound6
      rw [hA, show k + 1 + 2 = k +    2 + 1 by ring,
        schwarzian_coeff_variation s r₁ r₀               c h0 h1 (by omega) δ]
      simp only [δ]
      have := hL (k + 2) (by omega)
      linear_combination (-(coeff     (k + 2 + 1) (schwarzianResidual2 s r₁ r₀ c A))) * this


private noncomputable def formalSolution : R⟦X⟧ :=
  PowerSeries.mk fun n => coeff n (solutionApproximation s r₁ r₀ c coeffs6 n)

omit hL in
private lemma X_pow_dvd_solution_sub_approximation (k : ℕ) :
    X ^ (k + 2) ∣ formalSolution s r₁ r₀ c coeffs6 - solutionApproximation s r₁ r₀ c coeffs6 k := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, formalSolution, coeff_mk, sub_eq_zero]
  rcases le_total m k with h | h
  · have := X_pow_dvd_approximation_sub s r₁ r₀ c coeffs6 h
    rw [X_pow_dvd_iff] at this
    exact (sub_eq_zero.1 (by simpa using this m (by omega))).symm
  · have := X_pow_dvd_approximation_sub s r₁ r₀ c coeffs6 h
    rw [X_pow_dvd_iff] at this
    exact sub_eq_zero.1 (by simpa using this m (by omega))

omit hL in
private lemma X_sq_dvd_solution_sub_X : X ^ 2 ∣ formalSolution s r₁ r₀ c coeffs6 - X := by
  have h := dvd_add (X_pow_dvd_solution_sub_approximation s r₁ r₀ c coeffs6 0) (X_sq_dvd_approximation_sub_X s r₁ r₀ c coeffs6 0)
  simpa using h

private lemma formal_solution_residual_eq_zero : schwarzianResidual2 s r₁ r₀ c (formalSolution s r₁ r₀ c coeffs6) = 0 := by
  ext m
  have hd := schwarzian_residual_congr_succ s r₁ r₀ c (X_dvd_of_normalized (X_sq_dvd_solution_sub_X s r₁ r₀ c coeffs6))
    (X_dvd_of_normalized (X_sq_dvd_approximation_sub_X s r₁ r₀ c coeffs6 m)) (m + 2) (X_pow_dvd_solution_sub_approximation s r₁ r₀ c coeffs6 m)
  have ha := X_pow_dvd_approximation_residual s r₁ r₀ c coeffs6 hL m
  rw [X_pow_dvd_iff] at hd ha
  have := hd m (by omega)
  rw [map_sub, ha m (by omega), sub_zero] at this
  rw [map_zero]; exact this

private lemma normalized_solution_unique {ψ φ : R⟦X⟧} (hψ : X ^ 2 ∣ ψ - X) (hφ : X ^ 2 ∣ φ - X)
    (hPsiSpec3 : schwarzianResidual2 s r₁ r₀ c ψ = 0) (hMapEq35 : schwarzianResidual2 s r₁ r₀ c φ = 0) : ψ = φ := by
  have key : ∀ n, X ^ (n + 2) ∣ ψ - φ := by
    intro n
    induction n with
    | zero =>
      have : ψ - φ = (ψ - X) - (φ - X) := by ring
      rw [this]; exact dvd_sub hψ hφ
    | succ n ih =>
      set δ := coeff (n + 2) (ψ - φ)
      obtain ⟨h0, h1⟩ := normalized_initial_coeffs hφ
      have hφ' : X ^ 2 ∣ (φ + C δ * X ^ (n + 2)) - X := by
        have : (φ + C δ * X ^ (n + 2)) - X = (φ - X) + C δ * X ^ 2 * X ^ n := by ring
        rw [this]; exact dvd_add hφ (Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _)
      have hApprox2 : X ^ (n + 2 + 1) ∣ ψ - (φ + C δ * X ^ (n + 2)) := by
        rw [X_pow_dvd_iff] at ih ⊢
        intro m hm
        rcases Nat.lt_or_ge m (n + 2) with h | h
        · have := ih m h
          simp only [map_sub, map_add, coeff_C_mul_X_pow] at this ⊢
          rw [ite_eq_right (by omega)]; simpa using this
        · have hm' : m = n + 2 := by omega
          rw [hm', map_sub, map_add, coeff_C_mul_X_pow, ite_eq_left rfl]
          simp only [δ, map_sub]
          ring
      have hd := schwarzian_residual_congr_succ s r₁ r₀ c (X_dvd_of_normalized hψ) (X_dvd_of_normalized hφ') _ hApprox2
      rw [X_pow_dvd_iff] at hd
      have h3 := hd (n + 2 + 1) (by omega)
      rw [map_sub, hPsiSpec3, schwarzian_coeff_variation s r₁ r₀ c h0 h1 (by omega) δ, hMapEq35] at h3
      simp only [map_zero, zero_sub, zero_add, neg_eq_zero] at h3
      have hδ : δ = 0 := by
        have := hL (n + 2) (by omega)
        linear_combination (coeffs6 (n + 2)) * h3 - δ * this
      rw [X_pow_dvd_iff] at ih ⊢
      intro m hm
      rcases Nat.lt_or_ge m (n + 2) with h | h
      · exact ih m h
      · have hm' : m = n + 2 := by omega
        subst hm'; exact hδ
  ext m
  have := key m
  rw [X_pow_dvd_iff] at this
  exact sub_eq_zero.1 (by simpa using this m (by omega))

end Bounds16


section Map

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma derivative_map_eq_map_derivative (f : R →+* S) (ψ : R⟦X⟧) :
    d⁄dX (map f ψ) = map f (d⁄dX ψ) := by
  ext n; simp [coeff_derivative, coeff_map]

private lemma map_differential_residual (f : R →+* S) (s r₁ r₀ c : R) (ψ : R⟦X⟧) :
    map f (schwarzianResidual2 s r₁ r₀ c ψ) = schwarzianResidual2 (f s) (f r₁) (f r₀) (f c) (map f ψ) := by
  simp only [schwarzianResidual2, map_mul, map_add, map_sub, map_pow, derivative_map_eq_map_derivative, map_X, map_C,
    map_ofNat]

private lemma X_pow_dvd_map (f : R →+* S) {k : ℕ} {ψ : R⟦X⟧} (h : X ^ k ∣ ψ) :
    X ^ k ∣ map f ψ := by
  simpa [map_pow, map_X] using map_dvd (map f) h

end Map

private lemma derivative_C_mul2 {K : Type*} [CommRing K] (u : K) (f : K⟦X⟧) :
    d⁄dX (C u * f) = C u * d⁄dX f := by
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]

private lemma scaled_exceptional_j_residual (K : Type) [Field K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) (u : K)
    (ψ x y φ : K⟦X⟧) (hφ : φ = C u * ψ) (hx : x = C (j₀ : K) + X) (hy : y = C (j₀ : K) + φ) :
    (2 * d⁄dX φ * d⁄dX (d⁄dX (d⁄dX φ)) - 3 * d⁄dX (d⁄dX φ) ^ 2) *
        (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      d⁄dX φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      d⁄dX φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) =
    C (u ^ 4) * schwarzianResidual2 (2 * (j₀ : K) - 1728) (2 * (j₀ : K) - 1968)
      ((j₀ : K) ^ 2 - 1968 * (j₀ : K) + 2654208) u ψ := by
  subst hφ hx hy
  simp only [derivative_C_mul2, schwarzianResidual2]
  rcases hj with rfl | rfl <;>
    simp only [Int.cast_zero, Int.cast_ofNat, map_zero, map_sub, map_mul, map_pow, map_add,
      map_ofNat] <;> ring

private lemma approximation_coeff_high_terms_zero {s r₁ r₀ : ℚ} (q : ℕ → ℚ) (k : ℕ) :
    ∀ m i, m ≤ i → (coeff m (solutionApproximation (Polynomial.C s) (Polynomial.C r₁) (Polynomial.C r₀)
      Polynomial.X (fun n => Polynomial.C (q n)) k)).coeff i = 0 := by
  induction k with
  | zero =>
    intro m i hmi
    rw [solutionApproximation, coeff_X]
    split_ifs with h
    · subst h; rw [Polynomial.coeff_one, ite_eq_right (by omega)]
    · simp
  | succ k ih =>
    intro m i hmi
    rw [solutionApproximation, map_add, coeff_C_mul_X_pow, Polynomial.coeff_add, ih m i hmi, zero_add]
    split_ifs with h
    · subst h
      rw [Polynomial.coeff_neg, Polynomial.coeff_C_mul,
        differential_expr_coeff_vanishes (hψ := ih) (k + 3) i (by omega), mul_zero, neg_zero]
    · simp

private lemma correction_denominator_pos {s r₀ : ℚ} (hs : s ≠ 0) (hr : 0 < r₀) {n : ℕ} (hn : 2 ≤ n) :
    0 < schwarzianVariationFactor s r₀ n := by
  have h2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  have h0 : (0 : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 2) := mul_nonneg (by linarith) (by linarith)
  have h3 := mul_nonneg h0 (sq_nonneg s)
  unfold schwarzianVariationFactor
  exact mul_pos (mul_pos (by positivity) h1) (by linarith)

private lemma exceptional_j_denominator_ne_zero {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) {n : ℕ} (hn : 2 ≤ n) :
    schwarzianVariationFactor (2 * (j₀ : ℚ) - 1728) ((j₀ : ℚ) ^ 2 - 1968 * j₀ + 2654208) n ≠ 0 := by
  refine (correction_denominator_pos ?_ ?_ hn).ne'
  · rcases hj with rfl | rfl <;> norm_num
  · rcases hj with rfl | rfl <;> norm_num

theorem exceptional_j_polynomial_solution : AdaptedLiftUniversalPolynomials := by
  intro j₀ hj
  set sq : ℚ := 2 * (j₀ : ℚ) - 1728 with hsq
  set linearCoeffQ : ℚ := 2 * (j₀ : ℚ) - 1968 with hLinearCoeffQ
  set quadCoeffQ : ℚ := (j₀ : ℚ) ^ 2 - 1968 * j₀ + 2654208 with hCoeffEq14
  set q : ℕ → ℚ := fun n => (schwarzianVariationFactor sq quadCoeffQ n)⁻¹ with hq
  have hCoeffSpec13 : ∀ n, schwarzianVariationFactor (Polynomial.C sq) (Polynomial.C quadCoeffQ) n =
      Polynomial.C (schwarzianVariationFactor sq quadCoeffQ n) := by
    intro n
    simp only [schwarzianVariationFactor, map_mul, map_sub, map_pow, map_add, map_natCast, map_ofNat, map_one]
  have hL : ∀ n, 2 ≤ n → schwarzianVariationFactor (Polynomial.C sq) (Polynomial.C quadCoeffQ) n *
      Polynomial.C (q n) = 1 := by
    intro n hn
    rw [hCoeffSpec13, ← map_mul, hq, mul_inv_cancel₀ (exceptional_j_denominator_ne_zero hj hn), map_one]
  set S := formalSolution (Polynomial.C sq) (Polynomial.C linearCoeffQ) (Polynomial.C quadCoeffQ) Polynomial.X
    (fun n => Polynomial.C (q n)) with hS
  refine ⟨fun n => Polynomial.X * coeff n S, fun n => ?_, ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Polynomial.coeff_X_mul, hS, formalSolution, coeff_mk]
    exact approximation_coeff_high_terms_zero q n n N (by omega)
  · intro K _ _ u φ hu
    set f : Polynomial ℚ →+* K := (Polynomial.aeval u).toRingHom with hf
    set phiMap := map f S with hPsiEq5
    have hfC : ∀ a : ℚ, f (Polynomial.C a) = (a : K) := by
      intro a; simp [hf, Polynomial.aeval_C]
    have hfX : f Polynomial.X = u := by simp [hf]
    have hKsub : X ^ 2 ∣ phiMap - X := by
      have := X_pow_dvd_map f (X_sq_dvd_solution_sub_X (Polynomial.C sq) (Polynomial.C linearCoeffQ)
        (Polynomial.C quadCoeffQ) Polynomial.X (fun n => Polynomial.C (q n)))
      simpa [map_sub, map_X] using this
    set baseChangeSubmodule : K := 2 * (j₀ : K) - 1728 with hsK
    set linearCoeffK : K := 2 * (j₀ : K) - 1968 with hcFst
    set quadCoeffK : K := (j₀ : K) ^ 2 - 1968 * (j₀ : K) + 2654208 with hQuadCoeffK
    have hMulEvalBound : f (Polynomial.C sq) = baseChangeSubmodule := by rw [hfC]; push_cast [hsq, hsK]; ring
    have hMapLinearCoeff : f (Polynomial.C linearCoeffQ) = linearCoeffK := by rw [hfC]; push_cast [hLinearCoeffQ, hcFst]; ring
    have hMapQuadCoeff : f (Polynomial.C quadCoeffQ) = quadCoeffK := by rw [hfC]; push_cast [hCoeffEq14, hQuadCoeffK]; ring
    have hKDef : schwarzianResidual2 baseChangeSubmodule linearCoeffK quadCoeffK u phiMap = 0 := by
      have := congrArg (map f) (formal_solution_residual_eq_zero (Polynomial.C sq) (Polynomial.C linearCoeffQ)
        (Polynomial.C quadCoeffQ) Polynomial.X (fun n => Polynomial.C (q n)) hL)
      rw [map_differential_residual, map_zero, hMulEvalBound, hMapLinearCoeff, hMapQuadCoeff, hfX] at this
      exact this
    have hLK : ∀ n, 2 ≤ n → schwarzianVariationFactor baseChangeSubmodule quadCoeffK n * (q n : K) = 1 := by
      intro n hn
      have e : schwarzianVariationFactor baseChangeSubmodule quadCoeffK n = ((schwarzianVariationFactor sq quadCoeffQ n : ℚ) : K) := by
        rw [← hMulEvalBound, ← hMapQuadCoeff, hfC, hfC]; simp [schwarzianVariationFactor]
      rw [e, hq]
      simp only [Rat.cast_inv]
      exact mul_inv_cancel₀ (Rat.cast_ne_zero.2 (exceptional_j_denominator_ne_zero hj hn))
    have huniq := fun {ψ} (h1 : X ^ 2 ∣ ψ - X) (h2 : schwarzianResidual2 baseChangeSubmodule linearCoeffK quadCoeffK u ψ = 0) =>
      normalized_solution_unique baseChangeSubmodule linearCoeffK quadCoeffK u (fun n => (q n : K)) hLK h1 hKsub h2 hKDef
    have hcoeff : ∀ n, Polynomial.aeval u (Polynomial.X * coeff n S) = coeff n (C u * phiMap) := by
      intro n; simp [coeff_C_mul, hPsiEq5, coeff_map, hf]
    simp only [hcoeff]
    have hCPowBound : (C (u ^ 4) : K⟦X⟧) ≠ 0 := by
      intro h; apply hu
      have := congrArg (coeff 0) h
      simpa using this
    constructor
    · rintro ⟨h0, h1, heq⟩
      set ψ := C u⁻¹ * φ with hψ
      have hφ : φ = C u * ψ := by
        rw [hψ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]
      have hExpansion : schwarzianResidual2 baseChangeSubmodule linearCoeffK quadCoeffK u ψ = 0 := by
        have e := scaled_exceptional_j_residual K hj u ψ _ _ φ hφ rfl rfl
        rw [heq _ _ rfl rfl, sub_self] at e
        exact (mul_eq_zero.1 e.symm).resolve_left hCPowBound
      have hsub : X ^ 2 ∣ ψ - X := by
        rw [X_pow_dvd_iff]
        intro m hm
        interval_cases m
        · simp [hψ, h0]
        · simp [hψ, coeff_C_mul, h1, hu]
      rw [hφ, huniq hsub hExpansion]
      intro n; rfl
    · intro h
      have hφ : φ = C u * phiMap := by ext n; exact h n
      obtain ⟨h0, h1⟩ := normalized_initial_coeffs hKsub
      refine ⟨by rw [hφ, map_mul, h0, mul_zero], by rw [hφ, coeff_C_mul, h1, mul_one], ?_⟩
      intro x y hx hy
      have e := scaled_exceptional_j_residual K hj u phiMap x y φ hφ hx hy
      rw [hKDef, mul_zero] at e
      exact sub_eq_zero.1 e

end ArithmeticResults
