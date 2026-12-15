/- Reading edition
Expresses iterated derivatives of a function as bivariate polynomials over explicit
denominators and tracks degree and size growth, proving degree and height compatibility
bounds for the m‑th derivative.
-/

module
public import P.Consequences.I.IteratedDerivativeComplexityBounds
public import P.Consequences.I.IntegerCombinationHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

namespace IteratedDerivativeBounds

section FieldExtension5
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem coeffDerivative_C (p : F[X]) : coeffDerivative4 (C p) = C (derivative p) := by
  ext1 i; rw [innerDerivative_coeff, coeff_C, coeff_C]; split_ifs <;> simp

theorem coeffDerivative_monomial (n : ℕ) (a : F[X]) : coeffDerivative4 (monomial n a) = monomial n (derivative a) := by
  ext1 i; rw [innerDerivative_coeff, coeff_monomial, coeff_monomial]; split_ifs <;> simp

def derivativeStep (B R : F[X]) (E : F[X][X]) (m : ℕ) (A : F[X][X]) : F[X][X] :=
  coeffDerivative4 A * (C B * C R) + derivative A * (E * C B) -
    A * (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R)))

def iteratedDerivativeNumerator (B R : F[X]) (E A : F[X][X]) : ℕ → F[X][X]
  | 0 => A
  | m + 1 => derivativeStep B R E m (iteratedDerivativeNumerator B R E A m)

variable {t y : K} {D : Derivation F K K}

theorem derivation_aeval_of_apply_eq_one (hD : D t = 1) (p : F[X]) : D (aeval t p) = aeval t (derivative p) := by
  rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]

theorem derivation_eval_bivariate (hD : D t = 1) (A : F[X][X]) :
    D (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) = (coeffDerivative4 A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
      (derivative A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, innerDerivative_add2, derivative_add, eval₂_add, eval₂_add]; ring
  | monomial n a =>
    rw [coeffDerivative_monomial, derivative_monomial, eval₂_monomial, eval₂_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, smul_eq_mul, map_mul, map_natCast,
      derivation_aeval_of_apply_eq_one hD, nsmul_eq_mul]
    ring

theorem derivative_denominator_identity (B R : F[X]) (m : ℕ) :
    B * R * derivative (B ^ (m + 1) * R ^ m) =
      (((m : F[X]) + 1) * (derivative B * R) + m * (B * derivative R)) * (B ^ (m + 1) * R ^ m) := by
  rcases m with _ | m
  · simp; ring
  · simp only [derivative_mul, derivative_pow, C_eq_natCast, Nat.add_sub_cancel]; push_cast; ring

theorem iterate_derivation_eq_eval (hD : D t = 1) {B R : F[X]} {E A : F[X][X]} {f : K}
    (hR : aeval t R * D y = E.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)
    (hf : aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) (m : ℕ) :
    aeval t (B ^ (m + 1) * R ^ m) * D^[m] f = (iteratedDerivativeNumerator B R E A m).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  induction m with
  | zero => simpa [iteratedDerivativeNumerator] using hf
  | succ m ih =>
    have h2 := congrArg D ih
    rw [Derivation.leibniz, derivation_eval_bivariate hD, derivation_aeval_of_apply_eq_one hD, smul_eq_mul, smul_eq_mul] at h2
    have h4 := congrArg (aeval t) (derivative_denominator_identity B R m)
    simp only [map_mul, map_add, map_natCast, map_one] at h4
    rw [Function.iterate_succ_apply', iteratedDerivativeNumerator, derivativeStep]
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_natCast, eval₂_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h2 ih hR ⊢
    simp only [map_mul, map_pow] at h2 ih h4 ⊢
    linear_combination (aeval t B * aeval t R) * h2 + (aeval t B * eval₂ ((aeval t : F[X] →ₐ[F] K) : F[X] →+* K) y (derivative (iteratedDerivativeNumerator B R E A m))) * hR -
      (D^[m] f) * h4 - (((m : K) + 1) * (aeval t (derivative B) * aeval t R) + m * (aeval t B * aeval t (derivative R))) * ih
end FieldExtension5

section Step
variable {F : Type} [Field F] {ι κ : Type} [Fintype ι] [Fintype κ]


theorem derivativeStep_degree_size {B R : F[X]} {E A : F[X][X]} {s d N m : ℕ} {x : ι → F} {z : κ → F}
    (hB : CoeffIntCombination z 1 (C B)) (hR : CoeffIntCombination z 1 (C R)) (hE : CoeffIntCombination z 1 E)
    (hBDeg2 : DegreeLe2 (C B) s) (hRDeg4 : DegreeLe2 (C R) s) (hEDeg : DegreeLe2 E s)
    (hA : CoeffIntCombination x N A) (dA : DegreeLe2 A d) :
    DegreeLe2 (derivativeStep B R E m A) (d + (s + s)) ∧
    CoeffIntCombination (fun p : ι × (κ × κ) => x p.1 * (z p.2.1 * z p.2.2)) ((2 * m + 3) * (d + (s + s) + 1) ^ 5 * N)
      (derivativeStep B R E m A) := by
  set L := d + (s + s) + 1 with hL
  have hDegDerivB : DegreeLe2 (C (derivative B)) s := by rw [← coeffDerivative_C]; exact degreeLe_innerDerivative hBDeg2
  have hDerivRDeg : DegreeLe2 (C (derivative R)) s := by rw [← coeffDerivative_C]; exact degreeLe_innerDerivative hRDeg4
  have hB' : CoeffIntCombination z (s * 1) (C (derivative B)) := by rw [← coeffDerivative_C]; exact hB.coeffDerivative4 hBDeg2
  have hR' : CoeffIntCombination z (s * 1) (C (derivative R)) := by rw [← coeffDerivative_C]; exact hR.coeffDerivative4 hRDeg4
  have hSumDeg : DegreeLe2 (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R)))
      (0 + (s + s)) := by
    rw [show ((m : F[X][X]) + 1) = ((m + 1 : ℕ) : F[X][X]) by push_cast; ring]
    exact degreeLe_add (degreeLe_mul (degreeLe_natCast _) (degreeLe_mul hDegDerivB hRDeg4))
      (degreeLe_mul (degreeLe_natCast _) (degreeLe_mul hBDeg2 hDerivRDeg))
  refine ⟨?_, ?_⟩
  · unfold derivativeStep
    refine degreeLe_sub (degreeLe_add (degreeLe_mul (degreeLe_innerDerivative dA) (degreeLe_mul hBDeg2 hRDeg4))
      (degreeLe_mul (degreeLe_derivative dA) (degreeLe_mul hEDeg hBDeg2))) (degreeLe_of_le7 (degreeLe_mul dA hSumDeg) (by omega))
  · have t1 := (hA.coeffDerivative4 dA).mul (hB.mul hR hBDeg2 hRDeg4) (degreeLe_innerDerivative dA) (degreeLe_mul hBDeg2 hRDeg4)
    have t2 := (hA.derivative2 dA).mul (hE.mul hB hEDeg hBDeg2) (degreeLe_derivative dA) (degreeLe_mul hEDeg hBDeg2)
    have hM : CoeffIntCombination (fun p : κ × κ => z p.1 * z p.2) ((2 * m + 1) * L ^ 3)
        (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R))) := by
      rw [show ((m : F[X][X]) + 1) = ((m + 1 : ℕ) : F[X][X]) by push_cast; ring]
      refine (((hB'.mul hR hDegDerivB hRDeg4).shift_nsmul (m + 1)).add ((hB.mul hR' hBDeg2 hDerivRDeg).shift_nsmul m)).mono ?_
      calc (m + 1) * ((s + s + 1) * ((s + s + 1) * (s * 1 * 1))) + m * ((s + s + 1) * ((s + s + 1) * (1 * (s * 1))))
          ≤ (m + 1) * (L * (L * L)) + m * (L * (L * L)) := by gcongr <;> omega
        _ = (2 * m + 1) * L ^ 3 := by ring
    have hMulDeg := hA.mul hM dA hSumDeg
    unfold derivativeStep
    refine ((t1.add t2).sub2 hMulDeg).mono ?_
    calc (d + (s + s) + 1) * ((d + (s + s) + 1) * (d * N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) +
          (d + (s + s) + 1) * ((d + (s + s) + 1) * (d * N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) +
          (d + (0 + (s + s)) + 1) * ((d + (0 + (s + s)) + 1) * (N * ((2 * m + 1) * L ^ 3)))
        ≤ L * (L * (L * N * (L * (L * 1)))) + L * (L * (L * N * (L * (L * 1)))) +
          L * (L * (N * ((2 * m + 1) * L ^ 3))) := by gcongr <;> omega
      _ = (2 * m + 3) * L ^ 5 * N := by ring
end Step

section Iterate
variable {F : Type} [Field F] [NumberField F]
open Height

def derivativeSizeBound2 (g s : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 * derivativeSizeBound2 g s m

omit [NumberField F] in
theorem denominator_step_degree_size {ι κ : Type} [Fintype ι] [Fintype κ] {B R : F[X]} {s d N m : ℕ} {x : ι → F} {z : κ → F}
    (hB : CoeffIntCombination z 1 (C B)) (hR : CoeffIntCombination z 1 (C R)) (hBDeg2 : DegreeLe2 (C B) s) (hRDeg4 : DegreeLe2 (C R) s)
    (hQ : CoeffIntCombination x N (C (B ^ (m + 1) * R ^ m))) (hQDeg12 : DegreeLe2 (C (B ^ (m + 1) * R ^ m)) d) :
    DegreeLe2 (C (B ^ (m + 1 + 1) * R ^ (m + 1))) (d + (s + s)) ∧
    CoeffIntCombination (fun p : ι × (κ × κ) => x p.1 * (z p.2.1 * z p.2.2)) ((2 * m + 3) * (d + (s + s) + 1) ^ 5 * N)
      (C (B ^ (m + 1 + 1) * R ^ (m + 1))) := by
  have e : C (B ^ (m + 1 + 1) * R ^ (m + 1)) = C (B ^ (m + 1) * R ^ m) * (C B * C R) := by
    rw [← map_mul, ← map_mul]; ring_nf
  rw [e]
  refine ⟨degreeLe_mul hQDeg12 (degreeLe_mul hBDeg2 hRDeg4), (hQ.mul (hB.mul hR hBDeg2 hRDeg4) hQDeg12 (degreeLe_mul hBDeg2 hRDeg4)).mono ?_⟩
  set L := d + (s + s) + 1 with hL
  have hLPos : 1 ≤ L := by omega
  calc L * (L * (N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) ≤ L * (L * (N * (L * (L * (1 * 1))))) := by
        gcongr <;> omega
    _ = L ^ 4 * N := by ring
    _ ≤ L ^ 5 * N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hLPos (by norm_num))
    _ ≤ (2 * m + 3) * L ^ 5 * N := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)

theorem iterated_derivative_num_denom_bounds {ι₀ κ : Type} [Fintype ι₀] [Fintype κ] {B R : F[X]} {E A : F[X][X]} {g s : ℕ}
    {x₀ : ι₀ → F} {z : κ → F} (hB : CoeffIntCombination z 1 (C B)) (hR : CoeffIntCombination z 1 (C R)) (hE : CoeffIntCombination z 1 E)
    (hBDeg2 : DegreeLe2 (C B) s) (hRDeg4 : DegreeLe2 (C R) s) (hEDeg : DegreeLe2 E s) (hA : CoeffIntCombination x₀ 1 A) (dA : DegreeLe2 A g)
    (hB₀ : CoeffIntCombination x₀ 1 (C B)) (hDegB : DegreeLe2 (C B) g) (hx₀ : ∃ k, x₀ k = 1) (hz : ∃ k, z k = 1) (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → F),
      Fintype.card ι = Fintype.card ι₀ * (Fintype.card κ * Fintype.card κ) ^ m ∧
      logHeight x = logHeight x₀ + m * (2 * logHeight z) ∧ (∃ k, x k = 1) ∧
      DegreeLe2 (iteratedDerivativeNumerator B R E A m) (g + m * (s + s)) ∧ CoeffIntCombination x (derivativeSizeBound2 g s m) (iteratedDerivativeNumerator B R E A m) ∧
      DegreeLe2 (C (B ^ (m + 1) * R ^ m)) (g + m * (s + s)) ∧
      CoeffIntCombination x (derivativeSizeBound2 g s m) (C (B ^ (m + 1) * R ^ m)) := by
  induction m with
  | zero => exact ⟨ι₀, inferInstance, x₀, by simp, by simp, hx₀, by simpa [iteratedDerivativeNumerator] using dA,
      by simpa [iteratedDerivativeNumerator, derivativeSizeBound2] using hA, by simpa using hDegB, by simpa [derivativeSizeBound2] using hB₀⟩
  | succ m ih =>
    obtain ⟨ι, _, x, hcard, hh, ⟨k, hk⟩, hConv4, hPart10, hQDeg12, hQ⟩ := ih
    obtain ⟨hzSpec, hkz⟩ := hz
    have st := derivativeStep_degree_size (m := m) hB hR hE hBDeg2 hRDeg4 hEDeg hPart10 hConv4
    have sq := denominator_step_degree_size hB hR hBDeg2 hRDeg4 hQ hQDeg12
    refine ⟨ι × (κ × κ), inferInstance, fun p => x p.1 * (z p.2.1 * z p.2.2), ?_, ?_,
      ⟨(k, (hzSpec, hzSpec)), by simp [hk, hkz]⟩, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_prod, hcard, pow_succ]; ring
    · have hx0 : x ≠ 0 := fun h => by simp [h] at hk
      have hzNe : z ≠ 0 := fun h => by simp [h] at hkz
      have hw0 : (fun q : κ × κ => z q.1 * z q.2) ≠ 0 := fun h => by
        have := congrFun h (hzSpec, hzSpec); simp [hkz] at this
      rw [logHeight_fun_mul_eq hx0 hw0, logHeight_fun_mul_eq hzNe hzNe, hh]; push_cast; ring
    · rw [show g + (m + 1) * (s + s) = g + m * (s + s) + (s + s) by ring]; exact st.1
    · simpa [iteratedDerivativeNumerator, derivativeSizeBound2, show g + m * (s + s) + (s + s) + 1 = g + m * (s + s) + (s + s) + 1 from rfl,
        mul_assoc] using st.2
    · rw [show g + (m + 1) * (s + s) = g + m * (s + s) + (s + s) by ring]; exact sq.1
    · simpa [derivativeSizeBound2, mul_assoc] using sq.2
end Iterate
theorem derivativeSizeBound_le_pow (g s : ℕ) (m : ℕ) : derivativeSizeBound2 g s m ≤ (3 * (m + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m := by
  induction m with
  | zero => simp [derivativeSizeBound2]
  | succ m ih =>
    simp only [derivativeSizeBound2]
    have hf : (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 ≤ 3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5 := by
      calc (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 ≤ (3 * (m + 2)) * ((m + 2) * (g + 2 * s + 1)) ^ 5 := by
            gcongr
            · omega
            · nlinarith
        _ = 3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5 := by ring
    have hm : (3 * (m + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m ≤ (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m := by
      gcongr; omega
    calc (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 * derivativeSizeBound2 g s m
        ≤ (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) * (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m :=
          Nat.mul_le_mul hf (ih.trans hm)
      _ = _ := by ring

theorem one_le_derivativeSizeBound (g s : ℕ) : ∀ m, 1 ≤ derivativeSizeBound2 g s m
  | 0 => le_rfl
  | m + 1 => by
    simp only [derivativeSizeBound2]; have := one_le_derivativeSizeBound g s m
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)

end IteratedDerivativeBounds

open IteratedDerivativeBounds

def quinticConst (g c : ℕ) : ℕ := 100 * (g + c + 1) ^ 5

private lemma ht_zero5 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma ht_coeff_C_le {F : Type} [Field F] [NumberField F] (p : F[X]) {b : ℝ} (h0 : 0 ≤ b)
    (hp : ∀ j, ht (p.coeff j) ≤ b) (i j : ℕ) : ht (((C p).coeff i).coeff j) ≤ b := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [coeff_C_zero]; exact hp j
  · rw [coeff_C_of_ne_zero hi]; simpa [ht_zero5] using h0

private lemma linear_le_sizeConst_mul_succ (g c m : ℕ) : g + m * ((g + c) + (g + c)) ≤ quinticConst g c * (m + 1) := by
  unfold quinticConst
  have h : g + c + 1 ≤ (g + c + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  nlinarith [Nat.mul_le_mul_right (m + 1) h]

private lemma sum_errors_le_poly_bound {sizeParam3 H L m c1 c2 cThird2 : ℝ} (hS1 : 1 ≤ sizeParam3) (hH : 0 ≤ H) (hLNonneg34 : 0 ≤ L) (hm0 : 0 ≤ m)
    (h1 : c1 ≤ 3 * sizeParam3 ^ 2 + m * (16 * sizeParam3 ^ 4)) (h2 : c2 ≤ m * (3 + 6 * L + 15 * sizeParam3))
    (h3 : cThird2 ≤ 2 * sizeParam3 ^ 2 * H + m * (6 * sizeParam3 ^ 3 * (1 + H))) :
    c1 + c2 + cThird2 ≤ 100 * sizeParam3 ^ 5 * (m + 1) * (1 + H + L) := by
  have p2 : sizeParam3 ^ 2 ≤ sizeParam3 ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have hPow3Le5 : sizeParam3 ^ 3 ≤ sizeParam3 ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have hPow4Le5 : sizeParam3 ^ 4 ≤ sizeParam3 ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have p1 : sizeParam3 ≤ sizeParam3 ^ 5 := by simpa using pow_le_pow_right₀ hS1 (by norm_num : 1 ≤ 5)
  have p0 : 1 ≤ sizeParam3 ^ 5 := one_le_pow₀ hS1
  have hMulPow4Le : m * sizeParam3 ^ 4 ≤ m * sizeParam3 ^ 5 := mul_le_mul_of_nonneg_left hPow4Le5 hm0
  have hMulPowLe : m * sizeParam3 ≤ m * sizeParam3 ^ 5 := mul_le_mul_of_nonneg_left p1 hm0
  have hMulPow3Le : m * sizeParam3 ^ 3 ≤ m * sizeParam3 ^ 5 := mul_le_mul_of_nonneg_left hPow3Le5 hm0
  have hMulOneLe : m * 1 ≤ m * sizeParam3 ^ 5 := mul_le_mul_of_nonneg_left p0 hm0
  have hMLOneLe : (m * L) * 1 ≤ (m * L) * sizeParam3 ^ 5 := mul_le_mul_of_nonneg_left p0 (mul_nonneg hm0 hLNonneg34)
  have hSqHLe : sizeParam3 ^ 2 * H ≤ sizeParam3 ^ 5 * H := mul_le_mul_of_nonneg_right p2 hH
  have hMHCubeLe : (m * H) * sizeParam3 ^ 3 ≤ (m * H) * sizeParam3 ^ 5 := mul_le_mul_of_nonneg_left hPow3Le5 (mul_nonneg hm0 hH)
  have r1 : 0 ≤ sizeParam3 ^ 5 * L := by positivity
  have r2 : 0 ≤ m * H * sizeParam3 ^ 5 := by positivity
  have hPow5HNonneg : 0 ≤ sizeParam3 ^ 5 * H := by positivity
  have hMPow5Nonneg : 0 ≤ m * sizeParam3 ^ 5 := by positivity
  have hMLPow5Nonneg : 0 ≤ m * L * sizeParam3 ^ 5 := by positivity
  have hPow5Nonneg : 0 ≤ sizeParam3 ^ 5 := by positivity
  linarith

theorem degreeCompatible_iterate_derivation {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {D : Derivation F K K} (hD : D t = 1) {g c : ℕ} {H : ℝ} (hH : 0 ≤ H) (hf : DegreeCompatible F t y g H f)
    (hy : DegreeCompatible F t y c (c * (1 + H)) (D y)) (m : ℕ) :
    DegreeCompatible F t y (quinticConst g c * (m + 1)) (quinticConst g c * (m + 1) * (1 + H + Real.log (m + 1))) (D^[m] f) := by
  classical
  obtain ⟨A, B, hB0, dA, hBDeg2, hASpec, hEqAux, hfe⟩ := hf
  obtain ⟨E, R, hRBound, hEDeg, hRDeg4, hApprox, hRh, hyEq⟩ := hy
  set s := g + c with hs
  have hDegCB : DegreeLe2 (C B) g := degreeLe_C hBDeg2
  have hDegPair : ∀ k, DegreeLe2 (![A, C B] k) g := by intro k; fin_cases k <;> simpa
  have hDegAll : ∀ k, DegreeLe2 (![E, C B, C R] k) s := by
    intro k; fin_cases k
    · exact degreeLe_of_le7 hEDeg (by omega)
    · exact degreeLe_of_le7 hDegCB (by omega)
    · exact degreeLe_of_le7 (degreeLe_C hRDeg4) (by omega)
  have hA := coeffIntCombination_self ![A, C B] hDegPair 0
  have hB₀ := coeffIntCombination_self ![A, C B] hDegPair 1
  have hE := coeffIntCombination_self ![E, C B, C R] hDegAll 0
  have hB := coeffIntCombination_self ![E, C B, C R] hDegAll 1
  have hR := coeffIntCombination_self ![E, C B, C R] hDegAll 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hA hB₀ hE hB hR
  obtain ⟨ι, _, x, hcard, hh, ⟨k, hk⟩, hConv4, hPart10, hQDeg12, hQ⟩ := iterated_derivative_num_denom_bounds hB hR hE (hDegAll 1) (hDegAll 2) (hDegAll 0) hA dA
    hB₀ hDegCB ⟨none, rfl⟩ ⟨none, rfl⟩ m
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set sizeParam3 : ℝ := (s : ℝ) + 1 with hSizeDef4
  have hS1 : 1 ≤ sizeParam3 := by simp [hSizeDef4]
  set L := Real.log ((m : ℝ) + 1) with hLDef
  have hLNonneg34 : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hg : (g : ℝ) + 1 ≤ sizeParam3 := by simp [hSizeDef4, hs]
  have hc : (c : ℝ) + 1 ≤ sizeParam3 := by simp [hSizeDef4, hs]
  have hc1 : Real.log (Fintype.card ι) ≤ 3 * sizeParam3 ^ 2 + m * (16 * sizeParam3 ^ 4) := by
    rw [hcard]
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have h1 : (0 : ℝ) < 2 * ((g + 1) * (g + 1)) + 1 := by positivity
    have h2 : (0 : ℝ) < (3 * ((s + 1) * (s + 1)) + 1) * (3 * ((s + 1) * (s + 1)) + 1) := by positivity
    rw [Real.log_mul h1.ne' (pow_pos h2 m).ne', Real.log_pow]
    have e1 := Real.log_le_self h1.le
    have e2 := Real.log_le_self h2.le
    have hSqBound13 : 2 * (((g : ℝ) + 1) * (g + 1)) + 1 ≤ 3 * sizeParam3 ^ 2 := by nlinarith
    have hProdBound : (3 * (((s : ℝ) + 1) * (s + 1)) + 1) * (3 * ((s + 1) * (s + 1)) + 1) ≤ 16 * sizeParam3 ^ 4 := by
      rw [← hSizeDef4]; nlinarith [pow_le_pow_left₀ zero_le_one hS1 2]
    nlinarith
  have hLogLe : Real.log (derivativeSizeBound2 g s m) ≤ m * (3 + 6 * L + 15 * sizeParam3) := by
    have hb := derivativeSizeBound_le_pow g s m
    have hb1 := one_le_derivativeSizeBound g s m
    have hpos : (0 : ℝ) < 3 * ((m : ℝ) + 1) ^ 6 * ((g : ℝ) + 2 * s + 1) ^ 5 := by positivity
    calc Real.log (derivativeSizeBound2 g s m) ≤ Real.log ((3 * ((m : ℝ) + 1) ^ 6 * ((g : ℝ) + 2 * s + 1) ^ 5) ^ m) := by
          apply Real.log_le_log (by exact_mod_cast hb1)
          exact_mod_cast hb
      _ = m * (Real.log 3 + 6 * L + 5 * Real.log ((g : ℝ) + 2 * s + 1)) := by
          rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_pow]; push_cast; ring
      _ ≤ m * (3 + 6 * L + 15 * sizeParam3) := by
          have e1 : Real.log 3 ≤ 3 := (Real.log_le_self (by norm_num)).trans le_rfl
          have e2 := Real.log_le_self (by positivity : (0 : ℝ) ≤ (g : ℝ) + 2 * s + 1)
          have hSqBound13 : (g : ℝ) + 2 * s + 1 ≤ 3 * sizeParam3 := by simp [hSizeDef4, hs]; nlinarith
          have : Real.log 3 + 6 * L + 5 * Real.log ((g : ℝ) + 2 * s + 1) ≤ 3 + 6 * L + 15 * sizeParam3 := by linarith
          exact mul_le_mul_of_nonneg_left this hm0
  have hHtBound : ∀ k i j, ht (((![E, C B, C R] k).coeff i).coeff j) ≤ (c + 1) * (1 + H) := by
    intro k i j
    have hCHLe : (c : ℝ) * (1 + H) ≤ (c + 1) * (1 + H) := by nlinarith
    have hHLe : H ≤ (c + 1) * (1 + H) := by nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
    have h0 : (0 : ℝ) ≤ (c + 1) * (1 + H) := by positivity
    fin_cases k
    · exact (hApprox i j).trans hCHLe
    · exact ht_coeff_C_le B h0 (fun j => (hEqAux j).trans hHLe) i j
    · exact ht_coeff_C_le R h0 (fun j => (hRh j).trans hCHLe) i j
  have hx0 : ∀ k i j, ht (((![A, C B] k).coeff i).coeff j) ≤ H := by
    intro k i j
    fin_cases k
    · exact hASpec i j
    · exact ht_coeff_C_le B hH hEqAux i j
  have hc3 : Height.logHeight x / finrank ℚ F ≤ 2 * sizeParam3 ^ 2 * H + m * (6 * sizeParam3 ^ 3 * (1 + H)) := by
    have a1 := logHeight_coefficientVector_le ![A, C B] g hx0
    have a2 := logHeight_coefficientVector_le ![E, C B, C R] s hHtBound
    rw [hh, add_div, mul_div_assoc, mul_div_assoc]
    push_cast at a1 a2
    have hGSqLe : 2 * ((g : ℝ) + 1) ^ 2 * H ≤ 2 * sizeParam3 ^ 2 * H := by gcongr
    have hCubeBound : 2 * (3 * ((s : ℝ) + 1) ^ 2 * ((c + 1) * (1 + H))) ≤ 6 * sizeParam3 ^ 3 * (1 + H) := by
      rw [← hSizeDef4]
      have : sizeParam3 ^ 2 * ((c + 1) * (1 + H)) ≤ sizeParam3 ^ 2 * (sizeParam3 * (1 + H)) := by gcongr
      nlinarith
    have hLogHtBound : 2 * (Height.logHeight (coefficientVector2 ![E, C B, C R] s) / finrank ℚ F) ≤ 6 * sizeParam3 ^ 3 * (1 + H) := by linarith
    have hMulLe := mul_le_mul_of_nonneg_left hLogHtBound hm0
    linarith
  have hbound : ∀ u, BoundedIntCombination x (derivativeSizeBound2 g s m) u →
      ht u ≤ (quinticConst g c : ℝ) * ((m : ℝ) + 1) * (1 + H + L) := by
    intro u hu
    refine (height_le_of_int_combination (one_le_derivativeSizeBound g s m) hk hu).trans ?_
    have hP : (quinticConst g c : ℝ) = 100 * sizeParam3 ^ 5 := by simp [quinticConst, hSizeDef4, hs]
    rw [hP]
    exact sum_errors_le_poly_bound hS1 hH hLNonneg34 hm0 hc1 hLogLe hc3
  refine ⟨iteratedDerivativeNumerator B R E A m, B ^ (m + 1) * R ^ m, mul_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ hRBound), ?_, ?_,
    fun i j => ?_, fun j => ?_, iterate_derivation_eq_eval hD hyEq hfe m⟩
  · exact degreeLe_of_le7 hConv4 (linear_le_sizeConst_mul_succ g c m)
  · have := hQDeg12.2 0
    rw [coeff_C_zero] at this
    exact this.trans (linear_le_sizeConst_mul_succ g c m)
  · exact hbound _ (hPart10 i j)
  · have := hQ 0 j
    rw [coeff_C_zero] at this
    exact hbound _ this

end ArithmeticResults.Curves2
