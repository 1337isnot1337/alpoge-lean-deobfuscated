/- Reading edition
Proves a valuation lower bound for the ratio determinant at primes larger than the degree,
using normalized orders, unit conditions, p-adic norm estimates and linearity of the
logarithmic derivative functional.
-/

import P.ExplicitBounds.L.LocalDeterminantFramework

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelPolynomials
open Polynomial NumberField IsDedekindDomain ProjectiveEstimates.LevelBounds

namespace LargePrimeDetBoundDeduction

section NumberFieldSection
variable {L : Type} [Field L] [NumberField L]

theorem valuation_mul3 (w : HeightOneSpectrum (𝓞 L)) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    Construction6.negLogValuation w (y * z) = Construction6.negLogValuation w y + Construction6.negLogValuation w z := by
  unfold Construction6.negLogValuation
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

theorem valuation_natCast_pos2 {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : Construction6.LiesAbovePrime w q) :
    0 < Construction6.negLogValuation w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have hNonzero : w.valuation L (q : L) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)
  have h := (WithZero.log_lt_log hNonzero one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold Construction6.negLogValuation
  omega

theorem normOrder_q_mul {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : Construction6.LiesAbovePrime w q) {y : L}
    (hy : y ≠ 0) :
    Construction6.normalizedOrder w q ((q : L) * y) = 1 + Construction6.normalizedOrder w q y := by
  have hqNe : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have h : (0 : ℝ) < Construction6.negLogValuation w (q : L) := by exact_mod_cast valuation_natCast_pos2 hq
  unfold Construction6.normalizedOrder
  rw [valuation_mul3 w hqNe hy]
  push_cast
  field_simp

theorem normOrder_eq_zero_of_unit {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h : w.valuation L y = 1) :
    Construction6.normalizedOrder w q y = 0 := by
  simp [Construction6.normalizedOrder, Construction6.negLogValuation, h]

theorem truncatedOrder_zero_of_units {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h₀ : w.valuation L y = 1)
    (h₁ : w.valuation L (1 - y) = 1) : Construction6.localValuationContribution (Construction6.normalizedOrder w q) y = 0 :=
        by
  simp [Construction6.localValuationContribution, normOrder_eq_zero_of_unit q h₀, normOrder_eq_zero_of_unit q h₁]

theorem valuation_eq_one_of_places_match {F : Type} [Field F] [NumberField F] (ψ : F →ₐ[ℚ] L)
    (P : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 L)) (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F}
    (hy : P.valuation F y = 1) : w.valuation L (ψ y) = 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have h₁ : 1 ≤ w.valuation L (ψ y) := not_lt.1 fun h => (hP y).2 h |>.ne hy
  have h₂ : 1 ≤ w.valuation L (ψ y⁻¹) :=
      not_lt.1 fun h => (hP y⁻¹).2 h |>.ne (by rw [map_inv₀, hy, inv_one])
  have h₃ : w.valuation L (ψ y) * w.valuation L (ψ y⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hy0, map_one, map_one]
  exact le_antisymm (h₃ ▸ le_mul_of_one_le_right' h₂) h₁

end NumberFieldSection

theorem localCorrection_nonneg {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ)
    (x₀ : F) :
    0 ≤ localCorrection P q x₀ := by
  unfold localCorrection
  split_ifs
  · have h : (1 : ℝ) / (Construction6.negLogValuation P (q : F) : ℝ) ≤ 1 := by
      rcases le_or_gt (Construction6.negLogValuation P (q : F)) 0 with h | h
      · exact (div_nonpos_of_nonneg_of_nonpos zero_le_one (by exact_mod_cast h)).trans zero_le_one
      · rw [div_le_one (by exact_mod_cast h)]
        exact_mod_cast h
    linarith
  · exact zero_le_one

section Padic
variable {q : ℕ} [Fact q.Prime]

theorem padicNorm_le_one {t : ℚ} (ht : 0 ≤ padicValRat q t) : padicNorm q t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | h
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero h]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt.le)
        (neg_nonpos.2 ht)

theorem padicNorm_q_mul_lt_one {t : ℚ} (ht : 0 ≤ padicValRat q t) :
    padicNorm q (q * t) < 1 := by
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime]
  have h₁ := padicNorm_le_one (q := q) ht
  have h₂ : (q : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)
  exact (mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg q)) h₁).trans_lt h₂

end Padic

theorem logDeriv_linear_comb {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) : logDerivDirection t (fun l => ∑ b, c b * v b l) f = ∑ b,
        c b * logDerivDirection t (v b) f := by
  unfold logDerivDirection
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem logDeriv_smul2 {d : ℕ} (t u : Fin d → ℚ) (r : ℚ) (f : MvPolynomial (Fin d) ℚ) :
    logDerivDirection t (r • u) f = r * logDerivDirection t u f := by
  unfold logDerivDirection
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem logDeriv_matrix_mul {d s : ℕ} {ι : Type} (t : Fin d → ℚ) (C' : Matrix (Fin s) (Fin s) ℚ)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ)
    (f : MvPolynomial (Fin d) ℚ) (l : ι)
    (hl : ∀ b, V b l / x l = logDerivDirection t (v b) f) (a : Fin s) :
    logDerivDirection t ((C' * v) a) f = (C' * V) a l / x l := by
  have h : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  rw [h, logDeriv_linear_comb]
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc, hl]

end LargePrimeDetBoundDeduction

open LargePrimeDetBoundDeduction in
theorem large_prime_det_order_bound : LargePrimeDetBoundDeduction := by
  intro hProdAux hSL hMSq hPIn hStandard F L ι _ _ _ _ d s e x₀ v x V ψ P w q C hG hw hqAux hP hValAux hC hrows
  obtain ⟨hd, hx0, hx1, -, hGProp, hsym⟩ := hG
  rcases s with _ | n
  · simp [Construction6.normalizedOrder, Construction6.negLogValuation]
  have : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨C', a₀, hAuxMatrix, ⟨c, hc, hcEq⟩, hint⟩ := hProdAux ι n q x V C hw.1 hrows
  have hDetEq : (ratioMatrix x₀ ψ (C * v)).det = (ratioMatrix x₀ ψ (C' * v)).det := by
    rw [hMSq, hMSq, hAuxMatrix]
  have hDetNe : (ratioMatrix x₀ ψ (C' * v)).det ≠ 0 := by
    rw [hMSq, hAuxMatrix]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) hValAux
  have hsum : ∑ a, ∑ a', (if a = a₀ then localCorrection (P a') q x₀ else 0) = ∑ a',
      localCorrection (P a') q x₀ := by
    rw [Finset.sum_comm]
    simp
  rw [hDetEq, Finset.sum_sub_distrib, ← hsum]
  refine hStandard L w q (n + 1) _
      (fun a' => Construction6.localValuationContribution (Construction6.normalizedOrder w q) (ψ a' x₀))
    (fun a a' => if a = a₀ then localCorrection (P a') q x₀ else 0) hw
    (fun a a' => by split_ifs; exacts [localCorrection_nonneg _ _ _, le_rfl]) ?_ hDetNe
  intro a a' hNonzero
  simp only [ratioMatrix, Matrix.of_apply] at hNonzero ⊢
  have hResNe : LevelBounds.rootVariation x₀ ((C' * v) a) ≠ 0 := fun h => hNonzero (by rw [h, map_zero])
  have hMulApply : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  split_ifs with ha
  ·
    rw [← ha] at hcEq
    have hResZero : LevelBounds.rootVariation x₀ (0 : Fin d → ℚ) = 0 := by simpa using hSL F d x₀ 1 0 0
    have hResSmul : LevelBounds.rootVariation x₀ ((q : ℚ) • (C' * v) a) = (q : F) * LevelBounds.rootVariation x₀ ((C' * v) a) := by
      simpa [hResZero] using hSL F d x₀ q ((C' * v) a) 0
    have hψ : ψ a' (LevelBounds.rootVariation x₀ ((q : ℚ) • (C' * v) a)) = (q : L) * ψ a' (LevelBounds.rootVariation x₀ ((C' *
        v) a)) := by
      rw [hResSmul, map_mul, map_natCast]
    have hResSmulNe : LevelBounds.rootVariation x₀ ((q : ℚ) • (C' * v) a) ≠ 0 := by
      rw [hResSmul]
      exact mul_ne_zero (Nat.cast_ne_zero.2 hw.1.ne_zero) hResNe
    have hValEq : Construction6.normalizedOrder w q (ψ a' (LevelBounds.rootVariation x₀ ((q : ℚ) • (C' * v) a))) =
        1 + Construction6.normalizedOrder w q (ψ a' (LevelBounds.rootVariation x₀ ((C' * v) a))) := by
      rw [hψ, normOrder_q_mul hw hNonzero]
    obtain ⟨γ, hγ⟩ := hGProp ((q : ℚ) • C' a)
    have hu : (fun l => ∑ b, ((q : ℚ) • C' a) b * v b l) = (q : ℚ) • (C' * v) a := by
      funext l
      simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    rw [hu] at hγ
    have hcong : ∀ f ∈ rootInvariants (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.eval (Construction6.charpolyCoefficients d x₀) f ≠ 0 →
        padicNorm q (logDerivDirection (Construction6.charpolyCoefficients d x₀) ((q : ℚ) • (C' * v) a) f -
          (q * c) * padicValRat q (MvPolynomial.eval (Construction6.charpolyCoefficients d x₀) f)) < 1 := by
      intro f hf h0
      obtain ⟨l, hxl, hl⟩ := hsym f hf h0
      have hfac : ((d.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
      have hPadicEq : padicValRat q (x l) = padicValRat q (MvPolynomial.eval (Construction6.charpolyCoefficients d x₀)
          f) := by
        rw [hxl, padicValRat.mul (pow_ne_zero _ hfac) h0, padicValRat.pow, padicValRat.of_nat,
          padicValNat.eq_zero_of_not_dvd ((Nat.Prime.dvd_factorial hw.1).not.2 (by omega))]
        simp
      rw [logDeriv_smul2, logDeriv_matrix_mul _ C' v x V f l hl, ← hPadicEq]
      have h : (q : ℚ) * ((C' * V) a l / x l) - q * c * padicValRat q (x l) =
          q * ((C' * V) a l / x l - c * padicValRat q (x l)) := by ring
      rw [h]
      exact padicNorm_q_mul_lt_one (hcEq l)
    have hint' : ∀ f ∈ rootInvariants (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        padicNorm q (logDerivDirection (Construction6.charpolyCoefficients d x₀) ((q : ℚ) • (C' * v) a) f) ≤ 1 := by
      intro f hf
      by_cases h0 : MvPolynomial.eval (Construction6.charpolyCoefficients d x₀) f = 0
      · simp [logDerivDirection, h0]
      have hρ : padicNorm q ((q : ℚ) * c * padicValRat q
          (MvPolynomial.eval (Construction6.charpolyCoefficients d x₀) f)) ≤ 1 := by
        rw [padicNorm.mul]
        exact (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)).trans
            (padicNorm_le_one hc)
      calc padicNorm q (logDerivDirection (Construction6.charpolyCoefficients d x₀) ((q : ℚ) • (C' * v) a) f)
          = padicNorm q ((logDerivDirection (Construction6.charpolyCoefficients d x₀) ((q : ℚ) • (C' * v) a) f -
              (q * c) * padicValRat q (MvPolynomial.eval (Construction6.charpolyCoefficients d x₀) f)) +
              (q * c) * padicValRat q (MvPolynomial.eval (Construction6.charpolyCoefficients d x₀) f)) := by
                rw [sub_add_cancel]
        _ ≤ _ := padicNorm.nonarchimedean
        _ ≤ 1 := max_le (hcong f hf h0).le hρ
    have hValBound := hPIn F L (ψ a') w q d x₀ ((q : ℚ) • (C' * v) a) γ hd hw hx0 hx1 hγ hResSmulNe hint'
    unfold localCorrection
    split_ifs with hunit
    · have hw0 := valuation_eq_one_of_places_match (ψ a') (P a') w (hP a') hunit.1
      have hw1 : w.valuation L (1 - ψ a' x₀) = 1 := by
        rw [Valuation.map_sub_swap, ← map_one (ψ a'), ← map_sub]
        exact valuation_eq_one_of_places_match (ψ a') (P a') w (hP a') hunit.2
      rw [truncatedOrder_zero_of_units q hw0 hw1]
      have h := hValBound.2.2 hqAux ((q : ℚ) * c) (padicNorm_le_one hc) hcong hw0 (P a') (hP a')
      rw [hValEq] at h
      linarith
    · have h := hValBound.2.1 hqAux
      rw [hValEq] at h
      linarith
  ·
    obtain ⟨γ, hγ⟩ := hGProp (C' a)
    rw [← hMulApply] at hγ
    rw [sub_zero]
    refine (hPIn F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ hResNe ?_).2.1 hqAux
    intro f hf
    by_cases h0 : MvPolynomial.eval (Construction6.charpolyCoefficients d x₀) f = 0
    · simp [logDerivDirection, h0]
    obtain ⟨l, -, hl⟩ := hsym f hf h0
    rw [logDeriv_matrix_mul _ C' v x V f l hl]
    exact padicNorm_le_one (hint a ha l)

end ArithBounds.ProjectiveEstimates.LevelPolynomials
