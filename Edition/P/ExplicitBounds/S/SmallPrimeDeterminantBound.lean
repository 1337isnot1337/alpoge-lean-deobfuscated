/- Reading edition
Proves a valuation lower bound for the ratio determinant at small primes, using p-adic
bounds on scaled logarithmic derivatives and additivity of normalized orders.
-/

import P.ExplicitBounds.L.LocalDeterminantFramework

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelPolynomials
open Polynomial NumberField IsDedekindDomain ProjectiveEstimates.LevelBounds

namespace SmallPrimeAssembly

theorem linear_in_second {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) :
    logDerivDirection t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * logDerivDirection t (v b) f := by
  simp only [logDerivDirection, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem padicNorm_le_one_of_nonneg {q : ℕ} [Fact q.Prime] {r : ℚ} (h : 0 ≤ padicValRat q r) :
    padicNorm q r ≤ 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero hr]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_le) (by omega)

theorem padicNorm_scaled_logDeriv_le_one {F ι : Type} [Field F] [NumberField F] {d s e : ℕ} {x₀ : F}
    {v : Matrix (Fin s) (Fin d) ℚ} {x : ι → ℚ} {V : Matrix (Fin s) ι ℚ} {q : ℕ} [Fact q.Prime]
    {C : Matrix (Fin s) (Fin s) ℚ} (hG : IsAdmissibleRatioData d s e x₀ v x V) (a : Fin s)
    (hC : PadicIntegralRow q x ((C * V) a)) :
    ∀ f ∈ rootInvariants (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      padicNorm q (logDerivDirection (Construction6.charpolyCoefficients d x₀) ((((q : ℚ) • C) * v) a) f) ≤ 1 := by
  intro f hf
  have hMulApply : (((q : ℚ) • C) * v) a = fun l' => ∑ b, ((q : ℚ) * C a b) * v b l' := by
    funext l'
    simp [Matrix.mul_apply, Matrix.smul_apply]
  rw [hMulApply, linear_in_second]
  by_cases h0 : MvPolynomial.eval (Construction6.charpolyCoefficients d x₀) f = 0
  · simp [logDerivDirection, h0]
  obtain ⟨l, -, hV⟩ := hG.2.2.2.2.2 f hf h0
  obtain ⟨c, hc, hl⟩ := hC
  have key : ∑ b, (q : ℚ) * C a b * logDerivDirection (Construction6.charpolyCoefficients d x₀) (v b) f =
      q * ((C * V) a l / x l - c * padicValRat q (x l)) + (q * c) * padicValRat q (x l) := by
    simp only [← hV, Matrix.mul_apply, Finset.sum_div]
    rw [mul_sub, Finset.mul_sum]
    ring_nf
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [key]
  refine padicNorm.nonarchimedean.trans (max_le ?_ ?_) <;> rw [padicNorm.mul]
  · have h1 := (padicNorm.padicNorm_p_lt_one_of_prime (p := q)).le
    have h2 := padicNorm_le_one_of_nonneg (hl l)
    nlinarith [padicNorm.nonneg (p := q) ((C * V) a l / x l - c * padicValRat q (x l))]
  · have h1 := padicNorm_le_one_of_nonneg hc
    have h2 := padicNorm.of_int (p := q) (padicValRat q (x l))
    nlinarith [padicNorm.nonneg (p := q) (q * c)]

theorem normOrder_mul {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (q : ℕ) {y z : L}
    (hy : y ≠ 0)
    (hz : z ≠ 0) : Construction6.normalizedOrder w q (y * z) = Construction6.normalizedOrder w q y +
        Construction6.normalizedOrder w q z := by
  unfold Construction6.normalizedOrder Construction6.negLogValuation
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  push_cast
  ring

theorem order_q_ne_zero {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ}
    (hw : Construction6.LiesAbovePrime w q) :
    Construction6.negLogValuation w (q : L) ≠ 0 := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  have hNonzero : w.valuation L (q : L) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hw.1.ne_zero)
  have h := (WithZero.log_lt_log hNonzero one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold Construction6.negLogValuation
  omega

theorem normOrder_q_pow {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {q : ℕ}
    (hw : Construction6.LiesAbovePrime w q) (s : ℕ) :
    Construction6.normalizedOrder w q ((q : L) ^ s) = s := by
  have h : (Construction6.negLogValuation w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (order_q_ne_zero hw)
  have hp : Construction6.negLogValuation w ((q : L) ^ s) = s * Construction6.negLogValuation w (q : L) := by
    unfold Construction6.negLogValuation
    rw [map_pow, WithZero.log_pow]
    ring
  unfold Construction6.normalizedOrder
  rw [hp]
  push_cast
  field_simp

end SmallPrimeAssembly

open SmallPrimeAssembly in
theorem small_prime_det_bound : SmallPrimeAssembly := by
  intro _ hMSq hPIn hStandard F L ι _ _ _ _ d s e x₀ v x V ψ w q C hG hw hMBound hC hPadicIntegralRows
  have : Fact q.Prime := ⟨hw.1⟩
  set K : ℝ := d * (padicValNat q d.factorial + Real.logb q (4 * d * 4 ^ d))
  set C' : Matrix (Fin s) (Fin s) ℚ := (q : ℚ) • C with hC'
  set N := ratioMatrix x₀ ψ (C' * v) with hN
  obtain ⟨hd, hx0, hx1, -, hPowNeZero, -⟩ := id hG
  have hq : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
  have hD0 : (ratioMatrix x₀ ψ (C * v)).det ≠ 0 := by
    rw [hMSq]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) hMBound
  have hDetEq : N.det = (q : L) ^ s * (ratioMatrix x₀ ψ (C * v)).det := by
    rw [hN, hMSq, hMSq, hC', Matrix.det_smul, Fintype.card_fin]
    push_cast
    ring
  have hentry : ∀ a a', N a a' ≠ 0 →
      Construction6.localValuationContribution (Construction6.normalizedOrder w q) (ψ a' x₀) - K - 0 ≤
          Construction6.normalizedOrder w q (N a a') := by
    intro a a' hNonzero
    have hCoordNeZero : LevelBounds.rootVariation x₀ ((C' * v) a) ≠ 0 := fun h0 => hNonzero (by simp [hN, ratioMatrix, h0])
    have hMulApply : (C' * v) a = fun l => ∑ b, C' a b * v b l := by
      funext l
      simp [Matrix.mul_apply]
    obtain ⟨γ, hγ⟩ := hPowNeZero (C' a)
    rw [← hMulApply] at hγ
    have hb := (hPIn F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ hCoordNeZero
      (padicNorm_scaled_logDeriv_le_one hG a (hPadicIntegralRows a))).1
    simpa [hN, ratioMatrix] using hb
  have hApply := hStandard L w q s N
      (fun a' => Construction6.localValuationContribution (Construction6.normalizedOrder w q) (ψ a' x₀) - K)
          (fun _ _ => 0) hw
    (fun _ _ => le_refl 0) hentry (by rw [hDetEq]; exact mul_ne_zero (pow_ne_zero _ hq) hD0)
  rw [hDetEq, normOrder_mul w q (pow_ne_zero _ hq) hD0, SmallPrimeAssembly.normOrder_q_pow hw] at hApply
  simp only [Finset.sum_const_zero, sub_zero, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hApply
  linarith

end ArithBounds.ProjectiveEstimates.LevelPolynomials
