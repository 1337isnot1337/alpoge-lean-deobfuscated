/- Reading edition
Bounds the nonlinear logarithmic Euler terms and expresses a Dirichlet L-function on Re w
> 1 as the exponential of a prime series plus a holomorphic remainder.
-/

module

public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

namespace ZeroEstimates.FieldBounds

open Complex

namespace EulerLogRemainder

theorem galoisCharacter {N : ℕ} (χ : DirichletCharacter ℂ N) (p : Nat.Primes) {σ : ℝ} {w : ℂ}
    (hw : σ ≤ w.re) : ‖χ (p : ℕ) * (p : ℂ) ^ (-w)‖ ≤ (p : ℝ) ^ (-σ) := by
  rw [norm_mul, norm_natCast_cpow_of_pos p.prop.pos, neg_re]
  calc ‖χ (p : ℕ)‖ * (p : ℝ) ^ (-w.re) ≤ 1 * (p : ℝ) ^ (-w.re) := by
        gcongr; exact DirichletCharacter.norm_le_one χ _
    _ = (p : ℝ) ^ (-w.re) := one_mul _
    _ ≤ (p : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.prop.one_lt.le) (by linarith)

theorem prime_term_norm_le_two_rpow {N : ℕ} (χ : DirichletCharacter ℂ N) (p : Nat.Primes) {σ : ℝ}
    (hσ : 0 < σ) {w : ℂ} (hw : σ ≤ w.re) :
    ‖χ (p : ℕ) * (p : ℂ) ^ (-w)‖ ≤ (2 : ℝ) ^ (-σ) ∧ (2 : ℝ) ^ (-σ) < 1 := by
  refine ⟨(galoisCharacter χ p hw).trans ?_, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (by linarith)⟩
  exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast p.prop.two_le)
    (by linarith)

theorem log_euler_remainder_norm_le {N : ℕ} (χ : DirichletCharacter ℂ N) (p : Nat.Primes) {σ : ℝ}
    (hσ : 0 < σ) {w : ℂ} (hw : σ ≤ w.re) :
    ‖-log (1 - χ (p : ℕ) * (p : ℂ) ^ (-w)) - χ (p : ℕ) * (p : ℂ) ^ (-w)‖ ≤
      (p : ℝ) ^ (-2 * σ) * ((1 - (2 : ℝ) ^ (-σ))⁻¹ / 2) := by
  set x := χ (p : ℕ) * (p : ℂ) ^ (-w) with hxDef
  have hp : (0 : ℝ) < p := by exact_mod_cast p.prop.pos
  have hx : ‖x‖ ≤ (p : ℝ) ^ (-σ) := galoisCharacter χ p hw
  obtain ⟨hx2, h1⟩ := prime_term_norm_le_two_rpow χ p hσ hw
  have hx1 : ‖-x‖ < 1 := by rw [norm_neg]; linarith
  have key := Complex.norm_log_one_add_sub_self_le hx1
  have heq : -log (1 - x) - x = -(log (1 + -x) - -x) := by
    rw [← sub_eq_add_neg]; ring
  rw [heq, norm_neg]
  refine key.trans ?_
  rw [norm_neg]
  have hsq : ‖x‖ ^ 2 ≤ (p : ℝ) ^ (-2 * σ) := by
    have h' : (p : ℝ) ^ (-2 * σ) = ((p : ℝ) ^ (-σ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; ring_nf
    rw [h']
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hinv : (1 - ‖x‖)⁻¹ ≤ (1 - (2 : ℝ) ^ (-σ))⁻¹ :=
    inv_anti₀ (by linarith) (by linarith)
  have hm := mul_le_mul hsq hinv (inv_nonneg.mpr (by linarith)) (by positivity)
  calc ‖x‖ ^ 2 * (1 - ‖x‖)⁻¹ / 2 ≤ (p : ℝ) ^ (-2 * σ) * (1 - (2 : ℝ) ^ (-σ))⁻¹ / 2 :=
        div_le_div_of_nonneg_right hm (by norm_num)
    _ = (p : ℝ) ^ (-2 * σ) * ((1 - (2 : ℝ) ^ (-σ))⁻¹ / 2) := by ring

theorem log_euler_remainder_differentiable_at {N : ℕ} (χ : DirichletCharacter ℂ N) (p : Nat.Primes) {w : ℂ}
    (hw : 0 < w.re) :
    DifferentiableAt ℂ
      (fun v : ℂ ↦ -log (1 - χ (p : ℕ) * (p : ℂ) ^ (-v)) - χ (p : ℕ) * (p : ℂ) ^ (-v)) w := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have hc : DifferentiableAt ℂ (fun v : ℂ ↦ χ (p : ℕ) * (p : ℂ) ^ (-v)) w :=
    (differentiableAt_id.neg.const_cpow (Or.inl hp0)).const_mul _
  have hMemSlitPlane : 1 - χ (p : ℕ) * (p : ℂ) ^ (-w) ∈ slitPlane := by
    rw [sub_eq_add_neg]
    refine mem_slitPlane_of_norm_lt_one ?_
    rw [norm_neg]
    obtain ⟨h2, h1⟩ := prime_term_norm_le_two_rpow χ p (σ := w.re) hw le_rfl
    linarith
  exact ((hc.const_sub 1).clog hMemSlitPlane).neg.sub hc

end EulerLogRemainder

open EulerLogRemainder in
theorem lfunction_exp_prime_sum_add_holomorphic {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      χ.LFunction w = exp ((∑' p : Nat.Primes, χ (p : ℕ) * (p : ℂ) ^ (-w)) + h w) := by
  refine ⟨fun w ↦ ∑' p : Nat.Primes,
    (-log (1 - χ (p : ℕ) * (p : ℂ) ^ (-w)) - χ (p : ℕ) * (p : ℂ) ^ (-w)), ?_, ?_⟩
  · intro point hw0
    simp only [Set.mem_ofPred_eq] at hw0
    have hσ : 1 / 2 < (1 / 2 + point.re) / 2 := by linarith
    have hMidpointLtRe : (1 / 2 + point.re) / 2 < point.re := by linarith
    have hU : IsOpen {w : ℂ | (1 / 2 + point.re) / 2 < w.re} :=
      isOpen_lt continuous_const continuous_re
    have hsum : Summable (fun p : Nat.Primes ↦
        (p : ℝ) ^ (-2 * ((1 / 2 + point.re) / 2)) *
          ((1 - (2 : ℝ) ^ (-((1 / 2 + point.re) / 2)))⁻¹ / 2)) :=
      (Nat.Primes.summable_rpow.mpr (by linarith)).mul_right _
    have hd := differentiableOn_tsum_of_summable_norm hsum
      (fun p w hw ↦ (log_euler_remainder_differentiable_at χ p (by
        simp only [Set.mem_ofPred_eq] at hw; linarith)).differentiableWithinAt)
      hU (fun p w hw ↦ log_euler_remainder_norm_le χ p (by linarith) (le_of_lt hw))
    exact (hd.differentiableAt (hU.mem_nhds hMidpointLtRe)).differentiableWithinAt
  · intro w hw
    have hw0 : 0 < w.re := by linarith
    have hs1 : Summable (fun p : Nat.Primes ↦ χ (p : ℕ) * (p : ℂ) ^ (-w)) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun p ↦ galoisCharacter χ p le_rfl) (Nat.Primes.summable_rpow.mpr (by linarith)))
    have hLogRemainderSummable : Summable (fun p : Nat.Primes ↦
        -log (1 - χ (p : ℕ) * (p : ℂ) ^ (-w)) - χ (p : ℕ) * (p : ℂ) ^ (-w)) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun p ↦ log_euler_remainder_norm_le χ p hw0 le_rfl)
        ((Nat.Primes.summable_rpow.mpr (by linarith)).mul_right _))
    rw [DirichletCharacter.LFunction_eq_LSeries χ hw,
      ← DirichletCharacter.LSeries_eulerProduct_exp_log χ hw]
    congr 1
    rw [← (hs1.hasSum.add hLogRemainderSummable.hasSum).tsum_eq]
    exact tsum_congr fun p ↦ by ring

end ZeroEstimates.FieldBounds
