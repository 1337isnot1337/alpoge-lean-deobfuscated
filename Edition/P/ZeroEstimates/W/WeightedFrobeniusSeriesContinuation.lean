/- Reading edition
Combines summable Frobenius share series with arbitrary complex weights to obtain a
holomorphic continuation after subtracting the pole determined by the average weight.
-/

module

public import P.ZeroEstimates.F.FrobeniusShareSeriesContinuation
public import P.ZeroEstimates.P.PrimeSupportedDirichletSeries

@[expose] public section

namespace ZeroEstimates.FieldBounds.baseSupplementStatement

open NumberField

theorem summable_frobenius_log_prime_terms (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (c : L ≃ₐ[ℚ] L) {w : ℂ} (hw : 1 < w.re) :
    Summable (fun p : Nat.Primes => (frobeniusShare L c p * Real.log p : ℂ) * (p : ℂ) ^ (-w)) := by
  have hb : ∀ n, n.Prime → ‖(fun n => (frobeniusShare L c n : ℂ)) n‖ ≤ 1 := by
    intro n _
    have h0 := (frobeniusShare_isShare L).1 c n
    have h1 : frobeniusShare L c n ≤ ∑ c', frobeniusShare L c' n :=
      Finset.single_le_sum (fun c' _ => (frobeniusShare_isShare L).1 c' n) (Finset.mem_univ c)
    have h2 := (frobeniusShare_isShare L).2.1 n
    rw [Complex.norm_real, Real.norm_of_nonneg h0]
    linarith
  have hs := prime_logMul_lSeries_summable hb hw
  rw [logMul_prime_restriction] at hs
  refine (hs.comp_injective
    (Subtype.val_injective : Function.Injective (Subtype.val : Nat.Primes → ℕ))).congr
    fun p => ?_
  simp [Function.comp, LSeries.term_of_ne_zero p.2.ne_zero, primeRestriction, p.2, Complex.cpow_neg,
    div_eq_mul_inv]

end ZeroEstimates.FieldBounds.baseSupplementStatement

namespace ZeroEstimates.FieldBounds

open NumberField

theorem weighted_share_sum_sub_pole_extension (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → shareKernelBound (frobeniusShare L) (splitPrimes L) δ)
    (φ : (L ≃ₐ[ℚ] L) → ℂ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      G w = ∑' p : Nat.Primes,
          ((∑ c, φ c * (frobeniusShare L c p : ℂ)) * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) -
        (∑ c, φ c) / (Fintype.card (L ≃ₐ[ℚ] L) : ℂ) / (w - 1) := by
  choose u hu using fun c => frobenius_share_sum_sub_pole_extension L h c
  refine ⟨fun w => ∑ c, φ c * u c w, ?_, fun w hw => ?_⟩
  · exact DifferentiableOn.fun_sum fun c _ => (hu c).1.const_mul (φ c)
  · have e1 : ∑ c, φ c * (1 / (Fintype.card (L ≃ₐ[ℚ] L) : ℂ) / (w - 1)) =
        (∑ c, φ c) / (Fintype.card (L ≃ₐ[ℚ] L) : ℂ) / (w - 1) := by
      rw [← Finset.sum_mul]
      ring
    have e2 : ∑ c, φ c * ∑' p : Nat.Primes,
          (frobeniusShare L c p * Real.log p : ℂ) * (p : ℂ) ^ (-w) =
        ∑' p : Nat.Primes,
          ((∑ c, φ c * (frobeniusShare L c p : ℂ)) * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) := by
      simp_rw [← tsum_mul_left]
      rw [← Summable.tsum_finsetSum fun c _ =>
        (baseSupplementStatement.summable_frobenius_log_prime_terms L c hw).mul_left (φ c)]
      refine tsum_congr fun p => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    simp only [fun c => (hu c).2 w hw, mul_sub, Finset.sum_sub_distrib, e1, e2]

end ZeroEstimates.FieldBounds
