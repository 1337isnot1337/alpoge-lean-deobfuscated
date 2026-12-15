/- Reading edition
Bounds a derivation on polynomial expressions in a unit z by the Gauss norm, starting from
monomials and integer multiples.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

private theorem val_nsmul_le2 (w : Valuation F ℝ≥0) (x : F) (n : ℕ) : w (n • x) ≤ w x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    exact (w.map_add _ _).trans (max_le ih le_rfl)

private theorem val_derivation_monomial_le (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F)
    (hValZ2 : w z = 1) (hc : ∀ c, w (a (algebraMap Ω F c)) ≤ b c) (hValAlg : ∀ c, w (algebraMap Ω F c) = b c)
    (hz : w (a z) ≤ 1) (c : Ω) (k : ℕ) :
    w (a (algebraMap Ω F c * z ^ k)) ≤ b c := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · rw [w.map_mul, hValAlg]
    calc b c * w (k • (z ^ (k - 1) * a z)) ≤ b c * w (z ^ (k - 1) * a z) :=
          by gcongr; exact val_nsmul_le2 w _ k
      _ ≤ b c * 1 := by
          gcongr
          rw [w.map_mul, w.map_pow, hValZ2, one_pow, one_mul]
          exact hz
      _ = b c := mul_one _
  · rw [w.map_mul, w.map_pow, hValZ2, one_pow, one_mul]
    exact hc c

private theorem val_derivation_aeval_le (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F)
    (hValZ2 : w z = 1) (hc : ∀ c, w (a (algebraMap Ω F c)) ≤ b c) (hValAlg : ∀ c, w (algebraMap Ω F c) = b c)
    (hz : w (a z) ≤ 1) (p : Polynomial Ω) :
    w (a (aeval z p)) ≤ gaussNorm2 b p := by
  rw [aeval_eq_sum_range, map_sum]
  refine w.map_sum_le fun k _ => ?_
  rw [Algebra.smul_def]
  refine (val_derivation_monomial_le b w z a hValZ2 hc hValAlg hz _ k).trans ?_
  by_cases hk : k ∈ p.support
  · exact Finset.le_sup (f := fun k => b (p.coeff k)) hk
  · rw [Polynomial.notMem_support_iff.mp hk, map_zero]
    exact zero_le

theorem derivation_bound_holds : DerivationBoundRationalStep := by
  intro _ hAux L Ω F _ _ _ _ _ b hb w z a hG hc hz r
  have hValAlg : ∀ c, w (algebraMap Ω F c) = b c := fun c => (hG c).1
  have hValZ2 : w z = 1 := by simpa using (hG 0).2
  obtain ⟨hFirstPart, -, hfr⟩ := hAux L Ω F b hb w z hG
  obtain ⟨p, q, hq, hpq⟩ := hfr Unit fun _ => r
  obtain ⟨hwr, hrq⟩ := hpq ()
  have hwq : w (aeval z q) = 1 := (hFirstPart q).trans hq
  have hD := congrArg a hrq
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hD
  have hsplit : aeval z q * a (r : F) = a (aeval z (p ())) - (r : F) * a (aeval z q) := by
    rw [← hD]; ring
  have hle : w (aeval z q * a (r : F)) ≤ w (r : F) := by
    rw [hsplit]
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [hwr]
      exact val_derivation_aeval_le b w z a hValZ2 hc hValAlg hz (p ())
    · rw [w.map_mul]
      calc w (r : F) * w (a (aeval z q)) ≤ w (r : F) * gaussNorm2 b q :=
            by gcongr; exact val_derivation_aeval_le b w z a hValZ2 hc hValAlg hz q
        _ = w (r : F) := by rw [hq, mul_one]
  rwa [w.map_mul, hwq, one_mul] at hle

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
