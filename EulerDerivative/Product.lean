import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Original mathematics by Alpöge, Anonymous and Claude.
Project-zeros · P.M78042 · lines 143–166 · adapted.
-/

namespace EulerDerivative

open Filter Topology

/-- A local factorization suffices. No logarithm branch is needed. -/
theorem split {F E L : ℂ → ℂ} {L' s : ℂ} {t : ℕ} (hs : s ≠ 1)
    (hL : HasDerivAt L L' s) (hE : DifferentiableAt ℂ E s) (hne : E s ≠ 0)
    (hF : F =ᶠ[𝓝 s] fun z => (z - 1) ^ t * Complex.exp (L z)) :
    logDeriv (fun z => F z * E z) s = (t : ℂ) / (s - 1) + L' + logDeriv E s := by
  have linear : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
  have power := linear.differentiableAt.pow t
  have exponential := hL.cexp
  have hp : (s - 1) ^ t ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hs)
  have he := Complex.exp_ne_zero (L s)
  have hexp : logDeriv (fun z => Complex.exp (L z)) s = L' := by
    rw [logDeriv_apply, exponential.deriv]
    field_simp
  have hlin : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by
    rw [logDeriv_apply, linear.deriv]
  refine (logDeriv_congr_nhds (hF.mul (EventuallyEq.refl _ E))).eq_of_nhds.trans ?_
  change logDeriv (fun z => (z - 1) ^ t * Complex.exp (L z) * E z) s = _
  rw [logDeriv_fun_mul (f := fun z => (z - 1) ^ t * Complex.exp (L z)) (g := E) s
      (mul_ne_zero hp he) hne (power.mul exponential.differentiableAt) hE,
    logDeriv_fun_mul (f := fun z => (z - 1) ^ t) (g := fun z => Complex.exp (L z)) s
      hp he power exponential.differentiableAt,
    logDeriv_fun_pow linear.differentiableAt, hlin, hexp, mul_one_div]

/-- Recover the original statement for the trivial-character indicator. -/
theorem eulerProduct {F E L : ℂ → ℂ} {L' s : ℂ} {t : ℕ} (_ht : t = 0 ∨ t = 1) (hs : 1 < s.re)
    (hL : HasDerivAt L L' s) (hE : DifferentiableAt ℂ E s) (hne : E s ≠ 0)
    (hF : ∀ z : ℂ, 1 < z.re → F z = (z - 1) ^ t * Complex.exp (L z)) :
    deriv (fun z => F z * E z) s / (F s * E s) = (t : ℂ) / (s - 1) + L' + deriv E s / E s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  apply split hs1 hL hE hne
  exact (isOpen_lt continuous_const Complex.continuous_re).eventually_mem hs |>.mono hF

end EulerDerivative
