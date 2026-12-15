/- Reading edition
Identifies the coefficient L-series of a weight-two cusp form with its modular L-function
and proves entire continuation with a normalized Mellin integral formula.
-/

module
public import P.Consequences.E.EllipticLSeriesAndRegulatorBoundCriteria
import Mathlib.NumberTheory.ModularForms.LFunction

public section

namespace ArithmeticResults

open UpperHalfPlane CongruenceSubgroup Complex Real

private lemma two_div_gamma_complex (s : ℂ) : 2 / Gammaℂ s = (2 * π : ℂ) ^ s / Gamma s := by
  rw [Gammaℂ_def, cpow_neg]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

private lemma lseries_eq_modular_form_l {M : ℕ} [NeZero M] (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (ha : hasIntegralQCoefficients f a) {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => (a n : ℂ)) s = ModularForm.L (by norm_num : (0 : ℤ) < 2) f s := by
  have hs' : ((2 : ℤ) : ℝ) / 2 + 1 < s.re := by norm_num; linarith
  have hsum := CuspForm.hasSum_L (by norm_num : (0 : ℤ) < 2) f hs'
  simp only [strictWidthInfty_Gamma0, ofReal_one, one_cpow, one_mul] at hsum
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  rw [LSeries, ← hsum.tsum_eq]
  congr 1
  funext n
  rw [LSeries.term_def, ha n]
  split_ifs with hn
  · subst hn
    simp [zero_cpow hs0]
  · rfl

theorem cusp_form_mellin_continuation : CuspFormMellinContinuation := by
  intro M f a hM ha
  have : NeZero M := ⟨by omega⟩
  have hk : (0 : ℤ) < 2 := by norm_num
  have hL : Differentiable ℂ (ModularForm.L hk f) := CuspForm.differentiable_L hk f
  refine ⟨⟨ModularForm.L hk f, hL, fun s hs => (lseries_eq_modular_form_l f a ha hs).symm⟩, ?_⟩
  intro G hG s
  have key : G = ModularForm.L hk f := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hG.1.analyticAt z)
      (fun z _ => hL.analyticAt z) (z₀ := 3) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℝ) < (3 : ℂ).re by norm_num)] with z hz
    rw [hG.2 z hz, lseries_eq_modular_form_l f a ha hz]
  refine ⟨((CuspForm.isStrongFEPair hk f).hasMellin s).1, ?_⟩
  rw [key, ModularForm.L, CuspForm.Λ_eq_mellin, two_div_gamma_complex, mul_comm]

end ArithmeticResults
