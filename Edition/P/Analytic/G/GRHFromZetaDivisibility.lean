/- Reading edition
Deduces the Riemann hypothesis for a Hecke L-function from the internal extended Riemann
hypothesis whenever the character divides some Dedekind zeta function analytically.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeLFunctionDividesDedekindZeta

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem satisfiesGRH_of_dividesDedekindZeta (hERH : internalERH) {K : Type} [Field K] [NumberField K]
    {c : HeckeCharacter K} {M : Type} [Field M] [NumberField M] (h : dividesDedekindZeta c M) : c.satisfiesGRH := by
  obtain ⟨f, E, g, hf, hE, hg, hfeq, hESpec, hGSpec⟩ := h
  obtain ⟨Z, hZProp, hZEq, hZeroSet⟩ := hERH M
  refine ⟨f, hf, hfeq, ?_⟩
  intro s hs hProdVanish
  have hF : Differentiable ℂ (fun t => f t * g t - E t * Z t) :=
    (hf.mul hg).sub (hE.mul hZProp)
  have hFa : AnalyticOnNhd ℂ (fun t => f t * g t - E t * Z t) Set.univ :=
    fun z _ => hF.analyticAt z
  have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {t : ℂ | 1 < t.re} := by norm_num
  have hEventuallyZero : (fun t => f t * g t - E t * Z t) =ᶠ[nhds (2 : ℂ)] 0 := by
    filter_upwards [hopen.mem_nhds h2] with t ht
    have ht' : 1 < t.re := ht
    simp only [Pi.zero_apply]
    rw [hZEq t ht', hGSpec t ht', sub_self]
  have hEqOnZero := hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) hEventuallyZero (Set.mem_univ s)
  simp only [Pi.zero_apply, hProdVanish, zero_mul, zero_sub, neg_eq_zero] at hEqOnZero
  have hZsZero : Z s = 0 := (mul_eq_zero.mp hEqOnZero).resolve_left (hESpec s hs)
  exact hZeroSet s hs hZsZero

end

end Deduction2.ZetaDivisibility
