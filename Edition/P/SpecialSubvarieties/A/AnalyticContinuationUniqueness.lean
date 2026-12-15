/- Reading edition
Uses the identity principle to show two functions holomorphic off a point, or on a half
plane Re s > σ, agree everywhere there once they agree for Re s > 1.
-/

import Mathlib

namespace Deduction2

namespace PairBounds2

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem eq_off_point_of_eq_right_halfplane {F G : ℂ → ℂ} {a : ℂ}
    (hF : DifferentiableOn ℂ F {a}ᶜ) (hG : DifferentiableOn ℂ G {a}ᶜ)
    (h : ∀ s : ℂ, 1 < s.re → F s = G s) {s : ℂ} (hs : s ≠ a) : F s = G s := by
  have hU : IsOpen ({a}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({a}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) a).isPreconnected
  set z₀ : ℂ := ((max a.re 1 + 1 : ℝ) : ℂ) with hz₀
  have hZRe : z₀.re = max a.re 1 + 1 := by simp [hz₀]
  have hOneLtRe : 1 < z₀.re := by rw [hZRe]; linarith [le_max_right a.re 1]
  have hZNotA : z₀ ∈ ({a}ᶜ : Set ℂ) := by
    intro hmem
    have he : z₀ = a := hmem
    have : z₀.re = a.re := by rw [he]
    rw [hZRe] at this
    linarith [le_max_left a.re 1]
  have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hEventuallyEq10 : F =ᶠ[nhds z₀] G := Filter.eventually_of_mem (hopen.mem_nhds hOneLtRe) (fun w hw => h w hw)
  exact (hF.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd hU) hconn hZNotA hEventuallyEq10 hs

theorem eq_on_halfplane_of_eq_right_halfplane {F G : ℂ → ℂ} {σ : ℝ}
    (hF : DifferentiableOn ℂ F {s : ℂ | σ < s.re}) (hG : DifferentiableOn ℂ G {s : ℂ | σ < s.re})
    (h : ∀ s : ℂ, 1 < s.re → F s = G s) {s : ℂ} (hs : σ < s.re) : F s = G s := by
  have hU : IsOpen {w : ℂ | σ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {w : ℂ | σ < w.re} := (convex_halfSpace_re_gt σ).isPreconnected
  set z₀ : ℂ := ((max σ 1 + 1 : ℝ) : ℂ) with hz₀
  have hZRe : z₀.re = max σ 1 + 1 := by simp [hz₀]
  have hOneLtRe : 1 < z₀.re := by rw [hZRe]; linarith [le_max_right σ 1]
  have hZ0Mem : z₀ ∈ {w : ℂ | σ < w.re} := by
    show σ < z₀.re
    rw [hZRe]; linarith [le_max_left σ 1]
  have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hEventuallyEq10 : F =ᶠ[nhds z₀] G := Filter.eventually_of_mem (hopen.mem_nhds hOneLtRe) (fun w hw => h w hw)
  exact (hF.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd hU) hconn hZ0Mem hEventuallyEq10 hs

end PairBounds2

end Deduction2
