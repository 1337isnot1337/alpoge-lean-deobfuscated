/- Reading edition
Combines analyticity inputs, finite cover sheet properties, and polynomial stability balls
by selecting local sections at points of the cover to prove a bundled property for
functions on a finite cover.
-/

import P.GeometricBounds.R.RegularSectionLipschitzBounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

theorem local_section_function_assembly : RegularDerivativesFromDegreeBalance := by
  intro hAux sh hBound n X _ U f hU hf
  classical
  choose r hr σ hσ hCenter4 using fun x (hx : x ∈ U.Ω) => exists_local_section_ball sh hU hx
  let D : Fin n → X → ℂ := fun j x =>
    if hx : x ∈ U.Ω then fderiv ℂ (f ∘ σ x hx) (U.p x) (Pi.single j 1) else 0
  have key : ∀ O τ, U.IsLocalSection O τ → ∀ ξ ∈ O, ∀ j, fderiv ℂ (f ∘ τ) ξ (Pi.single j 1) = D j (τ ξ) := by
    intro O τ hτ ξ hξ j
    obtain ⟨hm, hp⟩ := hτ.2.2 ξ hξ
    have he : τ =ᶠ[𝓝 ξ] σ _ hm := sections_eventuallyEq_of_eq sh hU hτ (hσ _ hm) hξ
      (by rw [hp]; exact mem_ball_self (hr _ hm)) (by have := hCenter4 _ hm; rw [hp] at this; exact this.symm)
    simp only [D, dite_eq_left hm, hp]
    rw [(he.fun_comp f).fderiv_eq]
  refine ⟨D, fun j => ?_, key⟩
  obtain ⟨a, c, hc, C, hC, hL⟩ := regular_section_weighted_lipschitz sh hBound hU (F := fun _ : Unit => f) fun _ => hf
  refine regular_of_distance_ratio_bound (a := a) (C := C) (fun O τ hτ => ?_) fun x hx => ?_
  · have han := (((hAux.holomorphicDiscAlgebra n O hτ.1).1 _ (hf.1 O τ hτ)).1.fderiv).differentiableOn
    exact (han.clm_apply (differentiableOn_const (Pi.single j 1))).congr fun ξ hξ => (key O τ hτ ξ hξ j).symm
  · have hρ : 0 < normalizedEvalNorm U.Δ (U.p x) := (distance_ratio_pos_iff _ _).2 (hU.2.1 x hx)
    have hPowPos := pow_pos hρ a
    have hs : 0 < min (r x hx) (c * normalizedEvalNorm U.Δ (U.p x)) := lt_min (hr x hx) (mul_pos hc hρ)
    have hL' := hL _ _ _ (isLocalSection_of_subset (hσ x hx) isOpen_ball (ball_subset_ball (min_le_left _ _)))
      (min_le_right _ _) ()
    have hb : ‖fderiv ℂ (f ∘ σ x hx) (U.p x)‖ ≤ C / normalizedEvalNorm U.Δ (U.p x) ^ a := by
      refine norm_fderiv_le_of_lip' ℂ (by positivity) ?_
      filter_upwards [ball_mem_nhds _ hs] with ζ hζ
      rw [div_mul_eq_mul_div, le_div_iff₀' hPowPos]
      exact hL' ζ hζ
    have h1 : ‖D j x‖ ≤ C / normalizedEvalNorm U.Δ (U.p x) ^ a := by
      simp only [D, dite_eq_left hx]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rwa [Pi.norm_single, norm_one, mul_one]
    rwa [le_div_iff₀' hPowPos] at h1

end ArithmeticCore.MilnorWood2.ChartCover2
