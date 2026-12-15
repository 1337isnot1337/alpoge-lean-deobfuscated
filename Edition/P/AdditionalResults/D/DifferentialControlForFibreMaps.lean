/- Reading edition
Proves coordinatewise derivative and degree rules for combined maps and defines hypotheses
controlling target derivatives through bounded auxiliary functions.
-/

import Mathlib
import P.AdditionalResults.R.RegularFibreMultiplicityAndVolume
import P.AdditionalResults.L.LiftPathCompactBoundary
import P.AdditionalResults.F.FrameStabilityClosureProofs

set_option autoImplicit false

namespace GrowthBounds.RegularZeroBounds

open EffectiveZilberPink.K EffectiveZilberPink.K.ChartCalculus EffectiveZilberPink.K.AdjointBasics EffectiveZilberPink.K.FrameStability Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ BaseIndex2 μ ι : Type} [Fintype κ] [Fintype BaseIndex2] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

theorem fderiv_apply_coord {Φ : X → κ → ℝ} (h : DifferentiableAt ℝ Φ x) (ζ : X) (i : κ) :
    fderiv ℝ Φ x ζ i = fderiv ℝ (fun y => Φ y i) x ζ := by rw [fderiv_apply h]; rfl

theorem degree_bound_of_coord_bounds {X : Type} {C : LocalAlgebraicChart X} {d : ℕ} {F : X → κ → ℝ} (h : ∀ i, ArithmeticCompatibleForms C d fun x => F x i) : IsPolyMap C d F := fun l => by
  classical
  exact .congr (fun x _ => (l.toLinearMap.pi_apply_eq_sum_univ (F x)).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _))
    (chart_fn_finset_sum Finset.univ fun i => chart_fn_const_mul (h i) _)

theorem contDiffOn_sum_elim {H : X → BaseIndex2 → ℝ} {l : X → μ → ℝ} (h : ContDiffOn ℝ 1 H U) (h' : ContDiffOn ℝ 1 l U) :
    ContDiffOn ℝ 1 (fun x => Sum.elim (H x) (l x)) U :=
  contDiffOn_pi.2 (by rintro (i | i); exacts [contDiffOn_pi.1 h i, contDiffOn_pi.1 h' i])

theorem fderiv_sum_elim {H : X → BaseIndex2 → ℝ} {l : X → μ → ℝ} (h : DifferentiableAt ℝ H x) (h' : DifferentiableAt ℝ l x) (ζ : X) :
    fderiv ℝ (fun x => Sum.elim (H x) (l x)) x ζ = Sum.elim (fderiv ℝ H x ζ) (fderiv ℝ l x ζ) := funext fun i => by
  rw [fderiv_apply_coord (differentiableAt_pi.2 (by rintro (i | i); exacts [differentiableAt_pi.1 h i, differentiableAt_pi.1 h' i]))]
  rcases i with i | i
  exacts [(fderiv_apply_coord h ζ i).symm, (fderiv_apply_coord h' ζ i).symm]

structure ChartDerivativeBounds (C : LocalAlgebraicChart X) (M : ℕ) (ξ : X → X →L[ℝ] X) (l : X → μ → ℝ) (B : Set (μ → ℝ)) (ψ : ι → X → ℝ) (K : ℕ) : Prop where
  cd : ContDiffOn ℝ 1 l C.U
  exists_injective_frame : ∃ m : X → (μ → ℝ) →L[ℝ] μ → ℝ, (∀ x ∈ C.U, Injective (m x)) ∧ ∀ e, IsPolyMap C M fun x => m x (fderiv ℝ l x (ξ x e))
  right_base_of_compatible_forms : ∀ j, ArithmeticCompatibleForms C M (ψ j)
  hLocalBound26 : ∀ x ∈ C.U, l x ∈ B → (∀ j, |ψ j x| ≤ K) ∧
    ∀ a ζ, ∃ j, |fderiv ℝ (fun y => l y a) x ζ| ≤ K * |fderiv ℝ (ψ j) x ζ|

end GrowthBounds.RegularZeroBounds
