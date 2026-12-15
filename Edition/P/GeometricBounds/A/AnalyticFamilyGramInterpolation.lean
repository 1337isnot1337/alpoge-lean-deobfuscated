/- Reading edition
Combines family lifting and Gram interpolation to construct analytic coefficients
factoring fiber Gram determinants and expressing evaluations through powers of the second
coordinate on separable fibers.
-/

import P.GeometricBounds.H.HolomorphicLiftsOfFiltrationFamilies

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem exists_analytic_deformation_identity (cl : StandardFiltrationSpan) (hGrowth51 : GramInterpolationFormula) (fa : WeightedCopyFamily) {g k : ℕ} (d : ℕ) {C : ℂ → SaturatedFiltration ℂ g} {r : ℝ}
    (hr : (0 : ℂ) ∈ ball 0 r) (hd : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hWitness : ∀ s ∈ ball (0 : ℂ) r, (C s).order_nonpos_and_gap_encard_eq = (C 0).order_nonpos_and_gap_encard_eq ∧ (C s).IsStandard) (hk₀ : 0 < k) (hk : 2 * g ≤ k) (a : Fin k → ℂ)
    (h : Fin k → (C 0).ring) : ∃ (χ E : ℂ × ℂ → ℂ) (P : Fin k → Fin k → ℂ × ℂ → ℂ) (H : ℂ → Fin k → ℂ⸨X⸩),
      (∀ z : ℂ × ℂ, z.1 ∈ ball (0 : ℂ) r → AnalyticAt ℂ χ z ∧ AnalyticAt ℂ E z ∧ ∀ i j, AnalyticAt ℂ (P i j) z) ∧
      (∀ i, H 0 i = (h i).1) ∧ ∀ s ∈ ball (0 : ℂ) r, (∀ i, H s i ∈ (C s).ring) ∧
        ∀ (φ f : (C s).ring) (h' : Fin k → (C s).ring) (u : WeightedPlaneAndMonicCoefficients k d), φ.1 = shift (C s) k a →
          f.1 = (C s).f (k + 1) → (∀ i, (h' i).1 = H s i) → IsPlaneModel2 φ f u → ∀ T, (u.F T).Separable →
            traceGramDet φ h' T = (monicPolyOfCoeffs u.2).eval T * χ (s, T) ^ 2 ∧ E (s, T) ≠ 0 ∧
              ∀ x ∈ periodPoints2 φ T, ∀ i, E (s, T) * x (h' i) = ∑ j, P i j (s, T) * x f ^ (j : ℕ) := by
  classical
  obtain ⟨C₀, φ₀, f₀, h₀, hC₀, hφ, hf, hLinearAux, hmf, hh, hHeight, hHouseZero⟩ := exists_analytic_lift_family cl fa hr hd hWitness hk a h
  obtain ⟨c, -, hc⟩ := hGrowth51 g k d hk₀
  obtain ⟨I, E, P, hI⟩ := hc _ C₀ φ₀ f₀ h₀ hC₀ hφ hf hLinearAux hmf hh
  obtain ⟨polyI, hGI, hGISpec⟩ := exists_analytic_polynomial_eval I
  obtain ⟨polyE, hGE, hGESpec⟩ := exists_analytic_polynomial_eval E
  choose GP hDerivAnalytic hGMem8 using fun i j => exists_analytic_polynomial_eval (P i j)
  refine ⟨fun z => c * polyI z, polyE, GP,
    fun s i => if hs : s ∈ ball (0 : ℂ) r then (h₀ i).map (evalAtPoint ⟨s, hs⟩) else 0,
    fun z hz => ⟨analyticAt_const.mul (hGI z hz), hGE z hz, fun i j => hDerivAnalytic i j z hz⟩,
    fun i => (dite_eq_left hr).trans (hHouseZero i), fun s hs => ?_⟩
  obtain ⟨hC, hHeightLe, hHeightSpec⟩ := hHeight ⟨s, hs⟩
  have hIs := hI (evalAtPoint ⟨s, hs⟩)
  have hmem := ((cl g _ C₀ hC₀).2.2.2.2 ℂ (evalAtPoint ⟨s, hs⟩)).2
  rw [hC] at hIs hmem
  simp only [dite_eq_left hs]
  refine ⟨fun i => hmem _ (hh i), fun φ f h' u e₁ e₂ e₃ hu T hT => ?_⟩
  simp only [hGISpec ⟨s, hs⟩, hGESpec ⟨s, hs⟩, fun i j => hGMem8 i j ⟨s, hs⟩]
  exact hIs φ f h' u (e₁.trans hHeightLe.symm) (e₂.trans hHeightSpec.symm) e₃ hu T hT

end ArithmeticCore.MilnorWood2.LaurentBasics
