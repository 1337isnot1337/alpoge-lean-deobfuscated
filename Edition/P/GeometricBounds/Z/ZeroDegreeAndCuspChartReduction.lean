/- Reading edition
Establishes that the zero function has degree zero on a finite cover and applies the
supplied estimate after choosing cusp charts.
-/

import P.GeometricBounds.S.SectionCountingStatements

noncomputable section

namespace ArithmeticCore.MilnorWood2.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic2 (ComplexVec normSq2)

theorem degree_zero_of_finiteCover (l : BoxEstimates) (X : Type) [TopologicalSpace X]
    (C : BranchedDomain X 1) (hC : C.IsFiniteCover) : C.degree3 0 = 0 := by
  set f : X → ℂ := fun x => MvPolynomial.eval (C.p x) (1 : MvPolynomial (Fin 1) ℂ) with hf
  have hFProp : C.IsRegularFunction f := (l.hData27 1 X C hC).1 1
  have hFNeZero : ∀ x ∈ C.Ω, f x ≠ 0 := fun x _ => by simp [f]
  have h := (l.degree X C hC).2.2.1 f hFProp hFNeZero
  have hLogNormSqZero : (fun x => Real.log (‖f x‖ ^ 2)) = (0 : X → ℝ) := by
    funext x
    simp [f]
  rwa [hLogNormSqZero] at h

theorem line_estimate_of_cusp_chart_estimate : AdjunctionImplication := by
  intro l hE X _ C B m hC hB hm
  obtain ⟨k, β, e, σ, r, hVertices⟩ := l.top_and_neg_decomposition X C hC
  have h1 := hE X C k β e σ r B m hC hVertices hB hm
  have h0 := hE X C k β e σ r 0 1 hC hVertices (l.hData27 1 X C hC).2.2.2.2.2.1 le_rfl
  have hz := degree_zero_of_finiteCover l X C hC
  have hα : (0 : X → ℝ) + ((1 : ℕ) : ℝ) • C.α = C.α := by simp
  rw [hα, hz] at h0
  simp only [BranchedDomain.genus2]
  push_cast at h0 ⊢
  linarith

end ArithmeticCore.MilnorWood2.Count2
