/- Reading edition
Shows projection coordinates are independent from the constant function on connected
covers, normalizes a leading scaled automorphism to multiplier one when projections agree,
and assembles the corresponding packaged statement.
-/

import P.GeometricBounds.Q.QuotientChartConstruction

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace LeadingScaledAuto
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V : BranchedDomain X n} {J : X → ℂ}

theorem indep_proj_one (sh : BranchedDomainBasicProperties) (hU : U.IsConnectedFiniteCover) : U.Indep (fun i x => U.p x i) fun _ => 1 := by
  intro Q hQ
  obtain ⟨ξ, hξ⟩ := exists_eval_ne_zero_of_ne_zero (mul_ne_zero hU.1.1 hQ)
  rw [map_mul] at hξ
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hcard := (sh n X U hU.1).2.1
  have hpos : 0 < (U.stableLead ξ).ncard := by
    rw [hcard ξ (left_ne_zero_of_mul hξ), ← hcard _ (hU.1.2.1 x₀ hx₀)]
    exact (ncard_pos (hU.1.2.2.2 _)).2 ⟨x₀, hx₀, rfl⟩
  obtain ⟨x, hx, hp⟩ := nonempty_of_ncard_ne_zero hpos.ne'
  refine ⟨x, hx, one_ne_zero, ?_⟩
  simp only [div_one]
  exact (show U.p x = ξ from hp) ▸ right_ne_zero_of_mul hξ

theorem leadingScaledAuto_one_of_proj_eq (h : U.IsLeadingScaledAuto V J) (hp : V.p = U.p) : U.IsLeadingScaledAuto V 1 := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, regular_const 1, fun _ _ => one_ne_zero, fun O σ hσ ξ hξ _ => ?_⟩
  have : V.p ∘ σ =ᶠ[𝓝 ξ] id := by
    filter_upwards [hσ.1.mem_nhds hξ] with ζ hζ
    rw [hp]
    exact (hσ.2.2 ζ hζ).2
  rw [this.fderiv_eq, fderiv_id]
  exact LinearMap.det_id

end LeadingScaledAuto

theorem leading_scaled_auto_holds : CoordinateChangeFromDerivatives := by
  intro k sh hShift al pa n X _ U g hU hg g₀
  refine ⟨?_, fun f h hf hh hi => ?_⟩
  · obtain ⟨V, J, hV, hp, hNonzero⟩ := LeadingScaledAuto.exists_quotient_chart_avoiding_zeros k.holomorphicDiscAlgebra sh hShift al pa hU hg g₀
      (fun i => by simpa only [MvPolynomial.eval_X] using regular_eval_proj (U := U) (MvPolynomial.X i))
      (regular_const 1) (LeadingScaledAuto.indep_proj_one sh hU)
    have hp' : V.p = U.p := by simpa only [div_one] using hp
    exact ⟨V, LeadingScaledAuto.leadingScaledAuto_one_of_proj_eq hV hp', hp', fun x hx => (hNonzero x hx).1⟩
  · obtain ⟨V, J, hV, hp, hNonzero⟩ := LeadingScaledAuto.exists_quotient_chart_avoiding_zeros k.holomorphicDiscAlgebra sh hShift al pa hU hg g₀ hf hh hi
    exact ⟨V, J, hV, fun x hx => ⟨(hNonzero x hx).1, (hNonzero x hx).2, fun i => by rw [hp]⟩⟩

end ArithmeticCore.MilnorWood2.ChartCover2
