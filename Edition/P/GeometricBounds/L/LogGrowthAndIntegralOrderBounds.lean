/- Reading edition
Combines logarithmic growth estimates along cusp charts with an integer rounding argument
to obtain the stated comparison under the supplied mass hypothesis.
-/

import P.GeometricBounds.S.SectionCountingStatements

noncomputable section

namespace ArithmeticCore.MilnorWood2.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic2 (ComplexVec normSq2)

namespace log_growth_comparison_of_cusp_bounds

theorem growthOrder_nonpos_of_bddBelow {X : Type} (Ω : Set X) (σ : ℂ → X) (θ : X → ℝ) (t K : ℝ)
    (hEventually62 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ s ∈ Ω) (hK : ∀ x ∈ Ω, 0 ≤ θ x + K)
    (ht : HasLogGrowth σ θ t) : t ≤ 0 := by
  by_contra h
  replace h := not_le.mp h
  obtain ⟨c, hc⟩ := ht
  have hLogNormBot : Tendsto (fun s : ℂ => Real.log (‖s‖ ^ 2)) (𝓝[≠] (0 : ℂ)) atBot := by
    simp_rw [Real.log_pow]
    push_cast
    exact (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot two_pos
  obtain ⟨s, hs1, hsAbs2, hsSpec⟩ :=
    ((hLogNormBot.eventually_lt_atBot ((-K - c - 1) / t)).and (hc.and hEventually62)).exists
  have h1 := (lt_div_iff₀ h).mp hs1
  have h2 := (abs_le.mp hsAbs2).2
  have h3 := hK _ hsSpec
  nlinarith

theorem growthOrder_sub_smul {X : Type} (σ : ℂ → X) (κ θ : X → ℝ) (a t ε : ℝ) (hκ : HasLogGrowth σ κ a)
    (hθ : HasLogGrowth σ θ t) : HasLogGrowth σ (fun x => κ x - ε * θ x) (a - ε * t) := by
  obtain ⟨c1, h1⟩ := hκ
  obtain ⟨c2, h2⟩ := hθ
  refine ⟨c1 + |ε| * c2, ?_⟩
  filter_upwards [h1, h2] with s hs1 hsAbs2
  have e : κ (σ s) - ε * θ (σ s) - (a - ε * t) * Real.log (‖s‖ ^ 2) =
      (κ (σ s) - a * Real.log (‖s‖ ^ 2)) - ε * (θ (σ s) - t * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  calc _ ≤ |κ (σ s) - a * Real.log (‖s‖ ^ 2)| + |ε * (θ (σ s) - t * Real.log (‖s‖ ^ 2))| :=
        abs_sub _ _
    _ ≤ c1 + |ε| * c2 := by rw [abs_mul]; gcongr

theorem scaled_order_le_of_neg_one_lt (a t o : ℤ) (ε : ℝ) (ht : t ≤ 0)
    (h : -1 < (a : ℝ) - ε * t + o) : (1 + ε) * (t : ℝ) ≤ (a : ℝ) + o := by
  rcases lt_or_eq_of_le ht with ht' | ht'
  · have h1 : t ≤ 0 - 1 := Int.le_sub_one_of_lt ht'
    have h2 : (t : ℝ) ≤ -1 := by exact_mod_cast h1
    nlinarith
  · subst ht'
    have h1 : (-1 : ℝ) < ((a + o : ℤ) : ℝ) := by push_cast; simpa using h
    have h2 : (-1 : ℤ) < a + o := by exact_mod_cast h1
    have h3 : (0 : ℤ) ≤ a + o := by omega
    have h4 : (0 : ℝ) ≤ ((a + o : ℤ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    simpa using h4

end log_growth_comparison_of_cusp_bounds

theorem log_growth_comparison_of_cusp_bounds : RationalExtensionImplication := by
  intro l hRatioBound hChartInv X _ C κ θ ε hC hκ hθ hTheta hε hMass
  obtain ⟨k, β, e, σ, r, hE⟩ := l.top_and_neg_decomposition X C hC
  obtain ⟨hr, -, hESpec, -⟩ := id hE
  obtain ⟨-, -, hInt, -, hIntAux, -, -⟩ := l.restrictAux X C k β e σ r hC hE
  obtain ⟨-, -, -, -, -, hRegularPart, -, -, hPairBound⟩ := l.hData27 1 X C hC
  obtain ⟨hDegFirst, -, -, -, hDegLast⟩ := l.degree X C hC
  have hNonvanish : ∀ φ, C.IsDifferenceOfLogWeights φ → C.IsAdmissibleFunction φ := by
    rintro φ ⟨B, B', hB, hB', rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have hPairKappa := (hPairBound κ (hNonvanish κ hκ)).1
  have hPairTheta := (hPairBound θ (hNonvanish θ hθ)).1
  choose upperWeight2 hUpperGrowth using fun i => hInt κ i hκ
  choose lowerWeight3 hLowerGrowth using fun i => hInt θ i hθ
  have hφc : ContinuousOn (fun x => κ x - ε * θ x) C.Ω := hPairKappa.sub (continuousOn_const.mul hPairTheta)
  have hDiffPair := (hRatioBound X C k β e σ r (fun x => κ x - ε * θ x) hC hE hφc).1
    (fun i => (upperWeight2 i : ℝ) - ε * lowerWeight3 i)
    (fun i => log_growth_comparison_of_cusp_bounds.growthOrder_sub_smul _ _ _ _ _ _ (hUpperGrowth i) (hLowerGrowth i))
  have hlt := hDiffPair.mp hMass
  obtain ⟨K, hK⟩ : ∃ K, ∀ x ∈ C.Ω, (0 : X → ℝ) x ≤ θ x + K := hTheta
  have hThetaNonpos : ∀ i, lowerWeight3 i ≤ 0 := by
    intro i
    have hEventMem : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω := by
      have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
      have hc : Continuous fun s : ℂ => ‖s‖ ^ e i := continuous_norm.pow _
      have h0 : ‖(0 : ℂ)‖ ^ e i < r := by
        rw [norm_zero, zero_pow (ne_of_gt (hESpec i).1)]
        exact hr
      have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e i < r := (hc.tendsto 0).eventually (gt_mem_nhds h0)
      filter_upwards [h1, nhdsWithin_le_nhds h2] with s hs1 hsAbs2
      have hs : s ∈ puncturedRootDisc (e i) r := by
        exact ⟨hs1, hsAbs2⟩
      exact ((hESpec i).2.2.2 s hs).1
    have := log_growth_comparison_of_cusp_bounds.growthOrder_nonpos_of_bddBelow C.Ω (σ i) θ (lowerWeight3 i) K hEventMem (fun x hx => hK x hx) (hLowerGrowth i)
    exact_mod_cast this
  have hThetaBound : ∀ i, (1 + ε) * (lowerWeight3 i : ℝ) ≤ upperWeight2 i + puiseuxDerivOrder (β i) (e i) := fun i =>
    log_growth_comparison_of_cusp_bounds.scaled_order_le_of_neg_one_lt _ _ _ ε (hThetaNonpos i) (hlt i)
  have hKappaDegree : C.degree3 κ = -∑ i, (upperWeight2 i : ℝ) :=
    hDegFirst _ _ (hIntAux κ (fun i => (upperWeight2 i : ℝ)) hPairKappa hUpperGrowth)
  have hSumEq : C.degree3 θ = -∑ i, (lowerWeight3 i : ℝ) :=
    hDegFirst _ _ (hIntAux θ (fun i => (lowerWeight3 i : ℝ)) hPairTheta hLowerGrowth)
  have hg := hChartInv X C k β e σ r 0 1 hC hE hRegularPart le_rfl
  have d0 : C.degree3 0 = 0 := by
    have := (hDegLast 0 (Submodule.zero_mem _)).2.1 0
    simpa using this
  simp only [Nat.cast_one, one_smul, zero_add, d0] at hg
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hThetaBound i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  unfold BranchedDomain.genus2
  rw [hKappaDegree, hSumEq]
  push_cast
  linarith

end ArithmeticCore.MilnorWood2.Count2
