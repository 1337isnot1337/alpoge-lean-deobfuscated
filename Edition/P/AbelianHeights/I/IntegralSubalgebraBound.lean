/- Reading edition
Combines Gauss valuation, value group, and root vector inputs to produce a finitely
generated integral subalgebra on which a given valuation stays at most one.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm

public theorem bounded_integral_subalgebra_exists : CountingPrerequisites → GaussValuationTheory → GaussFrameExists → ResidualFrameExists → IntegralSmoothModelExists := by
  intro k hFieldInput basis sep
  unfold IntegralSmoothModelExists ForallFieldEmbeddings ForallGaussSettings
  intro _ K _ J _ s w T E M hT hE hMLe hM F _ _ g x ζ hx hζ hZeta
  obtain ⟨w₀, hw₀⟩ := (k.dual_auxiliary_reduction K (algebraMap K _)).2.1 s
  have hvc : ∀ c : K, w.comap ζ (algebraMap K F c) = s.v (algebraMap K _ c) := by
    intro c
    rw [Valuation.comap_apply, ← RingHom.comp_apply, hζ]
    exact ((hFieldInput s J).2 w T hT).2.1 _
  obtain ⟨T', hTPrime3, hTPrimeBound, hSeparation3⟩ := sep K J s w T E M hT hE hMLe hM F g x ζ hx hζ hZeta
  obtain ⟨hBasisPart, -⟩ := basis K J s w T E M hT hE hMLe hM F g x ζ hx hζ hZeta
  have heq := (w.comap ζ).isEquiv_valuation_valuationSubring
  have hChartCond : integralAtPlace w₀ T' (w.comap ζ).valuationSubring := by
    intro P
    rw [Valuation.mem_valuationSubring_iff, hTPrimeBound P, Finset.sup_le_iff]
    constructor
    · intro h d
      by_cases hd : d ∈ P.support
      · have hd' := h d hd
        rw [Valuation.comap_apply, hvc] at hd'
        exact (hw₀ _).1 hd'
      · rw [MvPolynomial.notMem_support_iff.1 hd]
        simp
    · intro h d _
      rw [Valuation.comap_apply, hvc]
      exact (hw₀ _).2 (h d)
  obtain ⟨O', hOAux, hChartSpec⟩ := k.chart_of_gauss_valuation K F g w₀ (w.comap ζ).valuationSubring T' hTPrime3.1
    hTPrime3.2 hChartCond (fun y => (hBasisPart y).imp fun _ hc => heq.eq_iff.1 hc) fun y hy => by
      obtain ⟨q, hq, hlt, hEqOne⟩ := (hSeparation3 y).2 hy
      exact ⟨q, fun i => ⟨(hq i).2, (hq i).1⟩, heq.lt_one_iff_lt_one.1 hlt, heq.eq_one_iff_eq_one.1 hEqOne⟩
  refine ⟨O', hChartSpec.smooth, fun y hy => ?_⟩
  have hy' : y ∈ ((w.comap ζ).valuationSubring : Set F) := hOAux ▸ hy
  exact hy'

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
