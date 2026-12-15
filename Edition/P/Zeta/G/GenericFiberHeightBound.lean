/- Reading edition
Bounds the height of the generic fibre of interpolated chart data by the sum of input
heights plus C k² log(2H) Σ‖z‖² and C k R0 log(2kR0).
-/

module

public import P.Zeta.C.ChartFiberAverageEstimates
public import P.Zeta.P.ProjectiveNodeReductionAndDegreeBound
public import P.ZeroEstimates.L.LinearFormJetHeightBounds
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.GenericFiberHeight

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem exists_chart_generic_fiber_degree_bound : ∃ C : ℝ, ∀ (w : ZeroEstimates.Setup2) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (points6 : Fin k → w.A.M.F) (R₀ : ℕ) (hz : ∀ v, LocalModels.IsIntegerStep (points6 v) R₀), (∀ v, w.A.isFiniteBasic (points6 v)) →
    1 ≤ k → 1 ≤ R₀ → ∀ H : ℕ, 1 ≤ H → (∀ v, |ν v| ≤ H) → (∀ v, ν v ≠ 0) →
    w.d.D ((chartData hν points6 R₀ hz).supportFiltration.eval2 ((0 : ℚ), (1 : ℚ))) ≤ ∑ v, w.d.D (points6 v) +
      C * k ^ 2 * Real.log (2 * H) * ∑ v, norm2 (points6 v) ^ 2 + C * k * R₀ * Real.log (2 * k * R₀) := by
  obtain ⟨C, hC⟩ := ZetaTheory.Probabilistic.NodeDegreeBounds.genericFiber_degree_le_projective
  refine ⟨C, fun w k ν hν points6 R₀ hz hfin hk hR H hH hHAux hHCondition => ?_⟩
  let E : ArithmeticModel.IntegralSupportData w.A k := ZeroEstimates.integerExpansionData (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v))
    (pairwise_chart_det_ne_zero hν) points6 R₀ hz hfin (Finset.univ.sup fun v => matrixHeight (chartMatrix (ν v)))
    (fun v => Finset.le_sup (f := fun v => matrixHeight (chartMatrix (ν v))) (Finset.mem_univ v))
  have hoff : E.IsAdapted ((0 : ℚ), (1 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [expansion_eval_eq_homogeneous E.toData2 (fun v => E.cast v)]
    simp [evalFirstRow, E, ZeroEstimates.integerExpansionData, chartMatrix, hHCondition v]
  have key := hC w.A w.d k E (fun v => ((ν v : ℤ) : OnePoint ℤ)) H R₀ 0 hk
    (fun a b hab => hν (OnePoint.coe_injective hab)) hH
    (fun v c hc => by
      have := OnePoint.coe_injective hc
      subst this
      exact hHAux v)
    (fun v => rfl) (fun v => rfl) hR (by simpa using hoff)
  have hE : chartData hν points6 R₀ hz = E.toData2 := rfl
  rw [hE, LocalModels.Data2.supportFiltration_eval_of_adapted E.toData2 hoff]
  simp only [Int.cast_zero, abs_zero, add_zero] at key
  exact key

end ZetaTheory.SieveParams.GenericFiberHeight
