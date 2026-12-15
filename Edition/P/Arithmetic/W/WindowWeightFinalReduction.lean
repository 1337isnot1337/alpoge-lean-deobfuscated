/- Reading edition
Derives the final window weight statement from selected components of the intermediate
estimates under the coordinate, limit, and degree compatibility hypotheses.
-/

import P.Arithmetic.W.WindowWeightEstimateDependencies
import P.Arithmetic.Q.QuantitativeTransferEstimates

open scoped NNReal BigOperators
namespace ArithmeticCore.E.WindowWeightTheory.isWindowWeight.FinalReduction2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.WindowWeightTheory

theorem conclusion_of_window_estimates : TransferOfCoreFiberLaws := by
  intro _hV hAffineW hEstimates5 hF
  obtain ⟨-, -, -, -, truncatedSupportFiber, -, hComparison2, -, hDivisibility⟩ := hF
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ
      hD hs htSpec
  obtain ⟨hkReal, hkBound7⟩ := hk
  have hPos12 : (0 : ℝ) ≤ t := by
    have h1 := hB.t_lower_bound.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  exact QuantitativeTransfer.exists_transvection_witt_representation F S b C J t t a e p m s hN hB hPos12 le_rfl ha hkReal hkBound7 hH hρ hD htSpec
    (hDivisibility n S.κ _ _ S.hKappaNonneg hI).2
    (truncatedSupportFiber F S s hy hs).2.2.2
    (fun T hT hp => (hComparison2 F S s a e p m T hn hαγ hL hy hR hI hkReal hp hs hT).1)

end ArithmeticCore.E.WindowWeightTheory.isWindowWeight.FinalReduction2
