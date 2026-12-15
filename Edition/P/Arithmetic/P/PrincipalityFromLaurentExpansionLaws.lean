/- Reading edition
Uses the Laurent expansion laws to recover the uniformizer condition and derive the stated
principality property for data involving a derivation and its divisor.
-/

import P.Arithmetic.L.LaurentCoefficientDualPairings

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V Module WithZero LaurentDualFunctionals
open scoped Classical LaurentSeries

theorem principality_of_expansion_laws (h : WithResidueVanishing) : CurveHeightHypotheses.LaurentCoeffSurjectivity := by
  intro K L _ _ _ _ _ _ x u J hJ d C hd hC k a ha
  obtain ⟨e1, e2⟩ := h.hLaw2 K L x u
  have hu := e1.2 ⟨J, hJ⟩
  have e := fun z => (e2 J hJ z).1
  let T : combinedStageValue (k • point2 x) →ₗ[K] (Fin k → K) := .pi fun i => quotientCoeffDual J 1 _ (-i - 1)
  let S : combinedStageValue C →ₗ[K] Dual K (Fin k → K) := ∑ i : Fin k, (quotientCoeffDual J (d u) C i).smulRight (.proj i)
  have hT : ∀ z i, T z i = (J z).coeff (-i - 1) := fun z i => by simp [T, quotient_coeff_dual_apply]
  have hS : ∀ φ b, S φ b = ∑ i, b i * (J (φ / d u)).coeff i := fun φ b => by
    simp [S, quotient_coeff_dual_apply, LinearMap.sum_apply, mul_comm]
  have p1 : ∀ z : combinedStageValue (k • point2 x), ∀ l < -(k : ℤ), (J z).coeff l = 0 := fun z => (e z k).1 (by simpa using z.2 x)
  have p2 : ∀ φ : combinedStageValue C, ∀ l < 0, (J (φ / d u)).coeff l = 0 := fun φ => by
    simpa using (e _ 0).1 ((valuation_div_deriv_le_exp_iff hd hC hu φ 0).2 (by simpa using φ.2 x))
  have hKerT : finrank K T.ker ≤ divisorSpaceDimension (0 : Divisor3 K L) := finrank_le_of_exceptional_generator _ fun z hz P => by
    rcases eq_or_ne P x with rfl | ne
    · refine (e z 0).2 fun l hl => ?_
      rcases lt_or_ge l (-k) with t | t
      · exact p1 z l t
      · have := (hT z ⟨(-l - 1).toNat, by omega⟩).symm.trans (congrFun hz _)
        rwa [show -(((⟨(-l - 1).toNat, by omega⟩ : Fin k) : ℕ) : ℤ) - 1 = l by simp only; omega] at this
    · simpa [ne] using mem_riemann_roch_iff_valuation_le.1 z.2 P
  have hKerS : finrank K S.ker ≤ divisorSpaceDimension (C - k • point2 x) := finrank_le_of_exceptional_generator _ fun φ hφ => mem_riemann_roch_iff_valuation_le.2 fun P => by
    rcases eq_or_ne P x with rfl | ne
    · have : P.1 φ ≤ exp (C P + -k) := (valuation_div_deriv_le_exp_iff hd hC hu φ _).1 <| (e _ _).2 fun l hl => by
        rcases lt_or_ge l 0 with t | t
        · exact p2 φ l t
        · have := (hS φ (Pi.single ⟨l.toNat, by omega⟩ 1)).symm.trans (LinearMap.congr_fun hφ _)
          rw [Finset.sum_eq_single ⟨l.toNat, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)] at this
          simpa [max_eq_left t] using this
      simpa [sub_eq_add_neg] using this
    · simpa [ne] using mem_riemann_roch_iff_valuation_le.1 φ.2 P
  have c := hC.is_canonical_divisor hd
  obtain ⟨z, hz⟩ := mem_range_of_vanishing T S (fun z φ => by
    have := h.hReduction28 K L x u J hJ d C hd hC (z * φ) fun P ne => by
      simpa [ne] using mem_riemann_roch_iff_valuation_le.1 (mul_mem_combinedStageValue z.2 φ.2) P
    rw [mul_div_assoc, map_mul, coeff_neg_one_mul_eq_sum k _ _ (p1 z) (p2 φ)] at this
    simpa only [hS, hT] using this) (v := a) (by
      have c1 := c (k • point2 x)
      have c2 := c.indexWeight.2
      have hDegree : (k • point2 x).degree = k := by simp
      rw [riemann_roch_dim_zero] at hKerT
      rw [finrank_fin_fun]
      change _ ≤ divisorSpaceDimension (k • point2 x) + divisorSpaceDimension C
      omega) fun φ => (hS φ a).trans (ha φ φ.2)
  exact ⟨z, z.2, fun i => (hT z i).symm.trans (congrFun hz i)⟩

end ArithmeticCore.Pipeline.CurveHeightHypotheses
