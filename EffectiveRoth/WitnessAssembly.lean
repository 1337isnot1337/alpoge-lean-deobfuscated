import EffectiveRoth.WitnessStageOne
import EffectiveRoth.WitnessStageTwo

/-!
# Nonvanishing witness assembly from the eight arithmetic and Witt inputs

Reading edition of project 11 (`P.M10971`, lines 11–44), Alpöge–Anonymous–Claude.

Assembles all eight witness ingredients (`GoodReductionProp`, `WittFactorizationProp`,
`SeparatedFactorsProp`, `DerivativeShiftProp`, `EliminationBoundProp`,
`BinaryFormDecompProp`, `CoordinateTransferProp`, and `ProductNonvanishingProp`)
via `witness_stage_one` and `witness_stage_two` into
`nonvanishing_witness_of_inputs : NonvanishingWitnessOfInputs`.
-/

namespace EffectiveRothReading

open MvPolynomial
open RationalAbcReading
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

noncomputable section

-- Project 11 · P.M10971 · lines 11–20
/-- For every binary integer form `F`, `0 ≤ Real.log (formNorm F)` (since `Real.log 0 = 0` when `F = 0`, and `1 ≤ formNorm F` otherwise). -/
theorem log_formNorm_nonneg (F : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (formNorm F) := by
  rcases F.support.eq_empty_or_nonempty with h | ⟨m, hm⟩
  · simp [formNorm, h]
  · refine Real.log_nonneg ?_
    have hc : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
      have := mem_support_iff.1 hm
      exact_mod_cast Int.one_le_abs this
    exact hc.trans
      (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

-- Project 11 · P.M10971 · lines 22–44
/-- Main witness assembly theorem combining all eight inputs into `NonvanishingWitness`. -/
theorem nonvanishing_witness_of_inputs : NonvanishingWitnessOfInputs := by
  unfold NonvanishingWitnessOfInputs
  intro hGood hFact hSep hDeriv hElim hDecomp hTransfer hNonvan
    n d k K h e t₀ ν κ hd hκ hCons hAux
  obtain ⟨hn, ht₀, hK, hh, hk, hkD⟩ := hCons
  intro F hF ha
  obtain ⟨D, hD0, hDlog, hDgood⟩ := hGood d F (by omega) hF ha
  refine ⟨D, hD0, ?_, ?_⟩
  · refine hDlog.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [log_formNorm_nonneg F]))
    exact_mod_cast hkD
  intro x y hx hy hxy hF0 p hp hkp hpxyD lam s τ hLam hs hτ0_nonneg hτ0_le
    hτ1_nonneg hτ1_le hτ2_nonneg hτ2_le
  have hpD : ¬ (p : ℤ) ∣ D := fun h' => hpxyD (dvd_mul_of_dvd_right h' _)
  have hpxy : ¬ (p : ℤ) ∣ x * y := fun h' => hpxyD (dvd_mul_of_dvd_left h' _)
  obtain ⟨ha0, hsq⟩ := hDgood p hpD
  obtain ⟨α, β, hCoeff, hPrim, hInd⟩ := hFact p n d F (by omega) hF.1 ha0 hsq
  obtain ⟨Q, hQ0, hQ, hApprox⟩ := hAux p α β hPrim
  obtain ⟨f, δ, hf0, hf, hδ, hMem⟩ :=
    hElim n e p hn (by omega) (PrimeFieldClosure p) Q e hQ0 hQ le_rfl
  refine ⟨liftForm p _ _ (X 0 * X 1) ^ (2 * h), ?_, hNonvan p n h F x y hn hpxy⟩
  refine witness_stage_two hDecomp hn hf0 hf (by omega) hk hQ hMem
    (fun I hI => ?_) hτ0_le hτ1_le
  refine witness_stage_one hTransfer hSep hDeriv hn (by omega) hF.1 hCoeff hPrim hInd hQ hApprox
    hK (by omega) hκ hLam hs hτ0_nonneg hτ0_le hτ1_nonneg hτ1_le hτ2_nonneg hτ2_le I ?_
  have h4 : (t₀ : ℝ) + 4 * n ≤ ν + 1 := by exact_mod_cast ht₀
  linarith

end

end EffectiveRothReading
