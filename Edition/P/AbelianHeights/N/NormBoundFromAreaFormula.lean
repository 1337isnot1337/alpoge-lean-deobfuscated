/- Reading edition
Derives a norm bound for theta coordinate data from an area formula, using
multiplicativity of squared complex norms in extended nonnegative reals.
-/

module
public import P.AbelianHeights.T.TwistedThetaModelInterfaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MeasureTheory

private lemma sq_nnnorm_mul_comm (a b : ℂ) :
    (‖a‖₊ : ENNReal) ^ 2 * (‖b‖₊ : ENNReal) ^ 2 = (‖b * a‖₊ : ENNReal) ^ 2 := by
  rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_comm]

theorem norm_bound_from_area_formula : normBoundFromAreaFormula := by
  intro hPD hCA hAux g M hM L _ F _ _ ρ s τ σ ε m c hτ hε hKer hhom hClosed hRecover hc
  obtain ⟨U, X, H, hU, hX, hH, hDecomp, hEstimate⟩ :=
    hAux g M hM L F ρ s τ σ ε m hτ hε hKer hhom hClosed hRecover
  have hA : MeasurableSet (periodParallelotope τ M) := (hPD g τ M hτ).1
  have hae : ∀ᵐ u ∂(volume.restrict (U ∩ periodParallelotope τ M)),
      (‖(Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
        (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 := by
    filter_upwards [ae_restrict_mem (hU.measurableSet.inter hA), ae_restrict_of_ae hDecomp,
      ae_restrict_of_ae hc] with u hu hd hcu
    rw [sq_nnnorm_mul_comm, hd hu.1, hcu]
  calc m.archSqNorm2 s
      ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ periodParallelotope τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
        lintegral_mono hEstimate
    _ ≤ ∫⁻ u in U ∩ periodParallelotope τ M, (‖(Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
          (‖H u‖₊ : ENNReal) ^ 2 :=
        hCA g U (periodParallelotope τ M) X H hU hA hX hH.continuousOn
    _ = ∫⁻ _ in U ∩ periodParallelotope τ M, (‖c‖₊ : ENNReal) ^ 2 := lintegral_congr_ae hae
    _ = (‖c‖₊ : ENNReal) ^ 2 * volume (U ∩ periodParallelotope τ M) := setLIntegral_const _ _
    _ ≤ (‖c‖₊ : ENNReal) ^ 2 * volume (periodParallelotope τ M) :=
        by gcongr; exact Set.inter_subset_right

end ArithmeticCore.AbelianHeights2
