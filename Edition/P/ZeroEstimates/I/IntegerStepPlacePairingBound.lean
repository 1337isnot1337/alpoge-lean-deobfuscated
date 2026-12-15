/- Reading edition
Bounds the stage-factor place pairing between a filtration and a finite-range integer-step
filtration by the Gram pairing of their reduced and centered filtrations.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
import P.ZeroEstimates.H.HeightBoundByReducedFiltrationGram
import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
import P.ZeroEstimates.R.ReductionOfExtremesAndTensorSums
import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions
import P.Auxiliary.H.HeightFunctionsOnClosedSystems
import P.Auxiliary.B.BusemannSlopeHeightIntegral
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
import P.Auxiliary.F.FiltrationSupportAndDensity

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.IntegralModelData
open AuxiliaryTheory MetricCone
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}

theorem b_le_gram_reduce_of_integer_step (Z : ReductionData6 B ι R) {y z : M.F} (hy : (Set.range y.step).Finite)
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.stageFactor.b y (B.stageFactor.nu2 z) ≤ pairing2 (Z.restrictValue y) (Z.restrictValue z).center2 := by
  have hnNonneg : B.stageFactor.volume3 (B.stageFactor.nu2 z) = 0 := (B.stageFactor.center_properties z z).2.1
  rw [B.stageFactor.busemann_eq_integral y hy _ hnNonneg]
  obtain ⟨radius, hStepBounds⟩ := Filtration2.exists_bound_of_finite_range hy
  have hR : (0 : ℝ) ≤ radius := radius.2
  have hRedBot : Z.red (⊥ : M.Sub Unit) = ⊥ := Z.red_bot2
  have hReducedStepNegRadius : (Z.restrictValue y).step (-(radius : ℝ)) = ⊤ := by
    rw [Z.step_reduce, hStepBounds.low _ le_rfl, Z.red_top]
  have hReducedStepAboveRadius : ∀ a > (radius : ℝ), (Z.restrictValue y).step a = ⊥ := fun a ha => by
    rw [Z.step_reduce, hStepBounds.high a ha, hRedBot]
  have hMassEqOne : mass2 (R.Sub Unit) = 1 := Z.residueMass
  rw [Filtration2.inner_eq_integral_of_step_bounds hR hReducedStepNegRadius hReducedStepAboveRadius, Filtration2.degree_truncation hMassEqOne, mul_zero, zero_add]
  have hbot : B.stageFactor.T.heightAt (B.stageFactor.placeImage (⊥ : M.Sub Unit)) (B.stageFactor.nu2 z).pt.1 = 0 := by
    rw [B.stageFactor.lift_bot]; exact Closed2.heightAt_bot (B.stageFactor.nu2 z).pt.2
  have htop : B.stageFactor.T.heightAt (B.stageFactor.placeImage (⊤ : M.Sub Unit)) (B.stageFactor.nu2 z).pt.1 = 0 := by
    rw [B.stageFactor.lift_top2, Closed2.PureLift.heightAt_origin_eq_volume (B.stageFactor.nu2 z).pt.2]; exact hnNonneg
  have hVanishOutsideIoc : ∀ a ∉ Set.Ioc (-(radius : ℝ)) radius,
      B.stageFactor.T.heightAt (B.stageFactor.placeImage (y.step a)) (B.stageFactor.nu2 z).pt.1 = 0 := by
    intro a ha
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with ha | ha
    · rw [hStepBounds.low a ha]; exact htop
    · rw [hStepBounds.high a ha]; exact hbot
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hVanishOutsideIoc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hfi : MeasureTheory.Integrable fun a => B.stageFactor.T.heightAt (B.stageFactor.placeImage (y.step a)) (B.stageFactor.nu2 z).pt.1 :=
    Filtration2.integrable_step_of_finite_range hy (fun S => B.stageFactor.T.heightAt (B.stageFactor.placeImage S) (B.stageFactor.nu2 z).pt.1) hbot htop
  refine intervalIntegral.integral_mono_on (by linarith) hfi.intervalIntegrable
    (Filtration2.intervalIntegrable_inner_indicator (Z.restrictValue y) _ _ _) (fun a _ => ?_)
  rw [Z.step_reduce]
  exact heightAt_lift_le_gram_reduced Z _ hz hzi

theorem stageFactor_b_le_gram_centered (Z : ReductionData6 B ι R) (y : M.F) {z : M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.stageFactor.b y (B.stageFactor.nu2 z) ≤ pairing2 (Z.restrictValue y).center2 (Z.restrictValue z).center2 := by
  have hnNonneg : B.stageFactor.volume3 (B.stageFactor.nu2 z) = 0 := (B.stageFactor.center_properties z z).2.1
  have hm : mass2 (M.Sub Unit) = 1 := B.mass_eq_one
  have hMassEqOne : mass2 (R.Sub Unit) = 1 := Z.residueMass
  have hf : Continuous fun y : M.F => B.stageFactor.b y (B.stageFactor.nu2 z) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (dist (B.stageFactor.nu2 z) ImportedChain.o))
      fun y y' => ?_).continuous
    have h4 := (B.stageFactor.center_properties y y').2.2.2.2 _ ImportedChain.o hnNonneg B.stageFactor.height_origin
    rw [B.stageFactor.busemann_origin, B.stageFactor.busemann_origin, sub_zero, sub_zero] at h4
    rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
    exact h4.trans (mul_le_mul_of_nonneg_right (Filtration2.dist_truncation_le hm y y') dist_nonneg)
  have hg : Continuous fun y : M.F => pairing2 (Z.restrictValue y).center2 (Z.restrictValue z).center2 := by
    have hc : Continuous fun y : M.F => (Z.restrictValue y).center2 :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (Filtration2.dist_truncation_le hMassEqOne _ _).trans (Z.reduceFiltration_dist_le y y')).continuous
    unfold MetricCone.pairing2 MetricCone.norm2
    fun_prop
  have hClosedGramInequality : IsClosed {y : M.F | B.stageFactor.b y (B.stageFactor.nu2 z) ≤ pairing2 (Z.restrictValue y).center2 (Z.restrictValue z).center2} :=
    isClosed_le hf hg
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆
      {y : M.F | B.stageFactor.b y (B.stageFactor.nu2 z) ≤ pairing2 (Z.restrictValue y).center2 (Z.restrictValue z).center2} := by
    intro y hy
    have e : pairing2 (Z.restrictValue y).center2 (Z.restrictValue z).center2 = pairing2 (Z.restrictValue y) (Z.restrictValue z).center2 := by
      rw [Filtration2.inner_truncation hMassEqOne]
      have := Filtration2.inner_translate_right (Z.restrictValue y) (Z.restrictValue z) (-(Z.restrictValue z).mean2)
      change _ = pairing2 (Z.restrictValue y) ((Z.restrictValue z).translate2 (-(Z.restrictValue z).mean2))
      rw [this]; ring
    simp only [Set.mem_ofPred_eq, e]
    exact b_le_gram_reduce_of_integer_step Z hy hz hzi
  have hd : closure {y : M.F | (Set.range y.step).Finite} = Set.univ := Filtration2.dense_finite_range.closure_eq
  exact hClosedGramInequality.closure_subset_iff.2 hsub (hd ▸ Set.mem_univ y)

end ZeroEstimates.Field.IntegralModelData
