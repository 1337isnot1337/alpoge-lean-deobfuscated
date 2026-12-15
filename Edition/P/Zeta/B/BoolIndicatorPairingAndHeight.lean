/- Reading edition
Computes height-at-join identities for integral-saturated submodules and evaluates the
stage-factor pairing of any filtration with the canonical point of a boolean indicator as
a centered Gram pairing of reductions.
-/

module

public import P.Zeta.I.ImportedHeightTransferSites
import P.ZeroEstimates.S.ShiftedLiftIntersectionGrowthRate
import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
import P.Auxiliary.G.GramPairingLayerCakeFormula
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.F.FiltrationMetricCompletenessPart2
import P.Auxiliary.F.FiltrationConstructionsAndMaps
import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ImportedHeightTransferSite
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates ZeroEstimates.Field

theorem heightAt_sup_neg_shift_eq_inf {T : AuxiliaryTheory.Closed2} {X Y : T.Sub Unit} (hX : T.isIntegralSaturated X) (hY : T.isIntegralSaturated Y) :
    T.heightAt X (T.o ⊔ T.scale2 (-1) Y) = T.growthRate (T.joinShiftedUnit 1 X ⊓ T.joinShiftedUnit 1 Y) := by
  have hOneMem8 : T.o ∈ T.C Unit := by
    simpa only [AuxiliaryTheory.Closed2.pow_unit] using AuxiliaryTheory.Closed2.base_pow_mem_closed (T := T) (ι := Unit)
  have hXC : X ∈ T.C Unit := hX.1
  have hYMem : Y ∈ T.C Unit := hY.1
  have hXLeO : X ≤ T.o := by simpa only [AuxiliaryTheory.Closed2.pow_unit] using hX.2.1
  have hYLeO : Y ≤ T.o := by simpa only [AuxiliaryTheory.Closed2.pow_unit] using hY.2.1
  have hpX : T.scale2 (-1) X ∈ T.C Unit := T.tensorPow_mem _ _ hXC
  have hShiftMem : T.scale2 (-1) Y ∈ T.C Unit := T.tensorPow_mem _ _ hYMem
  have hn : T.o ⊔ T.scale2 (-1) Y ∈ T.L Unit := by
    have h := T.supShiftedOriginMem 0 _ hShiftMem
    rwa [AuxiliaryTheory.Closed2.pow_unit, AuxiliaryTheory.Closed2.shift_zero hOneMem8, sup_comm] at h
  have hSupMem : T.o ⊔ T.scale2 (-1) Y ∈ T.C Unit := T.closure3 Unit hn
  have hLeShift : ∀ {V : T.Sub Unit}, V ∈ T.C Unit → V ≤ T.scale2 (-1) V := fun hV => by
    have h := AuxiliaryTheory.Closed2.shift_antitone (s := -1) (t := 0) (by norm_num) hV
    rwa [AuxiliaryTheory.Closed2.shift_zero hV] at h
  have hle : T.o ⊔ T.scale2 (-1) Y ≤ T.scale2 (-1) T.o :=
    sup_le (hLeShift hOneMem8) ((AuxiliaryTheory.Closed2.shift_le_shift_iff _ hYMem hOneMem8).2 hYLeO)
  rw [AuxiliaryTheory.Closed2.heightAt_eq_of_le hX hn hle, AuxiliaryTheory.Closed2.pow_unit, AuxiliaryTheory.Closed2.stepIndex]
  have hXLeInf : X ≤ (T.o ⊔ T.scale2 (-1) Y) ⊓ T.scale2 (-1) X := le_inf (hXLeO.trans le_sup_left) (hLeShift hXC)
  have h0 : T.rel X ((T.o ⊔ T.scale2 (-1) Y) ⊓ T.scale2 (-1) X) = 0 := by
    rw [MeasuredSystem.rel_eq_of_inf_eq _ (B' := X) (by rw [inf_eq_left.2 hXLeInf, inf_idem]), MeasuredSystem.rel_self]
  have e : ∀ {V : T.Sub Unit}, V ∈ T.C Unit → T.scale2 1 (T.scale2 (-1) V) = V := fun hV => by
    rw [← AuxiliaryTheory.Closed2.shift_add5 _ _ hV, show (1 : ℝ) + -1 = 0 by norm_num, AuxiliaryTheory.Closed2.shift_zero hV]
  have hA' : T.scale2 1 ((T.o ⊔ T.scale2 (-1) Y) ⊓ T.scale2 (-1) X) = (T.scale2 1 T.o ⊔ Y) ⊓ X := by
    rw [AuxiliaryTheory.Closed2.shift_inf _ hSupMem hpX, AuxiliaryTheory.Closed2.shift_sup _ hOneMem8 hShiftMem, e hYMem, e hXC]
  have hpure : X ⊓ T.scale2 1 T.o = T.scale2 1 X := by
    simpa only [AuxiliaryTheory.Closed2.pow_unit] using hX.2.2 1 zero_le_one
  have hrel : T.rel ((T.o ⊔ T.scale2 (-1) Y) ⊓ T.scale2 (-1) X) X =
      T.rel ((T.scale2 1 T.o ⊔ Y) ⊓ X) (T.scale2 1 T.o) := by
    rw [← AuxiliaryTheory.Closed2.rel_tensor_self 1 ((T.C Unit).inf_mem hSupMem hpX) hXC, hA', ← hpure]
    exact MeasuredSystem.rel_eq_of_inf_eq _ (by rw [← inf_assoc, inf_eq_left.2 (inf_le_right : (T.scale2 1 T.o ⊔ Y) ⊓ X ≤ X)])
  have hJoinInf : T.joinShiftedUnit 1 X ⊓ T.joinShiftedUnit 1 Y = (T.scale2 1 T.o ⊔ Y) ⊓ X ⊔ T.scale2 1 T.o := by
    simp only [AuxiliaryTheory.Closed2.joinShiftedUnit, AuxiliaryTheory.Closed2.pow_unit]
    rw [inf_sup_assoc_of_le X (le_sup_left : T.scale2 1 T.o ≤ T.scale2 1 T.o ⊔ Y)]
    ac_rfl
  rw [h0, ENNReal.toReal_zero, sub_zero, hrel, ← MeasuredSystem.rel_sup_left, ← hJoinInf]
  simp only [AuxiliaryTheory.Closed2.growthRate, AuxiliaryTheory.Closed2.pow_unit]

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}

theorem frobenius_lift_pairing_eq_dim (Z : ReductionData6 B ι R) (S U : M.Sub Unit) :
    B.T.heightAt (B.placeImage S) (B.T.o ⊔ B.T.scale2 (-1) (B.placeImage U)) = FiniteRankModel.size2 (M := R) (Z.red S ⊓ Z.red U) := by
  rw [← IntegralModelData.growth_rate_inf_frobenius_lifts_eq_dim Z S U]
  exact heightAt_sup_neg_shift_eq_inf (B.pure2 S).1 (B.pure2 U).1

theorem lubMap_boolIndicator_pt_fst (U : M.Sub Unit) :
    (B.stageFactor.lubMap (Filtration2.indicator2 U)).pt.1 = B.T.o ⊔ B.T.scale2 (-1) (B.placeImage U) := by
  have hOneMem8 : B.T.o ∈ B.T.C Unit := by
    simpa only [AuxiliaryTheory.Closed2.pow_unit] using AuxiliaryTheory.Closed2.base_pow_mem_closed (T := B.T) (ι := Unit)
  have hLiftMem : B.placeImage U ∈ B.T.C Unit := (B.pure2 U).1.1
  have hLiftTop : B.placeImage (⊤ : M.Sub Unit) = B.T.o := B.stageFactor.lift_top2
  have hLiftBot : B.placeImage (⊥ : M.Sub Unit) = ⊥ := B.stageFactor.lift_bot
  have hfin : (Set.range (Filtration2.indicator2 U).step).Finite := by
    refine (Set.toFinite ({⊤, U, ⊥} : Set (M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rw [Filtration2.step_indicator]
    split_ifs <;> simp
  refine (B.stageFactor.lubMapSpec (Filtration2.indicator2 U) hfin).unique ⟨?_, fun b hb => sup_le ?_ ?_⟩
  · rintro _ ⟨β, rfl⟩
    show B.T.scale2 (-β) (B.placeImage ((Filtration2.indicator2 U).step β)) ≤ B.T.o ⊔ B.T.scale2 (-1) (B.placeImage U)
    rw [Filtration2.step_indicator]
    split_ifs with h1 h2
    · rw [hLiftTop]
      exact (B.T.pow_le_pow_of_le (-β) (by linarith) B.T.o hOneMem8).trans le_sup_left
    · exact (AuxiliaryTheory.Closed2.shift_antitone (by linarith : (-1 : ℝ) ≤ -β) hLiftMem).trans le_sup_right
    · rw [hLiftBot, AuxiliaryTheory.Closed2.shift_bot]
      exact bot_le
  · have h0 : B.T.scale2 (-0) (B.placeImage ((Filtration2.indicator2 U).step 0)) ≤ b := hb ⟨0, rfl⟩
    rwa [neg_zero, Filtration2.step_indicator_of_nonpos U le_rfl, hLiftTop, AuxiliaryTheory.Closed2.shift_zero hOneMem8] at h0
  · have h1 : B.T.scale2 (-1) (B.placeImage ((Filtration2.indicator2 U).step 1)) ≤ b := hb ⟨1, rfl⟩
    rwa [Filtration2.step_indicator_one] at h1

theorem b_nu_boolIndicator_of_finite_range (Z : ReductionData6 B ι R) {y : M.F} (hy : (Set.range y.step).Finite) (U : M.Sub Unit) :
    B.stageFactor.b y (B.stageFactor.nu2 (Filtration2.indicator2 U)) = pairing2 (Z.restrictValue y).center2 (Filtration2.indicator2 (Z.red U)).center2 := by
  have hn := lubMap_boolIndicator_pt_fst (B := B) U
  have hSupMemL : B.T.o ⊔ B.T.scale2 (-1) (B.placeImage U) ∈ B.T.L Unit := hn ▸ (B.stageFactor.lubMap (Filtration2.indicator2 U)).pt.2
  have hPtEq : (B.stageFactor.nu2 (Filtration2.indicator2 U)).pt.1 =
      B.T.scale2 (-(-FiniteRankModel.size2 U)) (B.T.o ⊔ B.T.scale2 (-1) (B.placeImage U)) := by
    rw [neg_neg, ← hn, ← FiniteRankModel.val_eq_dim, ← Filtration2.degree_indicator]
    exact B.stageFactor.center_pt _
  have h0 : B.stageFactor.volume3 (B.stageFactor.nu2 (Filtration2.indicator2 U)) = 0 := (B.stageFactor.center_properties (Filtration2.indicator2 U) 0).2.1
  have key : ∀ β : ℝ, B.T.heightAt (B.placeImage (y.step β))
      (B.T.scale2 (-(-FiniteRankModel.size2 U)) (B.T.o ⊔ B.T.scale2 (-1) (B.placeImage U))) =
      (AuxiliaryTheory.val (Z.red U ⊓ (Z.restrictValue y).step β) - if β ≤ 0 then AuxiliaryTheory.val (Z.red U) else 0) -
        FiniteRankModel.size2 U * (AuxiliaryTheory.val (y.step β) - if β ≤ 0 then AuxiliaryTheory.mass2 (M.Sub Unit) else 0) := by
    intro β
    rw [AuxiliaryTheory.Closed2.heightAt_shift (B.pure2 _).1 hSupMemL, frobenius_lift_pairing_eq_dim Z, (B.pure2 _).2, ReductionData6.step_reduce]
    simp only [FiniteRankModel.val_eq_dim, Z.dim_red, FiniteRankModel.lattice_unitDim_eq, B.mass_eq_one, inf_comm]
    split_ifs <;> ring
  have hIntegrable : MeasureTheory.Integrable fun a : ℝ =>
      AuxiliaryTheory.val (y.step a) - if a ≤ 0 then AuxiliaryTheory.mass2 (M.Sub Unit) else 0 := by
    simpa only [top_inf_eq, AuxiliaryTheory.mass2] using Filtration2.integrable_centered_val_inf_step (⊤ : M.Sub Unit) y
  rw [B.stageFactor.busemann_eq_integral y hy _ h0, hPtEq]
  rw [show (fun β => B.stageFactor.T.heightAt (B.stageFactor.placeImage (y.step β))
      (B.T.scale2 (-(-FiniteRankModel.size2 U)) (B.T.o ⊔ B.T.scale2 (-1) (B.placeImage U)))) = _ from funext key]
  rw [MeasureTheory.integral_sub (Filtration2.integrable_centered_val_inf_step _ _) (hIntegrable.const_mul _),
    MeasureTheory.integral_const_mul, Filtration2.inner_truncation (by rw [FiniteRankModel.lattice_unitDim_eq]; exact Z.residueMass), inner_comm, Filtration2.inner_indicator_eq_integral, (Z.degree_reduce y).1,
    Filtration2.degree_indicator, ← Filtration2.firstMoment_eq_integral_val_step y, FiniteRankModel.val_eq_dim, Z.dim_red]
  ring

theorem b_nu_boolIndicator_eq_gram_centered (Z : ReductionData6 B ι R) (y : M.F) (U : M.Sub Unit) :
    B.stageFactor.b y (B.stageFactor.nu2 (Filtration2.indicator2 U)) = pairing2 (Z.restrictValue y).center2 (Filtration2.indicator2 (Z.red U)).center2 := by
  have h0 : B.stageFactor.volume3 (B.stageFactor.nu2 (Filtration2.indicator2 U)) = 0 := (B.stageFactor.center_properties (Filtration2.indicator2 U) 0).2.1
  have hf : Continuous fun y : M.F => B.stageFactor.b y (B.stageFactor.nu2 (Filtration2.indicator2 U)) := by
    have hL : LipschitzWith (Real.toNNReal (dist (B.stageFactor.nu2 (Filtration2.indicator2 U)) ImportedChain.o))
        fun y : M.F => B.stageFactor.b y (B.stageFactor.nu2 (Filtration2.indicator2 U)) := by
      refine LipschitzWith.of_dist_le_mul fun y y' => ?_
      have h := (B.stageFactor.center_properties y y').2.2.2.2 (B.stageFactor.nu2 (Filtration2.indicator2 U)) ImportedChain.o h0 B.stageFactor.height_origin
      rw [B.stageFactor.busemann_origin, B.stageFactor.busemann_origin, sub_zero, sub_zero] at h
      rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_right (Filtration2.dist_truncation_le (by rw [FiniteRankModel.lattice_unitDim_eq]; exact B.mass_eq_one) _ _) dist_nonneg)
    exact hL.continuous
  have hg : Continuous fun y : M.F => pairing2 (Z.restrictValue y).center2 (Filtration2.indicator2 (Z.red U)).center2 := by
    have hr : LipschitzWith 1 fun y : M.F => (Z.restrictValue y).center2 :=
      LipschitzWith.of_dist_le_mul fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (Filtration2.dist_truncation_le (by rw [FiniteRankModel.lattice_unitDim_eq]; exact Z.residueMass) _ _).trans (Z.reduceFiltration_dist_le y y')
    exact continuous_inner2.comp (hr.continuous.prodMk continuous_const)
  have hClosed : IsClosed {y : M.F | B.stageFactor.b y (B.stageFactor.nu2 (Filtration2.indicator2 U)) =
      pairing2 (Z.restrictValue y).center2 (Filtration2.indicator2 (Z.red U)).center2} := isClosed_eq hf hg
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆ {y : M.F | B.stageFactor.b y (B.stageFactor.nu2 (Filtration2.indicator2 U)) =
      pairing2 (Z.restrictValue y).center2 (Filtration2.indicator2 (Z.red U)).center2} := fun y hy => b_nu_boolIndicator_of_finite_range Z hy U
  exact hClosed.closure_subset_iff.2 hsub (Filtration2.dense_finite_step_range y)

end ZetaTheory.ImportedHeightTransferSite
