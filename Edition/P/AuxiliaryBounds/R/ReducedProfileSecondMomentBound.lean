/- Reading edition
Bounds the discriminant second-moment difference of a cone by k times the gap between
twice the reduced profile integral and the profile integral, plus an explicit quadratic
error term.
-/

module
public import P.AuxiliaryBounds.W.WindowCutoffAndShavingIntegrals
public import P.AuxiliaryBounds.F.FirstDigitEquivalenceAndShears
public import P.AuxiliaryBounds.R.ReducedProfileGramSumEstimate
public import P.AuxiliaryBounds.I.IntegerReductionRenamingInvariance
public import P.AuxiliaryBounds.G.GenericFibreDegreeEstimates
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.AuxiliaryBounds.P.PairedFamilyBoxOrderLemmas
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.AuxiliaryBounds.T.ThreePointChartDataAtSix

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone

theorem secondMoment_le_reduceProfile (w : Setup2) {P : Nat.Primes} {k : ℕ} (hk : 3 ≤ k) (hKLeP : k ≤ (P : ℕ))
    {f : ℝ → ℝ≥0} (hfm : Measurable f) {l : ℝ} (hl : 1 ≤ l) (hfl : ∀ μ, (f μ : ℝ) ≤ l)
    (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (hTwiceLLtP : 2 * l < P)
    (hPowLe49 : 4 * k * l * √(Real.log P) / P ≤ 1)
    {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : SampleDomain → ZMod q₀} {Y : SampleDomain → ZMod q'} (hX : Loc X) (hY : Loc Y)
    {τ f₀ : ℝ} (hf₀ : 0 ≤ f₀) {y : w.A.M.F}
    (hy : ∀ E : SampleDomain → ZMod ((P : ℕ) ^ 1), IsApproximateReduction τ E (lift2 X) →
      dist (w.A.restrictValue P y) (w.digitCone P (fun μ => f μ / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E)) ≤ f₀)
    {z : w.A.M.F} (hz : dist z (l.toNNReal • y) ≤ 2)
    (g : Fin k → RenamingGroup) (hg : ∀ v : Fin k, rename2 (g v) X = shift2 X fun o => -((v : ℕ) : ℤ) * lift2 Y o)
    (E : ArithmeticModel.IntegralSupportData w.A k) (hZEqSmul : ∀ v, E.z v = g v • z) (hMappedLiftEq2 : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : ℤ); 0, 1])
    {R : ℕ} (hRConstant : ∀ v, E.R v = R) {Q : ℕ} (hQ : 1 ≤ Q)
    (hReductionEstimates2 : ∀ E' : LocalModels.Data2 (w.A.res P).M k, E.IsReduction P E' →
      dist (w.A.restrictValue P ((E.h w.A.mass).eval2 (intPairToRat ((Q : ℤ), 1))))
          ((E'.h (w.A.res P).mass).eval2 (((Q : ℤ) : algClosureZMod P), ((1 : ℤ) : algClosureZMod P))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.A.restrictValue P ((E.h w.A.mass).eval2 (intPairToRat (-((v : ℕ) : ℤ), 1))))
          ((E'.h (w.A.res P).mass).eval2 (((-((v : ℕ) : ℤ) : ℤ) : algClosureZMod P), ((1 : ℤ) : algClosureZMod P))) ≤ 1)
    {E₁ E₂ : SampleDomain → ZMod ((P : ℕ) ^ 1)} (hE : Uniform2 (pair2 E₁ E₂))
    (hShiftCondition : ∀ v : ℕ, v < k → IsApproximateReduction τ (fun o => E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
      (lift2 (shift2 X fun o => -(v : ℤ) * lift2 Y o))) :
    dist (w.A.restrictValue P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.eval2 (intPairToRat ((Q : ℤ), 1))).center2))
        (w.digitCone P (fun μ => reduceProfile k f μ / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E₁) ⊞₂
          w.digitCone P (fun μ => (f μ - reduceProfile k f μ) / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E₂)) ≤ f₀ + 4 / l ∧
      ∑ v, pairing2 (E.z v) (E.supportFiltration.eval2 (intPairToRat (-((v : ℕ) : ℤ), 1))) - norm2 (E.eval2 (intPairToRat ((Q : ℤ), 1))) ^ 2 ≤
        k * (2 * (∫ μ, (reduceProfile k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
          20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by
  classical
  set c := w.core P
  set D := w.digits P
  set F : ℝ → ℝ≥0 := cut2 P f with hFEq5
  have hSetEqIoo : AuxiliaryTheory.CoordinateModels.admissibleInterval (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ) := w.uniform_zilber_pink_of_reduction.1 P
  have hlPos : (0 : ℝ) < l := by linarith
  have hCoeToNNRealL : ((l.toNNReal : ℝ≥0) : ℝ) = l := Real.coe_toNNReal _ hlPos.le
  have hFLeSmallF : ∀ μ, F μ ≤ f μ := fun μ => Set.indicator_le_self _ _ μ
  have hFMeasurable : Measurable F := measurable_cut_out_in_weight hSetEqIoo hfm
  have hFLeL : ∀ μ, (F μ : ℝ) ≤ l := fun μ => le_trans (by exact_mod_cast hFLeSmallF μ) (hfl μ)
  have hFLeMu : ∀ μ, 0 ≤ μ → (F μ : ℝ) ≤ μ := fun μ h => le_trans (by exact_mod_cast hFLeSmallF μ) (hfμ μ h)
  have hFs : ∀ μ, F μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ h =>
    hsupp μ fun h0 => h (le_antisymm (h0 ▸ hFLeSmallF μ) bot_le)
  have hFLeToNNReal : ∀ μ, F μ ≤ l.toNNReal := fun μ => by
    rw [← NNReal.coe_le_coe, hCoeToNNRealL]; exact hFLeL μ
  have hFAdmissible : isAdmissibleWeight (P : ℕ) F := admissible_weight_of_measurable_bounded hFMeasurable hFLeToNNReal
  have hApproxAdmissible : isAdmissibleWeight (P : ℕ) (reduceProfile k F) :=
    admissible_weight_of_measurable_bounded (measurable_shaveStep k hFMeasurable) fun μ => le_trans (shaveStep_le k F μ) (hFLeToNNReal μ)
  have hDiffAdmissible : isAdmissibleWeight (P : ℕ) (F - reduceProfile k F) :=
    admissible_weight_of_measurable_bounded (hFMeasurable.sub (measurable_shaveStep k hFMeasurable)) fun μ => le_trans tsub_le_self (hFLeToNNReal μ)
  set e₁ : SampleDomain → ZMod (P : ℕ) := fun ω => slotCompression (P : ℕ) 0 (E₁ ω) - (Q : ZMod (P : ℕ)) * slotCompression (P : ℕ) 0 (E₂ ω)
  set e₂ : SampleDomain → ZMod (P : ℕ) := slotCompression (P : ℕ) 0 ∘ E₂
  have hd : Uniform2 (pair2 (slotCompression (P : ℕ) 0 ∘ E₁) e₂) := nondegenerate_digit_comp2 hE
  have he : Uniform2 (pair2 e₁ e₂) := nondegenerate_update_unimodular hd _
  have hint' : ∀ v, LocalModels.IsIntegerStep (w.A.restrictValue P (E.z v)) R := fun v => ArithmeticModel.bounded_by_reduce P (hRConstant v ▸ E.int v)
  set E' : LocalModels.Data2 (w.A.res P).M k :=
    Branch2.chartData (Branch2.branch_space_injective (algClosureZMod P) (P : ℕ) hKLeP) (fun v => w.A.restrictValue P (E.z v)) R hint'
  have hERelation : E.IsReduction P E' := ⟨fun v => by simp [E', Branch2.chartData, hMappedLiftEq2 v], fun v => rfl,
    funext fun v => (hRConstant v).symm⟩
  have hGDef : ∀ v, E'.g v = intMatrixCast _ !![1, ((v : ℕ) : ℤ); 0, 1] := fun v => rfl
  obtain ⟨goodWitness, hGoodSpec⟩ := hReductionEstimates2 E' hERelation
  have hloc : ∀ v : ℕ, Loc (lift2 (shift2 X fun o => -(v : ℤ) * lift2 Y o)) := fun v =>
    (hX.pair2 hY).comp (fun x : ZMod q₀ × ZMod q' => ((x.1 + ((-(v : ℤ) * ((x.2.val : ℕ) : ℤ) : ℤ) : ZMod q₀)).val : ℤ))
  have hDistBound : ∀ v : Fin k, dist (E'.z v) (c.shiftIncrement (D.digitCone F fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω)) ≤
      l * f₀ + 2 := by
    intro v
    set shiftedCombo : SampleDomain → ZMod ((P : ℕ) ^ 1) := fun o => E₁ o - ((Q + (v : ℕ) : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o
    have hSliceGood := hShiftCondition v v.2
    have hCombEq : (fun ω => e₁ ω - ((v : ℕ) : ZMod (P : ℕ)) * e₂ ω) = slotCompression (P : ℕ) 0 ∘ shiftedCombo := by
      funext ω
      simp only [e₁, e₂, shiftedCombo, Function.comp, slot_zero_sub_natCast_mul]
      push_cast
      ring
    have hCompNondeg : Uniform2 (slotCompression (P : ℕ) 0 ∘ shiftedCombo) := nondegenerate_slot_pair hSliceGood.1
    have hRenameRel : IsApproximateReduction τ (rename2 (g v)⁻¹ shiftedCombo) (lift2 X) := by
      have h1 := hSliceGood.rename2 (hloc v) (g v)⁻¹
      have h2 : rename2 (g v)⁻¹ (lift2 (shift2 X fun o => -((v : ℕ) : ℤ) * lift2 Y o)) = lift2 X := by
        rw [← hg v]
        funext ω
        simp only [rename2, lift2, Function.comp_apply, InvMemClass.coe_inv, Equiv.Perm.inv_def, Equiv.symm_symm,
          Equiv.symm_apply_apply]
      rwa [h2] at h1
    have hSupportEq : w.digitCone P f (slotCompression (P : ℕ) 0 ∘ rename2 (g v)⁻¹ shiftedCombo) =
        l.toNNReal • w.digitCone P (fun μ => f μ / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ rename2 (g v)⁻¹ shiftedCombo) := by
      have hU : Uniform2 (slotCompression (P : ℕ) 0 ∘ rename2 (g v)⁻¹ shiftedCombo) := nondegenerate_slot_pair hRenameRel.1
      unfold Setup2.digitCone
      rw [cut_out_in_weight_div_const, D.smul hFAdmissible hU, c.shift_increment_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [hCombEq]
    show dist (w.A.restrictValue P (E.z v)) (w.digitCone P f (slotCompression (P : ℕ) 0 ∘ shiftedCombo)) ≤ l * f₀ + 2
    rw [hZEqSmul v]
    rw [w.dist_reduce_smul_eq P (g v) z hFAdmissible hCompNondeg]
    change dist (w.A.restrictValue P z) (w.digitCone P f (slotCompression (P : ℕ) 0 ∘ rename2 (g v)⁻¹ shiftedCombo)) ≤ l * f₀ + 2
    calc dist (w.A.restrictValue P z) (w.digitCone P f (slotCompression (P : ℕ) 0 ∘ rename2 (g v)⁻¹ shiftedCombo))
        ≤ dist (w.A.restrictValue P z) (w.A.restrictValue P (l.toNNReal • y)) +
            dist (w.A.restrictValue P (l.toNNReal • y)) (w.digitCone P f (slotCompression (P : ℕ) 0 ∘ rename2 (g v)⁻¹ shiftedCombo)) :=
          dist_triangle _ _ _
      _ ≤ 2 + l * f₀ := by
          gcongr
          · exact le_trans (AuxiliaryTheory.PrimeCoordinates.lipschitz_reduce P z _) hz
          · rw [ArithmeticModel.reduce_smul, hSupportEq, MetricCone.dist_smul_smul, hCoeToNNRealL]
            exact mul_le_mul_of_nonneg_left (hy _ hRenameRel) hlPos.le
      _ = l * f₀ + 2 := by ring
  have hδ : 0 ≤ l * f₀ + 2 := by positivity
  have hf2 := log_integral_cut_out_sq_le hSetEqIoo hfm hl hfl hfμ hsupp
  set h : ℤ → (w.A.res P).M.F := fun s => w.A.restrictValue P ((E.h w.A.mass).eval2 (intPairToRat (s, 1))) with hDef2
  have hQ' : dist (h Q) ((E'.h (w.A.res P).mass).eval2 (((Q : ℤ) : algClosureZMod P), 1)) ≤ 1 := by
    simpa [h] using goodWitness
  have hv' : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ)))
      ((E'.h (w.A.res P).mass).eval2 (((-((v : ℕ) : ℤ) : ℤ) : algClosureZMod P), 1)) ≤ 1 := fun v => by
    simpa [h] using hGoodSpec v
  obtain ⟨hA, hB⟩ := gram_sum_sub_norm_sq_le_profile_error c D hk hKLeP hFAdmissible hl hδ hFLeL hFLeMu hFs hf2 hPowLe49 he (fun v => E'.z v) E' rfl
    hGDef hDistBound (Q : ℤ) h hQ' hv'
  have hoff := Branch2.branch_integral_support_is_adapted E hMappedLiftEq2 hQ
  have hFiberEval : w.A.restrictValue P (E.eval2 (intPairToRat ((Q : ℤ), 1))) = h Q := by
    simp only [h]
    rw [show (E.h w.A.mass) = E.supportFiltration from rfl, LocalModels.Data2.supportFiltration_eval_of_adapted _ hoff]
  have hE1Nondeg : Uniform2 E₁ := nondegenerate_fst_of_pair hE
  have hE2Nondeg : Uniform2 E₂ := nondegenerate_snd_of_pair hE
  refine ⟨?_, ?_⟩
  · have hQMem : (Q : ℤ) ∈ insert (Q : ℤ) ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)) :=
      Finset.mem_insert_self _ _
    have hA1 := hA (Q : ℤ) hQMem
    have hQCombEq : (fun ω => e₁ ω + (((Q : ℤ) : ℤ) : ZMod (P : ℕ)) * e₂ ω) = slotCompression (P : ℕ) 0 ∘ E₁ := by
      funext ω
      simp only [e₁, e₂, Function.comp, Int.cast_natCast]
      ring
    rw [hQCombEq] at hA1
    set T' := c.shiftIncrement (D.digitCone (reduceProfile k F) (slotCompression (P : ℕ) 0 ∘ E₁) ⊞₂ D.digitCone (F - reduceProfile k F) e₂) with hTPrimeDef
    have hc1 : cut2 (P : ℕ) (reduceProfile k f) = reduceProfile k F := by
      simp only [F, cut2, shave_step_indicator]
    have hCutOutEq : cut2 (P : ℕ) (fun μ => f μ - reduceProfile k f μ) = F - reduceProfile k F := by
      funext μ
      simp only [F, cut2, shave_step_indicator, Pi.sub_apply]
      by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval (P : ℕ)
      · simp [Set.indicator_of_mem hμ]
      · simp [Set.indicator_of_notMem hμ]
    have hT : w.digitCone P (fun μ => reduceProfile k f μ / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E₁) ⊞₂
        w.digitCone P (fun μ => (f μ - reduceProfile k f μ) / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E₂) = l.toNNReal⁻¹ • T' := by
      unfold Setup2.digitCone
      rw [cut_out_in_weight_div_const, cut_out_in_weight_div_const, hc1, hCutOutEq, D.smul hApproxAdmissible (nondegenerate_slot_pair hE1Nondeg), D.smul hDiffAdmissible (nondegenerate_slot_pair hE2Nondeg), c.shift_increment_smul,
        c.shift_increment_smul, hTPrimeDef, c.shift_increment_box, MetricCone.smul_box]
    have : (w.core P).W'.IsDense := (w.core P).dense
    have hFirstMomentZero : T'.mean2 = 0 := by
      rw [hTPrimeDef, (c.pushforward_law_and_first_moment _).2]
      exact InFixedPolar.mean2 (AuxiliaryTheory.CoordinateModels.ProjectiveAction.inFixedPolar_box (D.symmetric2 hApproxAdmissible) (D.symmetric2 hDiffAdmissible) hd)
    have hScaledMomentZero : (l.toNNReal⁻¹ • T').mean2 = 0 := by
      rw [Filtration2.degree_smul, hFirstMomentZero, mul_zero]
    have hAuxUnit : AuxiliaryTheory.mass2 ((w.A.res P).M.Sub Unit) = 1 := by
      rw [FiniteRankModel.lattice_unitDim_eq]
      exact (w.A.res P).mass
    rw [hT, Lift.reduce_centered, ArithmeticModel.reduce_smul, hFiberEval]
    have hKNe : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hLNeZero : l.toNNReal ≠ 0 := by simp; linarith
    have hScaleEq : l.toNNReal⁻¹ • T' = ((k : ℝ≥0) * l.toNNReal)⁻¹ • ((k : ℝ≥0) • T') := by
      rw [smul_smul]
      congr 1
      field_simp
    calc dist ((((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q).center2) (l.toNNReal⁻¹ • T')
        ≤ dist (((k : ℝ≥0) * l.toNNReal)⁻¹ • h Q) (l.toNNReal⁻¹ • T') := (dist_truncation_le hAuxUnit _ hScaledMomentZero).1
      _ = ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * dist (h Q) ((k : ℝ≥0) • T') := by
          rw [hScaleEq, MetricCone.dist_smul_smul]
      _ ≤ ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) * (k * (l * f₀ + 2) + 2) := by gcongr
      _ ≤ f₀ + 4 / l := by
          have hKGeOne : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
          rw [NNReal.coe_inv, NNReal.coe_mul, hCoeToNNRealL, NNReal.coe_natCast]
          rw [inv_mul_le_iff₀ (by positivity)]
          have : k * l * (f₀ + 4 / l) = k * l * f₀ + 4 * k := by field_simp
          rw [this]
          nlinarith
  · have hint := integral_shave_cut_out_eq hSetEqIoo k hfm hfl hsupp hTwiceLLtP
    have hB' := hB
    rw [hint] at hB'
    have hsum : ∑ v, pairing2 (E.z v) (E.supportFiltration.eval2 (intPairToRat (-((v : ℕ) : ℤ), 1))) ≤
        ∑ v : Fin k, pairing2 (E'.z v) (h (-((v : ℕ) : ℤ))) :=
      Finset.sum_le_sum fun v _ => ArithmeticModel.inner_le_inner_reduce P _ _
    have hNormEq : norm2 (E.eval2 (intPairToRat ((Q : ℤ), 1))) = norm2 (h Q) := by
      rw [← hFiberEval, ArithmeticModel.norm_reduce]
    have hProdEq : 20 * (k : ℝ) ^ 2 * (l * f₀ + 2 + 2) * (l + (l * f₀ + 2) + 2) =
        20 * (k : ℝ) ^ 2 * (l * f₀ + 4) * (l + l * f₀ + 4) := by ring
    rw [hNormEq]
    linarith

end ZeroEstimates
