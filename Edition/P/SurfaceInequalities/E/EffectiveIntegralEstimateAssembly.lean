/- Reading edition
Combines two integral estimates using closure under minima and variable powers to obtain a
uniform bound with effectively controlled constants.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.SurfaceInequalities.D.DegreeEstimateInputsCompleted
import P.SurfaceInequalities.E.ExplicitTripleParameterEstimate
import P.SurfaceInequalities.E.EffectiveIntegralBoundFromValuations
import P.SurfaceInequalities.C.ComplexRadialKernelIntegralBound

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty.DefectWitness

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial Vojta
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

theorem shift_chain_condition_min {α : Type} [HasSize α] {f g : α → ℝ} (hf : ShiftChainCondition fun a => ofReal2 (f a)) (hg : ShiftChainCondition fun a => ofReal2 (g a)) :
    ShiftChainCondition fun a => ofReal2 (min (f a) (g a)) := (hf.pair2 hg).of_sz_le fun a => by
  rcases min_choice (f a) (g a) with h | h <;> rw [h]
  exacts [Nat.le_add_right _ _, Nat.le_add_left _ _]

theorem shift_chain_condition_rpow_nat_half {α : Type} [HasSize α] {f : α → ℝ} {g : α → ℕ} (hf : ShiftChainCondition f) (hg : ShiftChainCondition g) (h : ∀ a, 1 ≤ f a) :
    ShiftChainCondition fun a => f a ^ ((g a : ℝ) / 2) := (hf.real_pow hg).of_abs_le3 fun a => by
  rw [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (h a)) _), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (h a) (half_le_self (Nat.cast_nonneg _))

theorem shift_chain_condition_min_exponent : ShiftChainCondition fun p : ℕ × ℕ × ℕ × RealWithInverse =>
    ofReal2 (min (2 * p.2.2.2.val / p.2.2.1) (1 / p.1 * (2 / p.2.2.1))) := by
  have h1 := ShiftChainCondition.bounded_nat_inv fun p : ℕ × ℕ × ℕ × RealWithInverse => p.1
  have h2 := ShiftChainCondition.bounded_nat_inv fun p : ℕ × ℕ × ℕ × RealWithInverse => p.2.2.1
  have h3 : ShiftChainCondition fun p : ℕ × ℕ × ℕ × RealWithInverse => p.2.2.2.val⁻¹ := ShiftChainCondition.bounded_val_inv (by fun_prop)
  have h4 : ShiftChainCondition fun p : ℕ × ℕ × ℕ × RealWithInverse => (p.1 : ℝ) := by fun_prop
  have h5 : ShiftChainCondition fun p : ℕ × ℕ × ℕ × RealWithInverse => (p.2.2.1 : ℝ) := by fun_prop
  refine shift_chain_condition_min (ShiftChainCondition.bounded_mk_of_inv ?_ ?_) (ShiftChainCondition.bounded_mk_of_inv ?_ ?_) <;> simp only [div_eq_mul_inv, mul_inv, inv_inv]
  · exact ShiftChainCondition.real_mul (by fun_prop) h2
  · exact ((ShiftChainCondition.const _).real_mul h3).real_mul h5
  · exact ((ShiftChainCondition.const _).real_mul h1).real_mul ((ShiftChainCondition.const _).real_mul h2)
  · exact ((ShiftChainCondition.const _).real_mul h4).real_mul ((ShiftChainCondition.const _).real_mul h5)

theorem integral_bound_of_two_estimates (hV : Val.BoxEstimates) (hIP : ArchimedeanDecayEstimate) (hInput60 : ComplexAnnulusIntegralBound) : ScaledEmbeddingMassBound := by
  obtain ⟨c₁, t₁, hIP⟩ := hIP
  obtain ⟨c₂, t₂, hInput60⟩ := hInput60
  refine ⟨fun p => max (c₁ (p.1, p.2.1, p.2.2.1)) 0 * ((p.1 : ℝ) ^ 2 *
    max (c₂ (ofReal2 (min (2 * p.2.2.2.val / p.2.2.1) (1 / p.1 * (2 / p.2.2.1))))) 0 + 1) ^ ((p.2.2.1 : ℝ) / 2),
    ShiftChainCondition.real_mul (by fun_prop) (shift_chain_condition_rpow_nat_half (ShiftChainCondition.real_add (ShiftChainCondition.real_mul (by fun_prop)
      ((t₂.comp shift_chain_condition_min_exponent).real_max (.const _))) (.const _)) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)),
    fun N₀ N w δ hδ => ?_⟩
  obtain ⟨A₁, e₁, hA₁⟩ := hIP N₀ N w
  by_cases hPos62 : 0 < w ∧ 0 < N₀
  swap
  · refine ⟨_, rfl, ?_⟩
    intro K _ _ _ X s b hB hdeg hN hw
    exfalso
    apply hPos62
    have := hB.two
    exact ⟨hw, by omega⟩
  obtain ⟨hw0, hNPos⟩ := hPos62
  have hwPos : (0 : ℝ) < w := by exact_mod_cast hw0
  have hNPosReal : (0 : ℝ) < N₀ := by exact_mod_cast hNPos
  set d : ℝ := min (2 * δ / w) (1 / N₀ * (2 / w)) with hd
  have hdPos : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨A₂, e₂, hA₂⟩ := hInput60 d hdPos
  set A₁' := max A₁ 0 with hPosCaseEq
  set A₂' := max A₂ 0 with hNegCaseEq
  set B : ℝ := (N₀ : ℝ) ^ 2 * A₂' + 1 with hBDef
  have hAOneNonneg : 0 ≤ A₁' := le_max_right _ _
  have hATwoNonneg : 0 ≤ A₂' := le_max_right _ _
  have hB0 : 0 < B := by positivity
  refine ⟨A₁' * B ^ ((w : ℝ) / 2), by rw [hBDef, hNegCaseEq, hPosCaseEq, e₁, e₂], ?_⟩
  clear e₁ e₂
  intro K _ _ _ X s b hB hdeg hN hw σ r R φ hφ hPhiBound hPhiAux q hq
  have hfin : FiniteDimensional Qbar⟮X.x⟯ K := (hV.exists_order_set_card_eq_finrank Qbar K X s b hB).2.1
  have hTwo := hB.two
  have hrR : r ≤ R := by
    have hOneNeZero : (⟨1, by omega⟩ : Fin s) ≠ ⟨0, by omega⟩ := by simp
    exact (hPhiAux.2 ⟨0, by omega⟩ ⟨1, by omega⟩ hOneNeZero).1.trans (hPhiAux.2 _ _ hOneNeZero).2
  have hr : 0 < r := hPhiAux.1
  have hR : 0 < R := hr.trans_le hrR
  set g : Fin s → ℂ → ℝ := fun i T =>
    min (‖T - σ (b i)‖ / r) (R / ‖T - σ (b i)‖) ^ d / ‖T - σ (b i)‖ ^ 2 with hg
  have hg0 : ∀ i T, 0 ≤ g i T := fun i T => by
    simp only [hg]
    positivity
  set scaleFactor : ℝ := (|(q : ℝ)| * A₁') ^ (2 / w : ℝ) with hCBound3
  have hScaleNonneg : 0 ≤ scaleFactor := by positivity
  have hCharBound : ∀ T : ℂ, ∀ χ : {χ : SmoothCurveData.embeddingsOver K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : Qbar) • φ)‖ₑ ^ (2 / w : ℝ) ≤ ENNReal.ofReal (scaleFactor * ∑ i, g i T) := by
    intro T χ
    have hNormEq : (fun a => ‖χ.1.1 (algebraMap Qbar K a)‖) = fun a => ‖σ a‖ :=
      funext fun a => by rw [← RingHom.comp_apply, χ.1.2]
    obtain ⟨i, hi⟩ := hA₁ K X s b hB hdeg hN hw χ.1.1 r R φ hφ (hNormEq ▸ hPhiBound) (hNormEq ▸ hPhiAux)
    have hρ : ‖χ.1.1 (X.x - algebraMap Qbar K (b i))‖ = ‖T - σ (b i)‖ := by
      rw [map_sub, χ.2, ← RingHom.comp_apply, χ.1.2]
    obtain ⟨hFirstPart, hSecondPart⟩ := hi _ rfl
    rw [hρ] at hFirstPart hSecondPart
    have hNormSmul : ‖χ.1.1 ((q : Qbar) • φ)‖ = |(q : ℝ)| * ‖χ.1.1 φ‖ := by
      rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply, χ.1.2, norm_mul, map_ratCast]
      simp
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hNormSmul]
    calc (|(q : ℝ)| * ‖χ.1.1 φ‖) ^ (2 / w : ℝ) ≤ scaleFactor * g i T := by
          have hbd' := hSecondPart.trans (mul_le_mul_of_nonneg_right (le_max_left A₁ 0)
            (by positivity))
          exact archimedean_mass_step_holds.point2 hw (norm_nonneg _) hFirstPart hr hR hAOneNonneg (abs_nonneg _)
            hdPos.le (min_le_right _ _) hbd'
      _ ≤ scaleFactor * ∑ j, g j T := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => hg0 j T) (Finset.mem_univ i)) hScaleNonneg
  have hWeightLe : indexWeight X ≤ N₀ := by omega
  have hSumBound : ∀ T : ℂ, (∑' χ : {χ : SmoothCurveData.embeddingsOver K σ // χ.1 X.x = T},
      ‖χ.1.1 ((q : Qbar) • φ)‖ₑ ^ (2 / w : ℝ)) ≤
        (N₀ : ENNReal) * ENNReal.ofReal (scaleFactor * ∑ i, g i T) := by
    intro T
    calc _ ≤ ∑' _ : {χ : SmoothCurveData.embeddingsOver K σ // χ.1 X.x = T},
          ENNReal.ofReal (scaleFactor * ∑ i, g i T) := ENNReal.tsum_le_tsum (hCharBound T)
      _ = _ := ENNReal.tsum_const _
      _ ≤ _ := by
          gcongr
          have h1 := archimedean_mass_step_holds.fiber_card_le_degree σ X.x T
          have h2 : (finrank Qbar⟮X.x⟯ K : ℕ∞) ≤ N₀ := by exact_mod_cast hWeightLe
          exact_mod_cast h1.trans h2
  have hG : ∀ T, ENNReal.ofReal (scaleFactor * ∑ i, g i T) =
      ENNReal.ofReal scaleFactor * ∑ i, ENNReal.ofReal (g i T) := fun T => by
    rw [ENNReal.ofReal_mul hScaleNonneg, ENNReal.ofReal_sum_of_nonneg (fun i _ => hg0 i T)]
  have hMeas : ∀ i, Measurable fun T : ℂ => ENNReal.ofReal (g i T) := fun i => by
    simp only [hg]
    fun_prop
  have hProdLeOne : (N₀ : ℝ) * scaleFactor * (s * (A₂' * (R / r) ^ d)) ≤ 1 := by
    have hsN : (s : ℝ) ≤ N₀ := by exact_mod_cast (show s ≤ N₀ by omega)
    have hOneLeRatio : 1 ≤ R / r := by rw [le_div_iff₀ hr]; linarith
    have hNonneg : 0 ≤ |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) := by positivity
    have hRpowLeOne := Real.rpow_le_one hNonneg hq (show (0 : ℝ) ≤ 2 / w by positivity)
    have hsplit : (|(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ)) ^ (2 / w : ℝ) =
        scaleFactor * B * (R / r) ^ (δ * (2 / w)) := by
      have hw' : (w : ℝ) / 2 * (2 / w) = 1 := by field_simp
      rw [show |(q : ℝ)| * (A₁' * B ^ ((w : ℝ) / 2) * (R / r) ^ δ) =
          (|(q : ℝ)| * A₁') * B ^ ((w : ℝ) / 2) * (R / r) ^ δ by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hB0.le, hw', Real.rpow_one, ← Real.rpow_mul (by positivity)]
    have hRpowLe : (R / r) ^ d ≤ (R / r) ^ (δ * (2 / w)) := by
      apply Real.rpow_le_rpow_of_exponent_le hOneLeRatio
      calc d ≤ 2 * δ / w := min_le_left _ _
        _ = δ * (2 / w) := by ring
    calc (N₀ : ℝ) * scaleFactor * (s * (A₂' * (R / r) ^ d))
        ≤ (N₀ : ℝ) * scaleFactor * (N₀ * (A₂' * (R / r) ^ d)) := by gcongr
      _ = scaleFactor * ((N₀ : ℝ) ^ 2 * A₂') * (R / r) ^ d := by ring
      _ ≤ scaleFactor * B * (R / r) ^ (δ * (2 / w)) := by
          gcongr
          simp only [hBDef]
          linarith
      _ ≤ 1 := hsplit ▸ hRpowLeOne
  unfold SmoothCurveData.embeddingMass
  calc ∫⁻ T : ℂ, ∑' χ : {χ : SmoothCurveData.embeddingsOver K σ // χ.1 X.x = T},
          ‖χ.1.1 ((q : Qbar) • φ)‖ₑ ^ (2 / w : ℝ)
      ≤ ∫⁻ T : ℂ, (N₀ : ENNReal) * ENNReal.ofReal (scaleFactor * ∑ i, g i T) :=
        MeasureTheory.lintegral_mono hSumBound
    _ = (N₀ : ENNReal) * ENNReal.ofReal scaleFactor * ∑ i, ∫⁻ T : ℂ, ENNReal.ofReal (g i T) := by
        simp_rw [hG, ← mul_assoc]
        rw [MeasureTheory.lintegral_const_mul' _ _ (by finiteness),
          MeasureTheory.lintegral_finsetSum _ (fun i _ => hMeas i)]
    _ ≤ (N₀ : ENNReal) * ENNReal.ofReal scaleFactor * ∑ _i : Fin s, ENNReal.ofReal (A₂' * (R / r) ^ d) := by
        gcongr with i
        exact (hA₂ (σ (b i)) r R hr hrR).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    _ = ENNReal.ofReal ((N₀ : ℝ) * scaleFactor * (s * (A₂' * (R / r) ^ d))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (p := (N₀ : ℝ) * scaleFactor) (by positivity),
          ENNReal.ofReal_mul (p := (N₀ : ℝ)) (by positivity),
          ENNReal.ofReal_mul (p := (s : ℝ)) (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hProdLeOne
    _ = 1 := ENNReal.ofReal_one

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty.DefectWitness

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.HodgeIndexProperty

theorem effective_integral_bound : EmbeddingMassReduction := fun g =>
  DefectWitness.integral_bound_of_two_estimates g.val (DefectWitness.integral_estimate_of_valuation_bounds g.val (DefectWitness.explicit_triple_parameter_bound g.saturated_of_lift_base g.val progression_interpolation_holds) (taylor_vanishing_at_branch_holds g.saturated_of_lift_base g.val) complex_polynomial_pointwise_holds)
    DefectWitness.radial_kernel_integral_le

end ArithmeticCore.Vojta
