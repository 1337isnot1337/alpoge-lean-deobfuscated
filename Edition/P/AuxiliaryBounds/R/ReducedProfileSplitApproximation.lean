/- Reading edition
Shows that, for suitably large parameters, a reduced point is approximated by the sum of
two weighted support points built from a halved ramp profile and its complement, with
error g(P) + S⁻².
-/

module
public import P.AuxiliaryBounds.S.SingleLayerConeIdentities
public import P.AuxiliaryBounds.C.CoupledModularShearApproximation
public import P.AuxiliaryBounds.R.ReducedProfileInterpolation
public import P.AuxiliaryBounds.I.IntegralSupportFiberDegreeBound
public import P.AuxiliaryBounds.I.IntegerStepRescaling
public import P.AuxiliaryBounds.R.RenamingShearOfNondegeneratePair
public import P.AuxiliaryBounds.R.ReducedProfileSecondMomentBound
public import P.AuxiliaryBounds.R.ReductionNodeDistanceBound
public import P.ZeroEstimates.S.ScaleHierarchyDenominatorErrorBound
public import P.ZeroEstimates.E.ErrorNumeratorScaleHierarchyBound
public import P.ZeroEstimates.P.ParameterHierarchyPrimeBounds
public import P.Auxiliary.S.SymmetricPowerGenericFiber
public import P.Auxiliary.S.SectionDegreeAndReductionEstimates
public import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

set_option maxHeartbeats 800000 in
theorem exists_reduced_profile_split_approx : ∃ c : ℕ, ∀ (w : Setup2) (ω : PrimeWeights2) (S G L l B e R₀ : ℝ) (k q₀ q' Q : ℕ)
    [NeZero q₀] [NeZero q'] (f : ℝ → ℝ≥0) (X : SampleDomain → ZMod q₀) (Y : SampleDomain → ZMod q') (y : w.A.M.F)
    (f₀ : Nat.Primes → ℝ),
    GrowthScale ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 → 1 ≤ Q → Real.log Q ≤ S ^ (1 / 4 : ℝ) →
    B ≤ l * S → e ≤ 2 * S ^ (-(1 / 2) : ℝ) →
    Uniform2 (pair2 X Y) → IsRat w.d y R₀ B → R₀ ≤ 100 * L ^ 2 → (∀ P, 0 ≤ f₀ P) → ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e →
    (∀ P ∈ ω.S, ∀ E : SampleDomain → ZMod ((P : ℕ) ^ 1), IsApproximateReduction (tau2 S) E (lift2 X) →
      dist (w.A.restrictValue P y) (w.digitCone P (fun μ => f μ / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E)) ≤ f₀ P) →
    (∀ P ∈ ω.S, ∃ E E₀ : SampleDomain → ZMod ((P : ℕ) ^ 1), Uniform2 (pair2 E E₀) ∧
      ∀ v : ℕ, v < k → IsApproximateReduction (tau2 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (lift2 (shift2 X fun o => -(v : ℤ) * lift2 Y o))) →
    ∃ (u : w.A.M.F) (g : Nat.Primes → ℝ),
      IsRat w.d u (S ^ 7)
        (B + Real.log Q * (2 * (∫ μ, (reduceProfile k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * L ^ c) ∧
      (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e + 7 / S ∧
      ω.ForMostGoodPrimes (S ^ 9)⁻¹ fun P => ∀ E E₀ : SampleDomain → ZMod ((P : ℕ) ^ 1), Uniform2 (pair2 E E₀) →
        (∀ v : ℕ, v < k → IsApproximateReduction (tau2 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
          (lift2 (shift2 X fun o => -(v : ℤ) * lift2 Y o))) →
        dist (w.A.restrictValue P u) (w.digitCone P (fun μ => reduceProfile k f μ / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E) ⊞₂
          w.digitCone P (fun μ => (f μ - reduceProfile k f μ) / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E₀)) ≤ g P + (S ^ 2)⁻¹ := by
  refine ⟨40, ?_⟩
  intro w ω S G L l B e R₀ k q₀ q' Q _ _ f X Y y f₀ hreg hL2 hLc hLogSLe hLogP hPowLeL hLogTwo hfm hfl hfμ hPairingSub hPl hThreeLeK
    hkLeLSq hPrimeParameterBound hLogQBound6 hB he hXY hy hR₀ hf₀ hFBound12 hFSum2 hExistsE3
  have hS : 100 ≤ S := hreg.1
  have hSPowLeG : S ^ 50 ≤ G := hreg.2.1
  have hΛ : G ^ 1000 ≤ ω.Λ := hreg.2.2.2
  have hSNonempty : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.weightSum3
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := hSNonempty
  have hOneLeL : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) hPowLeL
  have hLPos : 0 < l := by linarith
  have hLogLLe : Real.log l ≤ L := by
    have h1 := hPl P₀ hP₀
    have h2 := hLogP P₀ hP₀
    have h3 : l ≤ (P₀ : ℝ) := by nlinarith
    have := Real.log_le_log hLPos h3
    linarith
  have hOneLeK : 1 ≤ k := by omega
  have hThreeLeKReal : (3 : ℝ) ≤ k := by exact_mod_cast hThreeLeK
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hPrimeParameterBound
  obtain ⟨z, N, hZDef, hzint, hN, hZBound, hDV, hZAux⟩ := exists_integer_step_approx w.additionLawsExistIff hy hOneLeL
  set R : ℕ := N + 1 with hRDef
  have hGraded : LocalModels.IsIntegerStep z R := by
    refine ⟨hzint.1, ?_, ?_⟩
    · apply top_unique
      rw [← hzint.2.1]
      exact z.anti (by simp only [hRDef]; push_cast; linarith)
    · apply le_antisymm _ bot_le
      rw [← hzint.2.2]
      exact z.anti (by simp only [hRDef]; push_cast; linarith)
  have hR1 : (1 : ℝ) ≤ R := by simp [hRDef]
  have hRBound : (R : ℝ) ≤ 100 * l * L ^ 2 + 4 := by
    have : (R : ℝ) = N + 1 := by simp [hRDef]
    nlinarith
  choose g hXAction hYBound4 using fun v : Fin k => exists_renaming_shear_of_nondegenerate hXY ((v : ℕ) : ℤ)
  have hfin : ∀ v, w.A.isFiniteBasic (g v • z) := fun v => by
    rw [EquivariantModel.smul_eq_actOn]; exact hZDef.modularAction _
  have hint : ∀ v, LocalModels.IsIntegerStep (g v • z) R := fun v => by
    rw [EquivariantModel.smul_eq_actOn]; exact AuxiliaryTheory.EffectiveMixedShimuraModelForm.FiltrationApproximation.isIntegerStep_modularAction hGraded _
  set E := Branch2.branchIntegralSupportData (fun v => g v • z) R hfin hint with hEEq
  have hEz : ∀ v, E.z v = g v • z := fun v => rfl
  have hMappedLift : ∀ v, E.mappedLift v = !![1, ((v : ℕ) : ℤ); 0, 1] := fun v => rfl
  have hER : ∀ v, E.R v = R := fun v => rfl
  have hH : E.H = k := rfl
  have hTotalRadius : (E.degree2 : ℝ) = k * R := by
    simp [LocalModels.Data2.degree2, hER]
  have hDz : ∀ v, w.d.D (E.z v) = w.d.D z := fun v => by
    rw [hEz, EquivariantModel.smul_eq_actOn, DegreeTheory.D_modularAction _ _ hZDef]
  set M₀ : ℝ := 2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B) + ((k : ℝ) * R + 1) ^ 2 *
    (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) with hM5
  have hnb : ∀ p : ℤ × ℤ, ht p ≤ Real.log Q + Real.log k → w.d.nodeErrorBound 2000 E p ≤ M₀ := by
    intro p hp
    unfold DegreeTheory.nodeErrorBound
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hTotalRadius, hH]
    have h1 : (k : ℝ) * w.d.D z ≤ k * (l * B) := mul_le_mul_of_nonneg_left hDV (by positivity)
    have h3 : 0 ≤ ((k : ℝ) * R + 1) ^ 2 := by positivity
    have h4 : 0 ≤ 2000 * ((k : ℝ) * R + 1) ^ 2 := by positivity
    refine mul_le_mul_of_nonneg_left ?_ h4
    have := mul_le_mul_of_nonneg_left (show Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + ht p ≤
      Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k by linarith) h3
    linarith
  have hLogKNonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have hLogQNonneg : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  have hHtQ : ht ((Q : ℤ), 1) ≤ Real.log Q + Real.log k := by
    have : ht ((Q : ℤ), 1) = Real.log Q := by
      simp [ht, Int.natAbs_natCast, max_eq_left hPrimeParameterBound]
    linarith
  have hHtNeg : ∀ v : Fin k, ht (-((v : ℕ) : ℤ), 1) ≤ Real.log Q + Real.log k := by
    intro v
    have h1 : ht (-((v : ℕ) : ℤ), 1) = Real.log (max (v : ℕ) 1 : ℕ) := by simp [ht]
    have h2 : ((max (v : ℕ) 1 : ℕ) : ℝ) ≤ k := by
      exact_mod_cast max_le v.2.le hOneLeK
    have h3 : (0 : ℝ) < (max (v : ℕ) 1 : ℕ) := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_right _ _)
    have := Real.log_le_log h3 h2
    linarith
  have hNB := for_most_primes_generic_fiber_bounds w ω E Q (hnb _ hHtQ) fun v => hnb _ (hHtNeg v)
  have hErrLeInvS : ((k : ℝ) + 1) * (4 * ((E.degree2 : ℝ) + 1) * M₀ / ω.Λ) ≤ (S ^ 9)⁻¹ := by
    rw [hTotalRadius]
    exact error_div_lambda_le_inv_S_pow hS hSPowLeG hΛ hLc hL2 (by linarith) hkLeLSq hR1 hRBound hOneLeL hLogTwo hB hQR hLogQBound6
  have hInvSLeHalf : (S ^ 9)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) ≤ S ^ 9 := le_trans hS (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hf₀ P)) hFBound12
  obtain ⟨P₁, hP₁, hP1Good, hWeightedAverage⟩ := PrimeWeights2.ForMostGoodPrimes.exists_good_prime_weight_le ω hNB (by linarith) f₀ hf₀ hFBound12
  have hF0Le : f₀ P₁ ≤ 2 * e := by
    refine le_trans hWeightedAverage ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hX : Loc X := (nondegenerate_pair_iff.1 hXY).1.1
  have hY : Loc Y := (nondegenerate_pair_iff.1 hXY).2.1.1
  have hPrimeProps : ∀ P ∈ ω.S, (k : ℝ) ≤ (P : ℕ) ∧ 2 * l < (P : ℕ) ∧
      4 * k * l * √(Real.log (P : ℕ)) / (P : ℕ) ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * L ^ 2 + 6 ≤ S ^ 7 :=
    fun P hP => scale_hierarchy_prime_bounds hS hL2 hLc hPowLeL (hPl P hP) (hLogP P hP) hThreeLeKReal hkLeLSq
  have hprime : ∀ P ∈ ω.S, (∀ E' : LocalModels.Data2 (w.A.res P).M k, E.IsReduction P E' →
        dist (w.A.restrictValue P ((E.h w.A.mass).eval2 (intPairToRat ((Q : ℤ), 1))))
            ((E'.h (w.A.res P).mass).eval2 (((Q : ℤ) : algClosureZMod P), ((1 : ℤ) : algClosureZMod P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.A.restrictValue P ((E.h w.A.mass).eval2 (intPairToRat (-((v : ℕ) : ℤ), 1))))
            ((E'.h (w.A.res P).mass).eval2 (((-((v : ℕ) : ℤ) : ℤ) : algClosureZMod P), ((1 : ℤ) : algClosureZMod P))) ≤ 1) →
      ∀ {E₁ E₂ : SampleDomain → ZMod ((P : ℕ) ^ 1)}, Uniform2 (pair2 E₁ E₂) →
      (∀ v : ℕ, v < k → IsApproximateReduction (tau2 S) (fun o => E₁ o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₂ o)
        (lift2 (shift2 X fun o => -(v : ℤ) * lift2 Y o))) →
      dist (w.A.restrictValue P ((((k : ℝ≥0) * l.toNNReal)⁻¹ • E.eval2 (intPairToRat ((Q : ℤ), 1))).center2))
          (w.digitCone P (fun μ => reduceProfile k f μ / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E₁) ⊞₂
            w.digitCone P (fun μ => (f μ - reduceProfile k f μ) / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E₂)) ≤ f₀ P + 4 / l ∧
        ∑ v, pairing2 (E.z v) (E.supportFiltration.eval2 (intPairToRat (-((v : ℕ) : ℤ), 1))) - norm2 (E.eval2 (intPairToRat ((Q : ℤ), 1))) ^ 2 ≤
          k * (2 * (∫ μ, (reduceProfile k f μ : ℝ)) - ∫ μ, (f μ : ℝ)) +
            20 * (k : ℝ) ^ 2 * (l * f₀ P + 4) * (l + l * f₀ P + 4) := by
    intro P hP hPGood E₁ E₂ hE hShiftCondition
    have hPProps := hPrimeProps P hP
    exact secondMoment_le_reduceProfile w hThreeLeK (by exact_mod_cast hPProps.1) hfm hOneLeL hfl hfμ hPairingSub hPProps.2.1 hPProps.2.2.1 hX hY (hf₀ P)
      (hFSum2 P hP) hZAux g hXAction E hEz hMappedLift hER hPrimeParameterBound hPGood hE hShiftCondition
  set F := E.eval2 (intPairToRat ((Q : ℤ), 1)) with hFEq5
  have hoff := Branch2.branch_integral_support_is_adapted E hMappedLift hPrimeParameterBound
  have hFFinite : w.A.isFiniteBasic F := ArithmeticModel.finite_basic_data_fiber E.toData2 E.fin _
  have hFLift : IsBoundedBy F E.degree2 := Lift.bounded_of_integerStep2 (IntegralEvaluation.supportFiltration_eval_boundedBy E hoff)
  have hFirstMomentEq : ∀ v, (E.z v).mean2 = z.mean2 := fun v => by
    rw [hEz, EquivariantModel.smul_eq_actOn, EquivariantModel.degree_actOn]
  have hFirstMomentBound : |F.mean2| ≤ 2 * k := by
    rw [hFEq5, IntegralEvaluation.supportFiltration_degree_eq_sum E hoff, Finset.sum_congr rfl (fun v _ => hFirstMomentEq v), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left hZBound (Nat.cast_nonneg _)
  have hRat := IsRat.smul w.additionLawsExistIff (IsRat.center2 w.additionLawsExistIff hFFinite hFLift) (((k : ℝ≥0) * l.toNNReal)⁻¹)
  rw [← Filtration2.truncation_smul] at hRat
  have hc : ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) = 1 / ((k : ℝ) * l) := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hLPos.le, one_div]
  rw [hc] at hRat
  have hKLPos : (0 : ℝ) < k * l := by positivity
  obtain ⟨E₁, E₂, hELe, hESecond⟩ := hExistsE3 P₁ hP₁
  have hp₁ := (hprime P₁ hP₁ hP1Good hELe hESecond).2
  have hTowerBound := translation_fiber_D_upper w.additionLawsExistIff E hOneLeK (by omega : 1 ≤ R) hPrimeParameterBound hER hH hMappedLift
  have hSumD : ∑ v, w.d.D (E.z v) ≤ k * (l * B) := by
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hDV (by positivity)
  have ha : f₀ P₁ ≤ 4 * S ^ (-(1 / 2) : ℝ) := by linarith
  have hMainBound := error_quotient_le_mul_pow_forty hS hL2 hLc hPowLeL hLogLLe (hf₀ P₁) ha hLogQNonneg hLogQBound6 hThreeLeKReal hkLeLSq hR1 hRBound
  rw [div_le_iff₀ hKLPos] at hMainBound
  have hsz₁ := hPrimeProps P₁ hP₁
  refine ⟨_, f₀, hRat.mono ?_ ?_, hf₀, ?_, PrimeWeights2.ForMostGoodPrimes.mono ω hNB hErrLeInvS fun P hP hPGood E₁ E₂ hE hShiftCondition => ?_⟩
  · rw [hTotalRadius, div_mul_eq_mul_div, one_mul, div_le_iff₀ hKLPos]
    have h1 : (k : ℝ) * R + |F.mean2| ≤ k * (100 * l * L ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left hRBound (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      linarith
    have h2 : (k : ℝ) * (100 * l * L ^ 2 + 6) ≤ k * l * (100 * L ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left hOneLeL (by positivity : (0 : ℝ) ≤ 6 * k)
      linarith
    have h3 : (k : ℝ) * l * (100 * L ^ 2 + 6) ≤ k * l * S ^ 7 :=
      mul_le_mul_of_nonneg_left hsz₁.2.2.2.2 hKLPos.le
    linarith
  · generalize hI1 : (∫ μ, (reduceProfile k f μ : ℝ)) = eqUpper at hp₁ ⊢
    generalize hI2 : (∫ μ, (f μ : ℝ)) = eqLower at hp₁ ⊢
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hKLPos]
    have hm := mul_le_mul_of_nonneg_left hp₁ hLogQNonneg
    have hmid : Real.log Q * (2 * eqUpper / l - eqLower / l) * (k * l) = Real.log Q * (k * (2 * eqUpper - eqLower)) := by
      field_simp
    have hExpand : (B + Real.log Q * (2 * eqUpper / l - eqLower / l) + l * L ^ 40) * (k * l) =
        B * (k * l) + Real.log Q * (2 * eqUpper / l - eqLower / l) * (k * l) + l * L ^ 40 * (k * l) := by ring
    rw [hExpand, hmid]
    try rw [← hFEq5] at hTowerBound
    try rw [← hFEq5] at hm
    linarith
  · have : 0 ≤ 7 / S := by positivity
    linarith
  · have := (hprime P hP hPGood hE hShiftCondition).1
    linarith [(hPrimeProps P hP).2.2.2.1]

end ZeroEstimates
