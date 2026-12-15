/- Reading edition
Combines rational place facts, an integral bound, a finite field model hypothesis, and
auxiliary estimates to obtain the input for frame height bounds.
-/

import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.SurfaceInequalities.D.DegreeEstimateInputsCompleted
import P.SurfaceInequalities.Q.QuadraticBoundFromRationalPlaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty.DefectWitness

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial Vojta
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

theorem frame_input_of_integral_bound (hPL : PlaceProperties) (hWeight28 : NonarchIntegralityNearBranch) (hIM : ScaledEmbeddingMassBound) (hSubspace3 : FiniteSetDefinedOverExtension) (hExistsBound3 : ArchimedeanSeparationRadii)
    (hTrace12 : PlaceNormalizedBasesExist) : EvaluationDetSupBound := by
  obtain ⟨c₁, t₁, hExistsBound3⟩ := hExistsBound3
  obtain ⟨c₂, t₂, hIM⟩ := hIM
  refine ⟨fun p => p.2.2.2.1 * (p.2.1 + 1) * Real.log p.2.1.factorial + p.2.2.2.1 * Real.log (2 *
    max (c₂ (p.1, p.2.1, p.2.2.1, ofReal2 (p.2.2.2.2.val / (p.2.2.2.1 * max (c₁ p.1) 0 + 1)))) 1) + p.2.2.2.2.val, ?_,
    fun N₀ N w r ε hε hN hw => ?_⟩
  · have h : ShiftChainCondition fun p : ℕ × ℕ × ℕ × ℕ × RealWithInverse => ofReal2 (p.2.2.2.2.val / (p.2.2.2.1 * max (c₁ p.1) 0 + 1)) :=
      ShiftChainCondition.bounded_mk_div (by fun_prop) (by fun_prop) fun p => le_add_of_nonneg_left (by positivity)
    refine ShiftChainCondition.real_add (ShiftChainCondition.real_add (ShiftChainCondition.real_mul (by fun_prop) (ShiftChainCondition.log_natCast (by fun_prop)))
      (ShiftChainCondition.real_mul (by fun_prop) (ShiftChainCondition.log_of_inv (ShiftChainCondition.real_mul (.const _) (ShiftChainCondition.real_max (t₂.comp
        (ShiftChainCondition.pair2 (by fun_prop) (ShiftChainCondition.pair2 (by fun_prop) (ShiftChainCondition.pair2 (by fun_prop) h)))) (.const _)))
        (ShiftChainCondition.bounded_inv_of_one_le _ fun p => one_le_mul_of_one_le_of_one_le one_le_two (le_max_right _ _))))) (by fun_prop)
  obtain ⟨constA, e₁, hConstA⟩ := hExistsBound3 N₀
  have hDenomPos : 0 < (r : ℝ) * max constA 0 + 1 := by positivity
  set δ : ℝ := ε / (r * max constA 0 + 1) with hDeltaDef
  have hδ : 0 < δ := div_pos hε hDenomPos
  have hScaledBoundLeEps : (r : ℝ) * δ * constA ≤ ε := by
    have h1 : (r : ℝ) * max constA 0 / (r * max constA 0 + 1) ≤ 1 := by
      rw [div_le_one hDenomPos]; linarith
    have h2 : (r : ℝ) * δ * max constA 0 = ε * ((r : ℝ) * max constA 0 / (r * max constA 0 + 1)) := by
      rw [hDeltaDef]; ring
    have h3 : (r : ℝ) * δ * constA ≤ (r : ℝ) * δ * max constA 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    nlinarith
  obtain ⟨constB, e₂, hConstB⟩ := hIM N₀ N w δ hδ
  set A' : ℝ := max constB 1 with hA'
  have hAOneLe : 1 ≤ A' := le_max_right _ _
  refine ⟨r * (N + 1) * Real.log N.factorial + r * Real.log (2 * A') + ε, by rw [hA', e₂, hDeltaDef, e₁], ?_⟩
  clear e₁ e₂
  intro F K _ _ _ _ _ _ n C X s b f hP hli hSpanEq
  have hmem : ∀ j, f j ∈ X.R w 0 := fun j => hSpanEq ▸ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨exceptionalSet, hExistsGamma⟩ := hTrace12 N₀ N w K X s b hP.branch hP.le hN hw r f hli hmem
  obtain ⟨secondSet, hZ2⟩ := hSubspace3 F K n C (Finset.univ.image f)
  refine ⟨exceptionalSet ∪ secondSet ∪ Finset.univ.image b, ?_⟩
  intro E _ _ _ hFE hFieldMem T
  have hb : ∀ i, IsInBaseField E (b i) := fun i => hFieldMem _ (by simp)
  choose b' hb' using hb
  obtain rfl : b = fun i => up (b' i) := funext fun i => (hb' i).symm
  obtain ⟨gamma, hγ⟩ := hExistsGamma E (fun a ha => hFieldMem a (by simp [ha]))
  choose transMatrix hLocalMatrix using hγ
  have hSecondSet := hZ2 E (fun a ha => hFieldMem a (by simp [ha]))
  have hs : s ≤ N₀ := by have := hP.le; omega
  have hinj : Function.Injective b' := fun i j h => hP.branch.inj (by simp only [h])
  obtain ⟨rr, outerRadius, hRadiusBounds, hsum⟩ := hConstA E s hs b' hinj
  have hHeightNonneg : 0 ≤ ht fun i => up (b' i) :=
    (hPL.part.1 (Fin s) (Fin s) _ _ fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  have hRatioGeOne : ∀ v, 1 ≤ outerRadius v / rr v := fun v => by
    have h0 := (hRadiusBounds v).2.1
    rw [le_div_iff₀ h0]; linarith [(hRadiusBounds v).1]
  have hX1 : ∀ v, 1 ≤ A' * (outerRadius v / rr v) ^ δ := fun v => by
    have := Real.one_le_rpow (hRatioGeOne v) hδ.le
    nlinarith
  set M : InfinitePlace E → ℕ := fun v => ⌈A' * (outerRadius v / rr v) ^ δ⌉₊ with hMDef
  have hM1 : ∀ v, A' * (outerRadius v / rr v) ^ δ ≤ M v := fun v => Nat.le_ceil _
  have hM2 : ∀ v, (M v : ℝ) ≤ 2 * A' * (outerRadius v / rr v) ^ δ := fun v => by
    have := Nat.ceil_lt_add_one (show 0 ≤ A' * (outerRadius v / rr v) ^ δ by linarith [hX1 v])
    have h' : (M v : ℝ) = (⌈A' * (outerRadius v / rr v) ^ δ⌉₊ : ℝ) := rfl
    linarith [hX1 v]
  have hMPos : ∀ v, (0 : ℝ) < M v := fun v => by linarith [hX1 v, hM1 v]
  have hLogMLe : ∀ v, Real.log (M v) ≤ Real.log (2 * A') + δ * Real.log (outerRadius v / rr v) :=
    fun v => by
    have h1 := Real.log_le_log (hMPos v) (hM2 v)
    have hp : 0 < outerRadius v / rr v := by linarith [hRatioGeOne v]
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp] at h1
    exact h1
  have hSmulRowSum : ∀ (c : E) (g : Matrix (Fin r) (Fin r) E) i,
      ∑ j, up ((c • g) i j) • f j = up c • ∑ j, up (g i j) • f j := by
    intro c g i
    simp [Matrix.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]
  have hRowSumMem : ∀ (g : Matrix (Fin r) (Fin r) E) i, ∑ j, up (g i j) • f j ∈ X.R w 0 :=
    fun g i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j)
  have hInfDetMulEqOne : ∀ v : InfinitePlace E,
      v (transMatrix v.1).det * evaluationDetSup (T.inf v) X (fun i => up (b' i)) N w f = 1 :=
    fun v => (hLocalMatrix v.1 (T.inf v) (T.inf_eq v)).1
  have hFinDetMulEqOne : ∀ v : FinitePlace E,
      v (transMatrix v.1).det * evaluationDetSup (T.fin v) X (fun i => up (b' i)) N w f = 1 :=
    fun v => (hLocalMatrix v.1 (T.fin v) (T.finPow v)).1
  have hInfSmul : ∀ (v : InfinitePlace E) (c : E) (g : Matrix (Fin r) (Fin r) E),
      v (c • g).det = v c ^ r * v g.det := by
    intro v c g; rw [Matrix.det_smul, Fintype.card_fin, map_mul, map_pow]
  have hFinSmul : ∀ (v : FinitePlace E) (c : E) (g : Matrix (Fin r) (Fin r) E),
      v (c • g).det = v c ^ r * v g.det := by
    intro v c g; rw [Matrix.det_smul, Fintype.card_fin, map_mul, map_pow]
  have hInfInvM : ∀ v : InfinitePlace E, v (((M v : ℚ)⁻¹ : ℚ) : E) = (M v : ℝ)⁻¹ :=
    fun v => by
    rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀, ← v.norm_embedding_eq, map_natCast,
      Complex.norm_natCast]
  have hFactorialNeZero : ((N.factorial : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
  have hFinFactorialPos : ∀ v : FinitePlace E, 0 < v ((N.factorial : ℕ) : E) := fun v =>
    FinitePlace.pos_iff.2 hFactorialNeZero
  obtain ⟨hsupp, hFactorialLogSum⟩ := (hPL.plain E).2.2.2.2 N.factorial (Nat.factorial_ne_zero N)
  set q : InfinitePlace E → ℚ := fun v => ((M v : ℚ))⁻¹ with hqDef2
  have hQCastNeZero : ∀ v, ((q v : ℚ) : E) ≠ 0 := fun v => by
    have : (M v : ℚ) ≠ 0 := by exact_mod_cast (hMPos v).ne'
    exact Rat.cast_ne_zero.2 (inv_ne_zero this)
  refine ⟨fun v => ((q v : ℚ) : E) • transMatrix v.1,
    fun v => (((N.factorial : ℕ) : E) ^ (N + 1)) • transMatrix v.1,
    ⟨fun j => hSecondSet (f j) (Finset.mem_image_of_mem f (Finset.mem_univ j)), ⟨hli, hSpanEq⟩,
      ?_, ?_, ?_⟩, ?_⟩
  ·
    intro v
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_smul]
      refine mul_ne_zero (pow_ne_zero _ (hQCastNeZero v)) fun h => ?_
      have := hInfDetMulEqOne v
      rw [h, map_zero, zero_mul] at this
      exact zero_ne_one this
    · intro i σ hσ
      rw [hSmulRowSum]
      have hUpRatCast : up ((q v : ℚ) : E) = ((q v : ℚ) : Qbar) := map_ratCast _ _
      rw [hUpRatCast]
      set v' : AbsoluteValue Qbar ℝ := (NormedField.toAbsoluteValue ℂ).comp σ.injective
        with hVPrimeDef
      have hv' : ∀ a, v' a = ‖σ a‖ := fun a => by
        rw [hVPrimeDef, AbsoluteValue.comp_apply, NormedField.toAbsoluteValue_apply]
      have hVPrimeUp : ∀ a : E, v' (up a) = v.1 a := fun a => by rw [hv']; exact hσ a
      obtain ⟨_, hSmall38⟩ := hLocalMatrix v.1 v' hVPrimeUp
      have hPlaceEqNorm : (⇑v' : Qbar → ℝ) = fun a => ‖σ a‖ := funext hv'
      rw [hPlaceEqNorm] at hSmall38
      refine hConstB K X s _ hP.branch hP.le hN hw σ (rr v) (outerRadius v) _ (hRowSumMem _ i) (hSmall38 i)
        ⟨(hRadiusBounds v).2.1, fun i j hij => ?_⟩ (q v) ?_
      · show rr v ≤ ‖σ (up (b' i) - up (b' j))‖ ∧
          ‖σ (up (b' i) - up (b' j))‖ ≤ outerRadius v
        rw [← map_sub, hσ]; exact (hRadiusBounds v).2.2 i j hij
      · have hqr : ((q v : ℚ) : ℝ) = (M v : ℝ)⁻¹ := by simp [hqDef2]
        rw [hqr, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ (hMPos v), mul_one]
        calc constB * (outerRadius v / rr v) ^ δ ≤ A' * (outerRadius v / rr v) ^ δ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.rpow_nonneg (by linarith [hRatioGeOne v]) _)
          _ ≤ M v := hM1 v
  ·
    intro v
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_smul]
      refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hFactorialNeZero)) fun h => ?_
      have := hFinDetMulEqOne v
      rw [h, map_zero, zero_mul] at this
      exact zero_ne_one this
    · intro i v' V hVPrimeUp hV
      obtain ⟨_, hSmall38⟩ := hLocalMatrix v.1 v' hVPrimeUp
      have hna : IsNonarchimedean v' := valuation_gradient_step_holds.is_nonarchimedean_of_nat_cast_le_one2 v' fun m => by
        have := hVPrimeUp (m : E)
        rw [show up (m : E) = (m : Qbar) from map_natCast _ _] at this
        rw [this]
        exact valuation_gradient_step_holds.finitePlace_natCast_le_one8 v m
      obtain ⟨i0, hIndexEstimate⟩ :=
        hWeight28 N₀ N w K X s _ hP.branch hP.le hN hw v' hna _ (hRowSumMem _ i) (hSmall38 i) V hV
      refine ⟨_, hIndexEstimate, X.x - algebraMap Qbar K (up (b' i0)), ?_, ?_⟩
      · show C.IsDefinedOver E _
        intro γ hγ
        rw [map_sub, valuation_gradient_step_holds.defined_over_mono C hFE hP.rat γ hγ, C.hFixed66, hγ]
      · have hD : X.D (X.x - algebraMap Qbar K (up (b' i0))) = 1 := by
          rw [map_sub, X.hD, X.D.map_algebraMap, sub_zero]
        have hu : X.x - algebraMap Qbar K (up (b' i0)) ≠ 0 := fun h => by
          rw [h, map_zero] at hD
          exact zero_ne_one hD
        have hc : algebraMap Qbar K (up (((N.factorial : ℕ) : E) ^ (N + 1))) =
            ((N.factorial : ℕ) : K) ^ (N + 1) := by simp [up]
        beta_reduce
        rw [hSmulRowSum, hD, Algebra.smul_def, hc, div_pow, one_pow, mul_one_div, mul_div_assoc,
          div_self (pow_ne_zero _ hu), mul_one]
  ·
    refine (hsupp.union (gamma T)).subset fun v hWitness => ?_
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    have hLogFactorialZero : Real.log (v ((N.factorial : ℕ) : E)) = 0 := by
      by_contra hNonzero; exact h1 hNonzero
    have h2' : evaluationDetSup (T.fin v) X (fun i => up (b' i)) N w f = 1 := by simpa using h2
    have hFactorialValueOne := Real.eq_one_of_pos_of_log_eq_zero (hFinFactorialPos v) hLogFactorialZero
    have h3 := hFinDetMulEqOne v
    rw [h2', mul_one] at h3
    apply hWitness
    show v ((((N.factorial : ℕ) : E) ^ (N + 1)) • transMatrix v.1).det = 1
    rw [hFinSmul, map_pow, hFactorialValueOne, h3]
    simp
  ·
    simp only [Ext.total_layout_size_le, TangentFrame.determinantNorm]
    have hInfQEqInvM : ∀ v : InfinitePlace E, v ((q v : ℚ) : E) = (M v : ℝ)⁻¹ := fun v => by
      rw [hqDef2]; exact hInfInvM v
    have hinf : ∀ v : InfinitePlace E,
        (v.mult : ℝ) * -Real.log (evaluationDetSup (T.inf v) X (fun i => up (b' i)) N w f)
          ≤ v.mult * Real.log (v ((((q v : ℚ) : E)) • transMatrix v.1).det)
            + v.mult * r * (Real.log (2 * A') + δ * Real.log (outerRadius v / rr v)) := by
      intro v
      have hDetNe51 : v (transMatrix v.1).det ≠ 0 := left_ne_zero_of_mul_eq_one (hInfDetMulEqOne v)
      have hQPowNeZero : v ((q v : ℚ) : E) ^ r ≠ 0 := by
        rw [hInfQEqInvM]; exact pow_ne_zero _ (inv_ne_zero (hMPos v).ne')
      rw [valuation_gradient_step_holds.neg_log_eq_log_of_mul_eq_one _ _ (hInfDetMulEqOne v), hInfSmul, Real.log_mul hQPowNeZero hDetNe51, Real.log_pow, hInfQEqInvM,
        Real.log_inv]
      have hm : (0 : ℝ) ≤ v.mult := Nat.cast_nonneg _
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left (hLogMLe v) (mul_nonneg hm hr)]
    have hI := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
    rw [Finset.sum_add_distrib] at hI
    have hm : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
      rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    have hInfSumBound : ∑ v : InfinitePlace E,
        (v.mult : ℝ) * r * (Real.log (2 * A') + δ * Real.log (outerRadius v / rr v))
        = r * Real.log (2 * A') * ∑ v : InfinitePlace E, (v.mult : ℝ)
          + r * δ * ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (outerRadius v / rr v) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hFinLogDet : ∀ v : FinitePlace E,
        Real.log (v ((((N.factorial : ℕ) : E) ^ (N + 1)) • transMatrix v.1).det)
          = -Real.log (evaluationDetSup (T.fin v) X (fun i => up (b' i)) N w f)
            + (r * (N + 1)) * Real.log (v ((N.factorial : ℕ) : E)) := by
      intro v
      have hDetNe51 : v (transMatrix v.1).det ≠ 0 := left_ne_zero_of_mul_eq_one (hFinDetMulEqOne v)
      rw [hFinSmul, map_pow, ← pow_mul, Real.log_mul (pow_ne_zero _ (hFinFactorialPos v).ne') hDetNe51,
        Real.log_pow, valuation_gradient_step_holds.neg_log_eq_log_of_mul_eq_one _ _ (hFinDetMulEqOne v)]
      push_cast; ring
    have ha : (Function.support fun v : FinitePlace E =>
        -Real.log (evaluationDetSup (T.fin v) X (fun i => up (b' i)) N w f)).Finite :=
      (gamma T).subset fun v hWitness => by
        rw [Function.mem_support] at hWitness
        simp only [Set.mem_ofPred_eq]
        intro h
        exact hWitness (by rw [h, Real.log_one, neg_zero])
    have hb2 : (Function.support fun v : FinitePlace E =>
        ((r : ℝ) * (N + 1)) * Real.log (v ((N.factorial : ℕ) : E))).Finite :=
      hsupp.subset fun v hWitness => by
        rw [Function.mem_support] at hWitness ⊢
        intro h
        exact hWitness (by rw [h, mul_zero])
    have hF :
        ∑ᶠ v : FinitePlace E, Real.log (v ((((N.factorial : ℕ) : E) ^ (N + 1)) • transMatrix v.1).det)
        = ∑ᶠ v : FinitePlace E, -Real.log (evaluationDetSup (T.fin v) X (fun i => up (b' i)) N w f)
          - (r * (N + 1)) * (finrank ℚ E * Real.log (N.factorial : ℕ)) := by
      rw [finsum_congr hFinLogDet, finsum_add_distrib ha hb2, ← mul_finsum, hFactorialLogSum]
      ring
    have key : (r : ℝ) * δ * (finrank ℚ E * (constA * ((ht fun i => up (b' i)) + 1)))
        ≤ finrank ℚ E * (ε * ((ht fun i => up (b' i)) + 1)) := by
      have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
      have e1 : (r : ℝ) * δ * constA * ((ht fun i => up (b' i)) + 1)
          ≤ ε * ((ht fun i => up (b' i)) + 1) :=
        mul_le_mul_of_nonneg_right hScaledBoundLeEps (by linarith)
      calc _ = (finrank ℚ E : ℝ) * ((r : ℝ) * δ * constA * ((ht fun i => up (b' i)) + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 hd
    have hsum' := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ r * δ by positivity)
    rw [hInfSumBound, hm] at hI
    linarith [hI, hF, key, hsum']

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty.DefectWitness

namespace ArithmeticCore.Vojta

open BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.HodgeIndexProperty

theorem effective_frame_input : EvaluationSupReduction := fun g m =>
  DefectWitness.frame_input_of_integral_bound g.place (nonarch_integrality_step_holds g.val g.valuation2 (branch_taylor_bound_step_holds g.saturated_of_lift_base g.val g.valuationData3.eq progression_interpolation_holds)) m finite_field_model_step_holds
    (DefectWitness.quadratic_bound_of_rational_places g.place) (place_normalization_step_holds g.saturated_of_lift_base g.valuationData3.eq (grid_point_count_holds g.saturated_of_lift_base g.val) det_normalization_step_holds)

end ArithmeticCore.Vojta
