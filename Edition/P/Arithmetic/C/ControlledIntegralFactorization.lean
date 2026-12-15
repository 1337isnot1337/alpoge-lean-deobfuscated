/- Reading edition
Constructs integral numerators and power denominators with prescribed archimedean bounds
and establishes a factorization with controlled Bézout coefficients and numerator norm.
-/

import P.Arithmetic.I.IntegralPointReductionStatements
import P.Arithmetic.B.BoundedPowerDenominatorFactorization
import P.NumberFields.C.CurveInputHeightNonnegativity
import P.NumberFields.B.BoundedIntegralFractionRepresentation
import P.NumberFields.P.PrincipalIdealRemainderBound

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
open NumberField Module IsDedekindDomain EffectiveDiophantineBounds.Construction3
open scoped nonZeroDivisors
open NumberFields (fieldConstant2 idealApproximationConstant small_ideal_element_of_approximation principal_ideal_approximation two_le_ideal_approximation_constant three_mul_approx_const_le_exp
  one_le_field_constant2)
variable {F : Type} [Field F] [NumberField F]

theorem exists_mem_ideal_with_infinite_place_bounds2 {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (r : InfinitePlace F → ℝ)
    (h : (Ideal.absNorm I : ℝ) ≤ Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * r w)) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F,
      2 * Real.exp (r w) ≤ w (u : F) ∧ w (u : F) ≤ Real.exp (2 * fieldConstant2 F + r w) := by
  obtain ⟨u, hu, hb⟩ := small_ideal_element_of_approximation F (I : FractionalIdeal (𝓞 F)⁰ F) (fun w => Real.exp (r w))
    (by rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hI) (fun _ => Real.exp_pos _) (by
      rw [FractionalIdeal.coeIdeal_absNorm]
      simp only [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      push_cast
      exact h)
  obtain ⟨u, hm, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have lo : ∀ w : InfinitePlace F, 2 * Real.exp (r w) ≤ w (u : F) := fun w =>
    (mul_le_mul_of_nonneg_right two_le_ideal_approximation_constant (Real.exp_pos _).le).trans (hb w).1
  refine ⟨u, hm, fun h0 => ?_, fun w => ⟨lo w, (hb w).2.trans ?_⟩⟩
  · have := lo (Classical.arbitrary _)
    rw [h0, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero] at this
    linarith [Real.exp_pos (r (Classical.arbitrary _))]
  · rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right three_mul_approx_const_le_exp (Real.exp_pos _).le

theorem exists_integral_power_denominator {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} (hScalarCondition : t ≠ 0)
    (hm : 1 ≤ m) (hS : ∀ v ∉ S, v.valuation F t ≤ 1) :
    ∃ x u : 𝓞 F, u ≠ 0 ∧ (x : F) = t * (u : F) ^ m ∧ ∀ w : InfinitePlace F,
      2 * Real.exp (StatementData.ht t + m * normalizedLogNormSum5 S - Real.log (max 1 (w t))) ≤ w ((u : F) ^ m) ∧
      w ((u : F) ^ m) ≤ Real.exp (StatementData.ht t + m * normalizedLogNormSum5 S + m * (2 * fieldConstant2 F) - Real.log (max 1 (w t))) := by
  have hPowDvdPow : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F).ne'
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold normalizedLogNormSum5
  obtain ⟨σ, hSigmaDef⟩ : ∃ σ, ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) = σ := ⟨_, rfl⟩
  have hfin := denominator_norm_prod_le_exp_height S hScalarCondition
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hfin
  have hAbsNLe : ∀ v : HeightOneSpectrum (𝓞 F), Ideal.absNorm v.asIdeal ≠ 0 := fun v h0 =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  obtain ⟨b, hbDef⟩ : ∃ b : Ideal (𝓞 F), ∏ v ∈ S, v.asIdeal ^ ((denominatorExponent5 v t + m - 1) / m) = b := ⟨_, rfl⟩
  have hSizeEq2 := rounded_ideal_norm_pow_le S t m
  rw [hbDef] at hSizeEq2
  have hNormAux8 : Ideal.absNorm b ≠ 0 := by
    rw [← hbDef, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [map_pow]; exact pow_ne_zero _ (hAbsNLe v)
  have hb : b ≠ ⊥ := fun h0 => hNormAux8 (Ideal.absNorm_eq_zero_iff.2 h0)
  have hQ : ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) = Real.exp σ := by
    rw [← hSigmaDef, Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_congr rfl fun v _ =>
      (Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (hAbsNLe v))).symm
  have hNormPowLe : (Ideal.absNorm b : ℝ) ^ m ≤ Real.exp ((finrank ℚ F : ℝ) * StatementData.ht t - Λ + m * σ) := by
    have h1 : ((Ideal.absNorm b ^ m : ℕ) : ℝ) ≤
        ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ denominatorExponent5 v t : ℕ) : ℝ) *
          ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ m := by
      exact_mod_cast hSizeEq2
    rw [Nat.cast_pow, hQ, ← Real.exp_nat_mul] at h1
    calc (Ideal.absNorm b : ℝ) ^ m ≤ _ := h1
      _ ≤ Real.exp ((finrank ℚ F : ℝ) * StatementData.ht t - Λ) * Real.exp (m * σ) := by gcongr
      _ = _ := by rw [← Real.exp_add]
  have hNormLe19 : (Ideal.absNorm b : ℝ) ≤ Real.exp (((finrank ℚ F : ℝ) * StatementData.ht t - Λ) / m + σ) := by
    have e1 : Real.exp (((finrank ℚ F : ℝ) * StatementData.ht t - Λ) / m + σ) ^ m =
        Real.exp ((finrank ℚ F : ℝ) * StatementData.ht t - Λ + m * σ) := by
      rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [e1]; exact hNormPowLe
  rw [hSigmaDef]
  obtain ⟨u, hUpperBound7, hu0, huw⟩ := exists_mem_ideal_with_infinite_place_bounds2 hb
    (fun w => (StatementData.ht t + m * (σ / finrank ℚ F) - Real.log (max 1 (w t))) / m) (hNormLe19.trans_eq (by
      congr 1
      simp only [← mul_div_assoc, mul_sub]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hΛ, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
      field_simp
      ring))
  rw [← hbDef] at hUpperBound7
  obtain ⟨x, hx⟩ := exists_mul_pow_integral hm hS hUpperBound7
  refine ⟨x, u, hu0, hx, fun w => ⟨?_, ?_⟩⟩
  · rw [map_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (huw w).1 m)
    rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two (by omega)) (Real.exp_pos _).le
  · rw [map_pow]
    refine (pow_le_pow_left₀ (w.1.nonneg _) (huw w).2 m).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    congr 1
    ring

theorem factorization_data_exists : Construction3 := by
  intro m F _ _ S t Y hm hSq hS hY
  have hPowDvdPow : (0 : ℝ) < finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hPlaceLower : ∀ w : InfinitePlace F, 1 / 2 ≤ w t := fun w => by
    have := hSq w.embedding; rwa [w.norm_embedding_eq] at this
  have hScalarCondition : t ≠ 0 := fun h0 => by
    have := hPlaceLower (Classical.arbitrary _)
    rw [h0, map_zero] at this; norm_num at this
  have hσ : 0 ≤ normalizedLogNormSum5 S := div_nonneg (Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _) hPowDvdPow.le
  have hfe := one_le_field_constant2 (F := F)
  have hh : 0 ≤ StatementData.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  obtain ⟨x, u, hu0, hx, hw⟩ := exists_integral_power_denominator hScalarCondition hm hS
  have hApproachValue : Y ≤ m * Y := le_mul_of_one_le_left (by linarith) hm1
  have hProdNonneg : 0 ≤ m * normalizedLogNormSum5 S := by positivity
  have hInd2 : m * normalizedLogNormSum5 S + m * (2 * fieldConstant2 F) ≤ 2 * (m * Y) := by
    have := mul_le_mul_of_nonneg_left hY (by linarith : (0 : ℝ) ≤ m)
    linarith
  have hPlaceBound9 : ∀ w : InfinitePlace F,
      w ((u : F) ^ m) ≤ Real.exp (StatementData.ht t + 2 * (m * Y) - Real.log (max 1 (w t))) :=
    fun w => (hw w).2.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨hnorm, hGramLower2⟩ := span_norm_and_logNorm_bounds hPlaceLower hScalarCondition hu0 hx hPlaceBound9
  have hx1 : ∀ w : InfinitePlace F, 1 ≤ w (x : F) := fun w => by
    have a : Real.exp (Real.log (max 1 (w t))) ≤ 2 * w t := by
      rw [Real.exp_log (by positivity)]; exact max_le (by linarith [hPlaceLower w]) (by linarith [hPlaceLower w])
    have b := mul_le_mul a (hw w).1 (by positivity) (by linarith [hPlaceLower w])
    rw [mul_left_comm, ← Real.exp_add, add_sub_cancel] at b
    rw [hx, map_mul]
    linarith [Real.one_le_exp (add_nonneg hh hProdNonneg)]
  have hx0 : x ≠ 0 := fun h0 => by
    have := hx1 (Classical.arbitrary _)
    rw [h0, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero] at this
    linarith
  have hEntry2 : 10 * (m : ℝ) * Y = 10 * (m * Y) := mul_assoc _ _ _
  rw [hEntry2]
  clear hw hInd2 hProdNonneg
  generalize (m : ℝ) * Y = Z at hApproachValue hPlaceBound9 hnorm ⊢
  generalize StatementData.ht t = h at hh hPlaceBound9 hnorm hGramLower2 ⊢
  have hwx : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp (h + 2 * Z) := fun w => by
    have a : w t ≤ Real.exp (Real.log (max 1 (w t))) := by
      rw [Real.exp_log (by positivity)]; exact le_max_right _ _
    have b := mul_le_mul a (hPlaceBound9 w) (w.1.nonneg _) (Real.exp_pos _).le
    rwa [← Real.exp_add, add_sub_cancel, ← map_mul, ← hx] at b
  have hwu : ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp ((h + 2 * Z) / m) := fun w => by
    refine (pow_le_pow_iff_left₀ (w.1.nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
    refine le_trans (map_pow w _ _).ge ((hPlaceBound9 w).trans (Real.exp_le_exp.2 ?_))
    linarith [Real.log_nonneg (le_max_left 1 (w t))]
  have hI : Ideal.span {x, u ^ m} ≠ ⊥ := fun h0 => hx0 (Ideal.span_eq_bot.1 h0 x (by simp))
  obtain ⟨m0, hmem, hmZeroAux, hmw⟩ := exists_mem_ideal_with_infinite_place_bounds2 hI (fun _ => 2 * Z) (by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, ← Real.log_le_iff_le_exp
      (by exact_mod_cast Nat.pos_of_ne_zero fun h0 => hI (Ideal.absNorm_eq_zero_iff.1 h0))]
    exact hnorm.trans_eq (by ring))
  obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.1 hmem
  obtain ⟨c, hWeightLeFour⟩ := principal_ideal_approximation F (c₂ * u ^ (m - 1)) x hx0
  have hBezout : m0 = (c₁ + c * u) * x + (c₂ * u ^ (m - 1) - c * x) * u := by
    rw [← hc, ← pow_sub_one_mul (by omega : m ≠ 0) u]; ring
  generalize c₁ + c * u = u1 at hBezout
  generalize c₂ * u ^ (m - 1) - c * x = hTransBound at hBezout hWeightLeFour
  have hρ : idealApproximationConstant F ≤ Real.exp (2 * Z) := by
    linarith [three_mul_approx_const_le_exp (F := F), two_le_ideal_approximation_constant (F := F),
      Real.exp_le_exp.2 (show 2 * fieldConstant2 F ≤ 2 * Z by linarith)]
  have hDivEq2 : (h + 2 * Z) / m ≤ h + 2 * Z := div_le_self (by linarith) hm1
  have hM0Bound : ∀ w : InfinitePlace F, w (m0 : F) ≤ Real.exp (4 * Z) :=
    fun w => (hmw w).2.trans (Real.exp_le_exp.2 (by linarith))
  refine ⟨x, u, u1, hTransBound, m0, hx, hx0, hu0, hmZeroAux, hBezout, (ArithmeticCore.F.logHouse_le_of_places_le x _ (by linarith) hwx).trans (by linarith), ?_,
    ArithmeticCore.F.logHouse_le_of_places_le u1 _ (by linarith) fun w => ?_, ArithmeticCore.F.logHouse_le_of_places_le hTransBound _ (by linarith) fun w => ?_,
    (ArithmeticCore.F.logHouse_le_of_places_le m0 _ (by linarith) hM0Bound).trans (by linarith), ?_⟩
  · have := mul_le_mul_of_nonneg_left (ArithmeticCore.F.logHouse_le_of_places_le u _ (div_nonneg (by linarith) (by linarith)) hwu)
      (by linarith : (0 : ℝ) ≤ m)
    rw [mul_div_cancel₀ _ hm0] at this
    linarith
  · have a : (u1 : F) * x = m0 - hTransBound * u := by rw [hBezout]; push_cast; ring
    have b : w (u1 : F) * w (x : F) ≤ w (m0 : F)    + w (hTransBound : F) * w (u : F) := by
      rw [← map_mul w, ← map_mul w, a]
      exact w.1.sub_le_add _ _
    have c : w (hTransBound : F) * w (u : F) ≤ Real.exp (2 * Z) * w (x : F) * Real.exp (h + 2 * Z) :=
      mul_le_mul ((hWeightLeFour w).trans (mul_le_mul_of_nonneg_right hρ (w.1.nonneg _)))
        ((hwu w).trans (Real.exp_le_exp.2 hDivEq2)) (w.1.nonneg _) (by positivity)
    rw [mul_right_comm, ← Real.exp_add] at c
    have d : w (m0 : F) ≤ Real.exp (2 * Z + (h      + 2 * Z)) * w (x : F) :=
      ((hM0Bound w).trans (Real.exp_le_exp.2 (by linarith))).trans (le_mul_of_one_le_right (Real.exp_pos _).le (hx1 w))
    have e : w (u1 : F) ≤ 2 * Real.exp (2 * Z +     (h + 2 * Z)) :=
      le_of_mul_le_mul_right (by linarith) (lt_of_lt_of_le one_pos (hx1 w))
    refine e.trans ?_
    rw [show h + 10 * Z = 6 * Z + (2 * Z + (h +     2 * Z)) by ring, Real.exp_add (6 * Z)]
    exact mul_le_mul_of_nonneg_right (by linarith   [Real.add_one_le_exp (6 * Z)]) (Real.exp_pos _).le
  · refine (hWeightLeFour w).trans ((mul_le_mul hρ (hwx w) (w.1.nonneg _) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [NumberFields.logNorm2, le_div_iff₀ hPowDvdPow]
    refine le_trans (by linarith) (hGramLower2.trans (Real.log_le_log ?_ (le_max_right _ _)))
    exact abs_pos.2 (Int.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hx0))

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
