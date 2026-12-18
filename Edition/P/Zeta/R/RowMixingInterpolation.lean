/- Reading edition
Interpolates linearly between two profiles, proves the mixtures stay admissible and
dominated, and combines error bounds to approximate a scaled sum by a single mixed gather.
Warnings: `hValidAll` says the scaled gather rows lie in the fixed polar.
`hc1` says one is at most the depth. It is not about the constant `c1`.
-/

module

public import P.Zeta.C.ConfigurationDepthProfileBounds
public import P.Zeta.B.BoxSumExpansionEstimates
public import P.Zeta.I.IndicatorProfileGramComparison
public import P.Zeta.C.ConfigurationSizeParameterChecks
public import P.Zeta.S.SingleGatherNormEstimate
public import P.Zeta.N.NegativeLiftNondegeneracyAndCarryError
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.R.ReductionAndDisjointSupportEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def CopyFrame.mixRows {E : ZeroDensityData2 L} (F : E.CopyFrame) (u : ℝ≥0) : GaloisWeightFamily L := (1 - u) • F.y + u • F.s

namespace RowMixing

theorem mix_rows_eq_weight {E : ZeroDensityData2 L} (F : E.CopyFrame) (u : ℝ≥0) :
    F.mixRows u = E.weight3 fun τ j k => (1 - u) * (if k < singleDepth F.τ F.i F.f τ j then 1 else 0) +
      u * (if k < F.pairDepths τ j then 1 else 0) := by
  funext τ k μ
  simp only [CopyFrame.mixRows, CopyFrame.y, CopyFrame.s_eq_base_factor_mul_q0, ZeroDensityData2.weightLevelSet, ZeroDensityData2.weight3, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem mixRows_on {E : ZeroDensityData2 L} (F : E.CopyFrame) {u : ℝ≥0} (hu : u ≤ 1) : GaloisWeightFamily.On2 E.g F.m (F.mixRows u) := by
  have hy : ∀ τ j, singleDepth F.τ F.i F.f τ j ≤ F.m := fun τ j => by
    unfold singleDepth; split_ifs <;> [exact F.stage_identity.trans F.r_le; exact Nat.zero_le _]
  have hs : ∀ τ j, F.pairDepths τ j ≤ F.m := fun τ j => by
    have h := F.site_lt_target_index
    simp only [CopyFrame.pairDepths, singleDepth, Pi.add_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1.2.symm.trans h2.2) (by omega)
    · simpa using F.stage_identity.trans F.r_le
    · simpa using F.r_le
    · simp
  have hle : ∀ k a : ℕ, (if k < a then (1 : ℝ≥0) else 0) ≤ 1 := fun k a => by split_ifs <;> simp
  have hmono : ∀ k a : ℕ, (if k + 1 < a then (1 : ℝ≥0) else 0) ≤ if k < a then 1 else 0 := fun k a => by
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  rw [mix_rows_eq_weight]
  refine FixedSiteApproximation.ProfileQuadraticForm.bounded_profile_on_weight2 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · calc (1 - u) * (if k < singleDepth F.τ F.i F.f τ j then 1 else 0) + u * (if k < F.pairDepths τ j then 1 else 0)
        ≤ (1 - u) * 1 + u * 1 := add_le_add (mul_le_mul_of_nonneg_left (hle _ _) (by positivity)) (mul_le_mul_of_nonneg_left (hle _ _) (by positivity))
      _ = 1 := by rw [mul_one, mul_one, tsub_add_cancel_of_le hu]
  · exact add_le_add (mul_le_mul_of_nonneg_left (hmono _ _) (by positivity)) (mul_le_mul_of_nonneg_left (hmono _ _) (by positivity))
  · have h1 := hy τ j
    have h2 := hs τ j
    rw [if_neg (by omega), if_neg (by omega)]
    simp

theorem weighted_family_le_of_le {E : ZeroDensityData2 L} (F : E.CopyFrame) {u : ℝ≥0} (hu : u ≤ 1) :
    ∀ τ j μ, F.mixRows u τ j μ ≤ F.s τ j μ := by
  intro τ j μ
  have h := (profile_pointwise_bounds F).1 τ j μ
  simp only [CopyFrame.mixRows, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc (1 - u) * F.y τ j μ + u * F.s τ j μ ≤ (1 - u) * F.s τ j μ + u * F.s τ j μ := by gcongr
    _ = F.s τ j μ := by rw [← add_mul, tsub_add_cancel_of_le hu, one_mul]

variable {E : ZeroDensityData2 L} (F : E.CopyFrame)

def complementaryGatherRows (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => 0
  | some k => (1 - u) • E.ℛ.evalOrZero F.y F.q₁ (F.coords3 k)

def scaledGatherRows (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => u • E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X
  | some k => u • E.ℛ.evalOrZero F.s F.q₁ (F.coords3 k)

def mixedGatherRows (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => E.ℛ.evalOrZero (u • F.exceptionRateNNReal) F.q F.X
  | some k => E.ℛ.evalOrZero (F.mixRows u) F.q₁ (F.coords3 k)

theorem weighted_dist_sum_le_inv_pow {z t M e D₁ D₂ : ℝ} {κ k : ℕ} (hz : 100 ≤ z) (hScalarCondition : 0 ≤ t) (ht : t ≤ z ^ κ) (hMNonneg7 : 0 ≤ M)
    (hM : M ≤ z ^ κ) (he0 : 0 ≤ e) (he : e ≤ (z ^ (3 * κ + 2 * k + 6))⁻¹) (hDFirst : 0 ≤ D₁) (hDSecond : 0 ≤ D₂)
    (h₁ : D₁ ^ 2 ≤ 4 * t * (z ^ (κ + 2 * k + 4))⁻¹) (h₂ : D₂ ^ 2 ≤ 8 * (M + 1) * z ^ 2 * (3 * e)) :
    D₁ + (1 + t) * D₂ ≤ (z ^ k)⁻¹ := by
  have hZPos : 0 < z := by linarith
  simp only [← inv_pow] at h₁ he ⊢
  set y := z⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 hZPos
  have hzy : z * y = 1 := mul_inv_cancel₀ hZPos.ne'
  have hy1 : y ≤ 1 / 100 := by
    rw [hy, one_div]; exact inv_anti₀ (by norm_num) hz
  have hOneLeZPow : 1 ≤ z ^ κ := one_le_pow₀ (by linarith)
  have hTMulYPowLeOne : t * y ^ κ ≤ 1 := by
    calc t * y ^ κ ≤ z ^ κ * y ^ κ := by gcongr
      _ = 1 := by rw [← mul_pow, hzy, one_pow]
  have hYFourthLe : y ^ 4 ≤ 1 / 10 ^ 8 := by
    calc y ^ 4 ≤ (1 / 100) ^ 4 := by gcongr
      _ = 1 / 10 ^ 8 := by norm_num
  have hyk : 0 ≤ (y ^ k) ^ 2 := sq_nonneg _
  have hB₁ : D₁ ≤ y ^ k / 2 := by
    have h : D₁ ^ 2 ≤ (y ^ k / 2) ^ 2 := by
      calc D₁ ^ 2 ≤ 4 * t * y ^ (κ + 2 * k + 4) := h₁
        _ = 4 * (t * y ^ κ) * (y ^ k) ^ 2 * y ^ 4 := by ring
        _ ≤ 4 * 1 * (y ^ k) ^ 2 * (1 / 10 ^ 8) := by gcongr
        _ ≤ (y ^ k / 2) ^ 2 := by nlinarith
    exact (sq_le_sq₀ hDFirst (by positivity)).1 h
  have hB₂ : (1 + t) * D₂ ≤ y ^ k / 2 := by
    have h1t : 1 + t ≤ 2 * z ^ κ := by linarith
    have hM1 : M + 1 ≤ 2 * z ^ κ := by linarith
    have h2' : D₂ ^ 2 ≤ 8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6)) := by
      calc D₂ ^ 2 ≤ 8 * (M + 1) * z ^ 2 * (3 * e) := h₂
        _ ≤ 8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6)) :=
          mul_le_mul (by gcongr) (by linarith) (by linarith) (by positivity)
    have h : ((1 + t) * D₂) ^ 2 ≤ (y ^ k / 2) ^ 2 := by
      calc ((1 + t) * D₂) ^ 2 = (1 + t) ^ 2 * D₂ ^ 2 := by ring
        _ ≤ (2 * z ^ κ) ^ 2 * (8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6))) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) h1t 2) h2' (sq_nonneg _) (by positivity)
        _ = 192 * (z * y) ^ (3 * κ + 2) * (y ^ k) ^ 2 * y ^ 4 := by ring
        _ = 192 * (y ^ k) ^ 2 * y ^ 4 := by rw [hzy, one_pow, mul_one]
        _ ≤ 192 * (y ^ k) ^ 2 * (1 / 10 ^ 8) := by gcongr
        _ ≤ (y ^ k / 2) ^ 2 := by nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 h
  linarith

end RowMixing

open RowMixing in
theorem mixed_interpolation_bound (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ t : ℝ≥0, 1 ≤ t → (t : ℝ) ≤ E.Z ^ κ →
      dist (E.S.reduce2 F.cutAtSix ⊞₂ t • E.S.reduce2 F.p)
          ((1 + t) • E.S.reduce2 (E.ℛ.evalOrZero ((t / (1 + t)) • F.exceptionRateNNReal) F.q F.X ⊞₂
            coneSum Finset.univ fun k => E.ℛ.evalOrZero (F.mixRows (t / (1 + t))) F.q₁ (F.coords3 k))) ≤ (E.Z ^ k)⁻¹ ∧
        GaloisWeightFamily.On2 E.g F.m (F.mixRows (t / (1 + t))) ∧ ∀ τ j μ, F.mixRows (t / (1 + t)) τ j μ ≤ F.s τ j μ := by
  intro κ k
  obtain ⟨c1, h1⟩ := gram_bounds_via_box_sum_norm_sq hH κ (κ + 2 * k + 4)
  obtain ⟨c2, h2⟩ := Moduli.sizeParams_of_admissible_le_top (L := L)
  obtain ⟨errorExponent, h3⟩ := ProfileTranslationEstimates.PerturbationTransfer.error_mul_T_sq_le_inv_pow (L := L) (3 * κ + 2 * k + 6)
  obtain ⟨sizeExponent, h4⟩ := ExistenceBounds.GatherNormEstimates.norm_gather_at_le_scale (L := L)
  refine ⟨c1 + c2 + errorExponent + sizeExponent + 1, fun E hE F hM t ht2 htBound => ?_⟩
  have hWithinBoundsCOne : E.withinBounds c1 := hE.mono (by omega)
  have hWithinSecondBound : E.withinBounds c2 := hE.mono (by omega)
  have hWithinThirdBound : E.withinBounds errorExponent := hE.mono (by omega)
  have hESize : E.withinBounds sizeExponent := hE.mono (by omega)
  have hc1 : 1 ≤ E.depth6 := le_trans (by omega) hE.1
  have h1t : (1 + t) ≠ 0 := by positivity
  set u : ℝ≥0 := t / (1 + t) with huDef
  have hu1 : u ≤ 1 := (div_le_one (by positivity)).2 (le_add_of_nonneg_left zero_le_one)
  have hOneAddTMulU : (1 + t) * u = t := by rw [huDef]; field_simp
  have hs1 : (1 + t) * (1 - u) = 1 := by rw [mul_tsub, mul_one, hOneAddTMulU, add_tsub_cancel_right]
  refine ⟨?_, mixRows_on F hu1, weighted_family_le_of_le F hu1⟩
  have hSizeImpliesShiftChain : ∀ {a : GaloisWeightFamily L} {q : ℕ}, E.SizeParams F.m a q → ShiftChainCondition E.w E.sc E.depth6 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.width_params_exist, E.hAdmit, h.2.2.2.1⟩
  have hy : E.SizeParams F.m F.y F.q := F.sizeParams_lower_profile
  have hBaseSizeParams : E.SizeParams F.m F.exceptionRateNNReal F.q := F.sizeParams_site_profile
  have hy₁ : E.SizeParams F.m F.y F.q₁ := h2 E hWithinSecondBound F.m 0 F.q F.q₁ F.y F.sizeParams_lower_profile F.admissible_second_modulus F.second_modulus_le_top
  have hs₁ : E.SizeParams F.m F.s F.q₁ := h2 E hWithinSecondBound F.m 0 F.q F.q₁ F.s F.sizeParams_upper_profile F.admissible_second_modulus F.second_modulus_le_top
  have hScaledSize2 : E.SizeParams F.m (u • F.exceptionRateNNReal) F.q := ⟨hBaseSizeParams.1, hBaseSizeParams.2.1, hBaseSizeParams.2.2.1, on_smul_of_le_one hBaseSizeParams.2.2.2.1 hu1, hBaseSizeParams.2.2.2.2⟩
  have huy : E.SizeParams F.m ((1 - u) • F.y) F.q₁ :=
    ⟨hy₁.1, hy₁.2.1, hy₁.2.2.1, on_smul_of_le_one hy₁.2.2.2.1 tsub_le_self, hy₁.2.2.2.2⟩
  have hus : E.SizeParams F.m (u • F.s) F.q₁ := ⟨hs₁.1, hs₁.2.1, hs₁.2.2.1, on_smul_of_le_one hs₁.2.2.2.1 hu1, hs₁.2.2.2.2⟩
  have hMixedSizeParams : E.SizeParams F.m (F.mixRows u) F.q₁ := ⟨hy₁.1, hy₁.2.1, hy₁.2.2.1, mixRows_on F hu1, hy₁.2.2.2.2⟩
  obtain ⟨hX, hXs, -, hFamilySpec⟩ := nondegenerate_digit_families F
  obtain ⟨hXsNondeg, -⟩ := (nondegenerate_family_iff (E := F.coords3)).1 hXs
  have hETSqLeInvZPow : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (3 * κ + 2 * k + 6))⁻¹ := h3 E hWithinThirdBound
  have hZ2 : (0 : ℝ) ≤ E.Z ^ 2 := by positivity
  have hZeroInFixedPolar : InFixedPolar (0 : E.w.W.M.F) := fun p _ => by simp
  have hSmulNorm : ∀ {x : E.w.W.M.F} {a : ℝ≥0}, a ≤ 1 → norm2 x ≤ E.Z ^ 2 → norm2 (a • x) ≤ E.Z ^ 2 := fun ha hx => by
    rw [MetricCone.normOf_smul]
    exact le_trans (mul_le_of_le_one_left (normOf_nonneg _) (by exact_mod_cast ha)) hx
  have hFirstInFixedPolar : ∀ i, InFixedPolar (complementaryGatherRows F u i) := by
    rintro (_ | j)
    · exact hZeroInFixedPolar
    · exact (E.ℛ.outputNode (F.coords3 j) (hSizeImpliesShiftChain hy₁) hy₁.2.2.2.2 (hXsNondeg j)).smul _
  have hValidAll : ∀ i, InFixedPolar (scaledGatherRows F u i) := by
    rintro (_ | j)
    · exact (E.ℛ.outputNode F.X (hSizeImpliesShiftChain hBaseSizeParams) F.adm hX).smul _
    · exact (E.ℛ.outputNode (F.coords3 j) (hSizeImpliesShiftChain hs₁) hs₁.2.2.2.2 (hXsNondeg j)).smul _
  have hMixedInFixedPolar : ∀ i, InFixedPolar (mixedGatherRows F u i) := by
    rintro (_ | j)
    · exact E.ℛ.outputNode F.X (hSizeImpliesShiftChain hScaledSize2) F.adm hX
    · exact E.ℛ.outputNode (F.coords3 j) (hSizeImpliesShiftChain hMixedSizeParams) hMixedSizeParams.2.2.2.2 (hXsNondeg j)
  have hfA : ∀ i, Invariant2 (F.digitsOf i) (complementaryGatherRows F u i) := by
    rintro (_ | j)
    · exact (stabilizer_fixed_closed_subcone _).1.zero
    · exact (stabilizer_fixed_closed_subcone _).1.smul _ _ (E.ℛ.fix (F.coords3 j) (hSizeImpliesShiftChain hy₁) hy₁.2.2.2.2 (hXsNondeg j))
  have hfB : ∀ i, Invariant2 (F.digitsOf i) (scaledGatherRows F u i) := by
    rintro (_ | j)
    · exact (stabilizer_fixed_closed_subcone _).1.smul _ _ (E.ℛ.fix F.X (hSizeImpliesShiftChain hBaseSizeParams) F.adm hX)
    · exact (stabilizer_fixed_closed_subcone _).1.smul _ _ (E.ℛ.fix (F.coords3 j) (hSizeImpliesShiftChain hs₁) hs₁.2.2.2.2 (hXsNondeg j))
  have hfC : ∀ i, Invariant2 (F.digitsOf i) (mixedGatherRows F u i) := by
    rintro (_ | j)
    · exact E.ℛ.fix F.X (hSizeImpliesShiftChain hScaledSize2) F.adm hX
    · exact E.ℛ.fix (F.coords3 j) (hSizeImpliesShiftChain hMixedSizeParams) hMixedSizeParams.2.2.2.2 (hXsNondeg j)
  have hnA : ∀ i, norm2 (complementaryGatherRows F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · simpa [complementaryGatherRows] using hZ2
    · exact hSmulNorm tsub_le_self (h4 E hESize F.m F.q₁ F.y (F.coords3 j) hy₁ (hXsNondeg j))
  have hnB : ∀ i, norm2 (scaledGatherRows F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · exact hSmulNorm hu1 (h4 E hESize F.m F.q F.exceptionRateNNReal F.X hBaseSizeParams hX)
    · exact hSmulNorm hu1 (h4 E hESize F.m F.q₁ F.s (F.coords3 j) hs₁ (hXsNondeg j))
  have hMixedNormLeZSq : ∀ i, norm2 (mixedGatherRows F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · exact h4 E hESize F.m F.q (u • F.exceptionRateNNReal) F.X hScaledSize2 hX
    · exact h4 E hESize F.m F.q₁ (F.mixRows u) (F.coords3 j) hMixedSizeParams (hXsNondeg j)
  have hd : ∀ i, dist (complementaryGatherRows F u i ⊞₂ scaledGatherRows F u i) (mixedGatherRows F u i) ≤ 3 * (E.sc.e * E.sc.T ^ 2) := by
    rintro (_ | j)
    · have d := ZetaTheory.RealizationSystem.dist_smul_profile_le E.ℛ hu1 hc1 (hSizeImpliesShiftChain hBaseSizeParams) (hSizeImpliesShiftChain hScaledSize2) F.adm hX
      have he0 := le_trans dist_nonneg d
      simp only [complementaryGatherRows, scaledGatherRows, mixedGatherRows, MetricCone.zero_box]
      rw [dist_comm]
      linarith
    · have d1 := ZetaTheory.RealizationSystem.dist_smul_profile_le E.ℛ tsub_le_self hc1 (hSizeImpliesShiftChain hy₁) (hSizeImpliesShiftChain huy) hy₁.2.2.2.2 (hXsNondeg j)
      have d2 := ZetaTheory.RealizationSystem.dist_smul_profile_le E.ℛ hu1 hc1 (hSizeImpliesShiftChain hs₁) (hSizeImpliesShiftChain hus) hs₁.2.2.2.2 (hXsNondeg j)
      have d3 : dist (E.ℛ.evalOrZero (F.mixRows u) F.q₁ (F.coords3 j)) (E.ℛ.evalOrZero ((1 - u) • F.y) F.q₁ (F.coords3 j) ⊞₂
          E.ℛ.evalOrZero (u • F.s) F.q₁ (F.coords3 j)) ≤ E.sc.e * E.sc.T ^ 2 :=
        ZetaTheory.RealizationSystem.dist_gather_add_box_le E.ℛ hc1 (hSizeImpliesShiftChain huy) (hSizeImpliesShiftChain hus) (hSizeImpliesShiftChain hMixedSizeParams) hy₁.2.2.2.2 (hXsNondeg j)
      have hMixedDistBoxEq := MetricCone.dist_box_eq_of_compatible ((1 - u) • E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j)) (u • E.ℛ.evalOrZero F.s F.q₁ (F.coords3 j))
        (E.ℛ.evalOrZero ((1 - u) • F.y) F.q₁ (F.coords3 j)) (E.ℛ.evalOrZero (u • F.s) F.q₁ (F.coords3 j))
      have hMixedDistTriangle := dist_triangle ((1 - u) • E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j) ⊞₂ u • E.ℛ.evalOrZero F.s F.q₁ (F.coords3 j))
        (E.ℛ.evalOrZero ((1 - u) • F.y) F.q₁ (F.coords3 j) ⊞₂ E.ℛ.evalOrZero (u • F.s) F.q₁ (F.coords3 j)) (E.ℛ.evalOrZero (F.mixRows u) F.q₁ (F.coords3 j))
      rw [dist_comm] at d1 d2 d3
      simp only [complementaryGatherRows, scaledGatherRows, mixedGatherRows]
      linarith
  have hN := BoxExpansion.dist_box_sum_sq_le E.w F.digitsOf hFamilySpec (complementaryGatherRows F u) (scaledGatherRows F u) (mixedGatherRows F u) (E.Z ^ 2)
    (3 * (E.sc.e * E.sc.T ^ 2)) hFirstInFixedPolar hValidAll hMixedInFixedPolar hfA hfB hfC hnA hnB hMixedNormLeZSq hd
  set mixedGatherSum := E.ℛ.evalOrZero (u • F.exceptionRateNNReal) F.q F.X ⊞₂ coneSum Finset.univ fun k => E.ℛ.evalOrZero (F.mixRows u) F.q₁ (F.coords3 k) with hMixedGatherSumEq
  have hA : coneSum Finset.univ (complementaryGatherRows F u) = (1 - u) • F.cutAtSix := by
    rw [ZetaTheory.RealizationSystem.finset_box_sum_option_of_flat hFamilySpec _ hFirstInFixedPolar hfA]
    simp only [complementaryGatherRows, MetricCone.zero_box, CopyFrame.cutAtSix, PrimeCoordinates.smul_box_sum]
  have hB : coneSum Finset.univ (scaledGatherRows F u) = u • F.p := by
    rw [ZetaTheory.RealizationSystem.finset_box_sum_option_of_flat hFamilySpec _ hValidAll hfB]
    simp only [scaledGatherRows, CopyFrame.p, PrimeCoordinates.smul_box_sum, MetricCone.smul_box]
  have hC : coneSum Finset.univ (mixedGatherRows F u) = mixedGatherSum := by
    rw [ZetaTheory.RealizationSystem.finset_box_sum_option_of_flat hFamilySpec _ hMixedInFixedPolar hfC]
    simp only [mixedGatherRows, hMixedGatherSumEq]
  rw [hA, hB, hC, Fintype.card_option, Fintype.card_fin] at hN
  push_cast at hN
  have hSmulMixEq : (1 + t) • ((1 - u) • F.cutAtSix ⊞₂ u • F.p) = F.cutAtSix ⊞₂ t • F.p := by
    rw [MetricCone.smul_box, smul_smul, smul_smul, hs1, hOneAddTMulU, one_smul]
  have hScaledDistLe : dist (E.S.reduce2 (F.cutAtSix ⊞₂ t • F.p)) ((1 + t) • E.S.reduce2 mixedGatherSum) ≤
      ((1 + t : ℝ≥0) : ℝ) * dist ((1 - u) • F.cutAtSix ⊞₂ u • F.p) mixedGatherSum := by
    rw [← ImportedHeightTransferSite.ReductionIndependence.reduction_smul3, ← hSmulMixEq, ← MetricCone.dist_smul_smul]
    exact ImportedHeightTransferSite.ReductionIndependence.dist_reduce_le E.S _ _
  push_cast at hScaledDistLe
  have hR := ImportedHeightTransferSite.ReductionIndependence.dist_sq_reduce_box_le_gram_gap E.S F.cutAtSix (t • F.p)
  rw [ImportedHeightTransferSite.ReductionIndependence.reduction_smul3, MetricCone.inner_smul_right2, MetricCone.inner_smul_right2, dist_comm] at hR
  obtain ⟨hFirstPart2, hSecondPart2⟩ := h1 E hWithinBoundsCOne F hM
  have hGramDiffLe : pairing2 (E.S.reduce2 F.cutAtSix) (E.S.reduce2 F.p) - pairing2 F.cutAtSix F.p ≤ 2 * (E.Z ^ (κ + 2 * k + 4))⁻¹ := by
    rw [MetricCone.inner_comm (E.S.reduce2 F.cutAtSix), MetricCone.inner_comm F.cutAtSix]
    linarith
  have hScalarCondition : (0 : ℝ) ≤ t := t.2
  have hD1 : dist (E.S.reduce2 F.cutAtSix ⊞₂ t • E.S.reduce2 F.p) (E.S.reduce2 (F.cutAtSix ⊞₂ t • F.p)) ^ 2 ≤
      4 * t * (E.Z ^ (κ + 2 * k + 4))⁻¹ := by
    nlinarith [mul_le_mul_of_nonneg_left hGramDiffLe hScalarCondition]
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 :=
    le_trans dist_nonneg (ZetaTheory.RealizationSystem.dist_smul_profile_le E.ℛ hu1 hc1 (hSizeImpliesShiftChain hBaseSizeParams) (hSizeImpliesShiftChain hScaledSize2) F.adm hX)
  have hfin := weighted_dist_sum_le_inv_pow E.hundred_le hScalarCondition htBound (Nat.cast_nonneg F.M) hM he0 hETSqLeInvZPow dist_nonneg dist_nonneg hD1 hN
  linarith [dist_triangle (E.S.reduce2 F.cutAtSix ⊞₂ t • E.S.reduce2 F.p) (E.S.reduce2 (F.cutAtSix ⊞₂ t • F.p)) ((1 + t) • E.S.reduce2 mixedGatherSum)]

end ZetaTheory.ZeroDensityData2

end
