/- Reading edition
Uses the indicator property of a level profile and band approximation to compare two Gram
pairings with the squared norm of a gathered box sum.
-/

module

public import P.Zeta.C.ConfigurationDepthProfileBounds
public import P.Zeta.G.GramBoundBySelfEnergySum
public import P.Zeta.C.CopyFrameProfileBounds
public import P.Zeta.S.SingleCopyGramLowerBound
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.F.FlatBoxSumMetricIdentities
public import P.Zeta.F.FlatBoxSumDecomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IndicatorGramComparison

variable {E : ZeroDensityData2 L}

theorem level_profile_zero_or_one (F : E.CopyFrame) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) : F.y τ k μ = 0 ∨ F.y τ k μ = 1 := by
  have hi : F.i < E.index7 := by have := F.hIndexLt4; omega
  simp only [CopyFrame.y, ZeroDensityData2.weightLevelSet]
  rw [Finset.sum_eq_single F.i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_range.mpr hi) h)]
  · split_ifs
    · by_cases hμ : μ ∈ E.bandSet F.i
      · right
        simp [Set.indicator_of_mem hμ]
      · left
        simp [Set.indicator_of_notMem hμ]
    · left
      rfl
  · simp [singleDepth, hj]

theorem level_profile_mul_self (F : E.CopyFrame) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (F.y τ k μ : ℝ) * F.y τ k μ = F.y τ k μ := by
  rcases level_profile_zero_or_one F τ k μ with h | h <;> simp [h]

theorem level_mass_eq_self_pairing (F : E.CopyFrame) (m : ℕ) : totalWeightSum m F.y = totalCrossEnergy m F.y F.y := by
  simp only [totalWeightSum, totalCrossEnergy, totalWeight5, crossEnergy, level_profile_mul_self]

theorem profile_mass_zero (m : ℕ) : totalWeightSum m (0 : GaloisWeightFamily L) = 0 := by
  simp [totalWeightSum, totalWeight5]

theorem gram_zero_right2 (x : E.w.W.M.F) : pairing2 x 0 = 0 := by
  simp [MetricCone.pairing2, MetricCone.norm2]

theorem two_mul_inv_pow_succ_le (E : ZeroDensityData2 L) (k : ℕ) : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hInvZPowPos : 0 < (E.Z ^ k)⁻¹ := by positivity
  have hInvZMulTwoLeOne : E.Z⁻¹ * 2 ≤ 1 := by
    rw [inv_mul_le_iff₀ hZPos]
    linarith
  rw [pow_succ, mul_inv]
  nlinarith [mul_le_mul_of_nonneg_left hInvZMulTwoLeOne hInvZPowPos.le]

theorem mul_inv_pow_le_of_le_pow (E : ZeroDensityData2 L) {M : ℝ} {κ : ℕ} (hM : M ≤ E.Z ^ κ) (k : ℕ) :
    M * (E.Z ^ (k + κ + 1))⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ := by
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  calc M * (E.Z ^ (k + κ + 1))⁻¹ ≤ E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hM (by positivity)
    _ = (E.Z ^ (k + 1))⁻¹ := by
        rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add]
        field_simp

end IndicatorGramComparison

open IndicatorGramComparison in
theorem gram_bounds_via_box_sum_norm_sq (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
    pairing2 (E.S.reduce2 F.p) (E.S.reduce2 F.cutAtSix) ≤ norm2 F.cutAtSix ^ 2 + (E.Z ^ k)⁻¹ ∧ norm2 F.cutAtSix ^ 2 ≤ pairing2 F.p F.cutAtSix + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h₁⟩ := gram_le_sum_self_energy (L := L) (κ + 1) (k + 1)
  obtain ⟨c₂, h₂⟩ := approximation_stable_for_profiles hH k'
  obtain ⟨c₃, h₃⟩ := exists_const_size_conditions (L := L)
  obtain ⟨c₄, h₄⟩ := CopyFrameShift.AuxiliaryBounds12.ExponentBounds.single_copy_gram_ge_sq_norm hH (k + κ + 1)
  refine ⟨c₁ + c₂ + c₃ + c₄ + κ + k + 3, ?_⟩
  intro E hE F hM
  obtain ⟨hMemAll, hValid, hQLeT, hQOneLeSelfMul⟩ := h₃ E (hE.mono (by omega)) F
  obtain ⟨-, hSecondCondition⟩ := h₂ E (hE.mono (by omega)) F
  obtain ⟨-, hXs, -, hFamilyAux⟩ := nondegenerate_digit_families F
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hc3 : 3 ≤ E.depth6 := le_trans (by omega) hE.1
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTPos : 0 < E.sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hETSqLeInvT : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
    have hp : E.sc.T ^ 3 ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ hOneLeT hc3
    have hpos : 0 < E.sc.T ^ 3 := by positivity
    have hELeInvTCube : E.sc.e ≤ (E.sc.T ^ 3)⁻¹ := le_trans he (inv_anti₀ hpos hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right hELeInvTCube (by positivity)
      _ = (E.sc.T)⁻¹ := by
          have hTNeZero : E.sc.T ≠ 0 := hTPos.ne'
          field_simp
  have hZPowLeT : E.Z ^ (k + κ + 1) ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hE.2.1
  have hErrorLeInvPow : (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ (k + 1))⁻¹ := by
    have hMCastNonneg : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
    calc (F.M : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ F.M * (E.Z ^ (k + κ + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (hETSqLeInvT.trans (inv_anti₀ (by positivity) hZPowLeT)) hMCastNonneg
      _ ≤ (E.Z ^ (k + 1))⁻¹ := mul_inv_pow_le_of_le_pow E hM k
  have hEk := two_mul_inv_pow_succ_le E k
  let profileFamily : Option (Fin F.M) → GaloisWeightFamily L := fun i => i.elim F.exceptionRateNNReal fun _ => F.s
  let co : Option (Fin F.M) → GaloisWeightFamily L := fun i => i.elim 0 fun _ => F.y
  have hExceptionMem := hMemAll F.exceptionRateNNReal (by simp) F.q (by simp)
  have hZeroProfile : GaloisWeightFamily.On2 E.g F.m (0 : GaloisWeightFamily L) := by
    have h := on_smul_of_le_one (CopyFrameShift.CopyFramePrelims.bounded_profile_on_y F) (t := 0) zero_le_one
    rwa [zero_smul] at h
  have hSizeParams : ∀ i, E.SizeParams F.m (profileFamily i) (F.modulusOf i) := by
    intro i
    cases i with
    | none => exact hExceptionMem
    | some _ => exact hMemAll F.s (by simp) F.q₁ (by simp)
  have hFc : ∀ i, E.SizeParams F.m (co i) (F.modulusOf i) := by
    intro i
    cases i with
    | none => exact ⟨hExceptionMem.1, hExceptionMem.2.1, hExceptionMem.2.2.1, hZeroProfile, hExceptionMem.2.2.2.2⟩
    | some _ => exact hMemAll F.y (by simp) F.q₁ (by simp)
  have hZeroProfileBound : E.liftStable F.m (2 * F.r) (E.Z ^ k')⁻¹ (0 : GaloisWeightFamily L) := by
    intro q q' _ _ X X' _ _ _ _ _
    show dist (E.S.reduce2 (E.ℛ.evalOrZero 0 q X)) (E.S.reduce2 (E.ℛ.evalOrZero 0 q' X')) ≤ _
    rw [E.ℛ.zero, E.ℛ.zero, dist_self]
    positivity
  have hCoEstimate : ∀ i, E.liftStable F.m (2 * F.r) (E.Z ^ k')⁻¹ (co i) := by
    intro i
    cases i with
    | none => exact hZeroProfileBound
    | some _ => exact hSecondCondition
  have hSo : ∀ i, E.AdmissibleModulus F.m (2 * F.r) (F.modulusOf i) := by
    intro i
    cases i with
    | none => exact hValid F.q (by simp)
    | some _ => exact hValid F.q₁ (by simp)
  have hMulUpsilonLeTop : ∀ i, F.modulusOf i * E.Υ ≤ E.top := by
    intro i
    cases i with
    | none => exact hQLeT
    | some _ => exact hQOneLeSelfMul
  have hUo : ∀ i, Uniform2 (F.digitsOf i) := (nondegenerate_family_iff.mp hFamilyAux).1
  have hOfSizeParams : ∀ {a : GaloisWeightFamily L} {q : ℕ}, E.SizeParams F.m a q → ZetaTheory.ShiftChainCondition E.w E.sc E.depth6 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.width_params_exist, E.hAdmit, h.2.2.2.1⟩
  have hGatherInFixedPolar : ∀ i, InFixedPolar (E.ℛ.evalOrZero (profileFamily i) (F.modulusOf i) (F.digitsOf i)) :=
    fun i => E.ℛ.outputNode _ (hOfSizeParams (hSizeParams i)) (hSizeParams i).2.2.2.2 (hUo i)
  have hGatherFixedByStabilizer : ∀ i, Invariant2 (F.digitsOf i) (E.ℛ.evalOrZero (profileFamily i) (F.modulusOf i) (F.digitsOf i)) :=
    fun i => E.ℛ.fix _ (hOfSizeParams (hSizeParams i)) (hSizeParams i).2.2.2.2 (hUo i)
  have hCoGatherInFixedPolar : ∀ i, InFixedPolar (E.ℛ.evalOrZero (co i) (F.modulusOf i) (F.digitsOf i)) :=
    fun i => E.ℛ.outputNode _ (hOfSizeParams (hFc i)) (hFc i).2.2.2.2 (hUo i)
  have hCoGatherFixedByStabilizer : ∀ i, Invariant2 (F.digitsOf i) (E.ℛ.evalOrZero (co i) (F.modulusOf i) (F.digitsOf i)) :=
    fun i => E.ℛ.fix _ (hOfSizeParams (hFc i)) (hFc i).2.2.2.2 (hUo i)
  have hp : E.combinedOutput profileFamily F.modulusOf F.digitsOf = F.p := ZetaTheory.RealizationSystem.finset_box_sum_option_of_flat hFamilyAux _ hGatherInFixedPolar hGatherFixedByStabilizer
  have hCoEqCutAtSix : E.combinedOutput co F.modulusOf F.digitsOf = F.cutAtSix := by
    refine (ZetaTheory.RealizationSystem.finset_box_sum_option_of_flat hFamilyAux _ hCoGatherInFixedPolar hCoGatherFixedByStabilizer).trans ?_
    show E.ℛ.evalOrZero 0 F.q F.X ⊞₂ F.cutAtSix = F.cutAtSix
    rw [E.ℛ.zero, MetricCone.zero_box]
  have hfy := hMemAll F.y (by simp) F.q₁ (by simp)
  have hEachXNondeg : ∀ j, Uniform2 (F.coords3 j) := (nondegenerate_family_iff.mp hXs).1
  have hYGatherInFixedPolar : ∀ j, InFixedPolar (E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j)) := fun j => E.ℛ.outputNode _ (hOfSizeParams hfy) hfy.2.2.2.2 (hEachXNondeg j)
  have hYGatherFixedByStabilizer : ∀ j, Invariant2 (F.coords3 j) (E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j)) :=
    fun j => E.ℛ.fix _ (hOfSizeParams hfy) hfy.2.2.2.2 (hEachXNondeg j)
  have hCutNormSqEqSum : norm2 F.cutAtSix ^ 2 = ∑ j, norm2 (E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j)) ^ 2 := by
    rw [← MetricCone.inner_self]
    rw [show F.cutAtSix = coneSum Finset.univ fun j => E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j) from rfl]
    rw [ZetaTheory.RealizationSystem.gram_finset_box_sum hXs _ _ hYGatherInFixedPolar hYGatherInFixedPolar hYGatherFixedByStabilizer hYGatherFixedByStabilizer]
    simp only [MetricCone.inner_self]
  constructor
  ·
    have hmm := h₁ E (hE.mono (by omega)) F.m (2 * F.r) profileFamily co F.modulusOf F.digitsOf ?_ ?_ hSizeParams hFc hCoEstimate hSo hMulUpsilonLeTop hFamilyAux
    · rw [hp, hCoEqCutAtSix, Fintype.sum_option] at hmm
      have hsum : ∑ j : Fin F.M, totalWeightSum F.m (co (some j)) = F.M * totalCrossEnergy F.m F.y F.y := by
        show ∑ _j : Fin F.M, totalWeightSum F.m F.y = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, level_mass_eq_self_pairing]
      have h0 : totalWeightSum F.m (co none) = 0 := profile_mass_zero F.m
      rw [hsum, h0, zero_add] at hmm
      have hGatherNormSqBound : ∀ j, totalCrossEnergy F.m F.y F.y - E.sc.e * E.sc.T ^ 2 ≤ norm2 (E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j)) ^ 2 := by
        intro j
        have h := ZetaTheory.RealizationSystem.abs_gram_gather_sub_profile_gram_le E.ℛ (by omega) (by omega) (hOfSizeParams hfy) (hOfSizeParams hfy)
          hfy.2.2.2.2 (hEachXNondeg j)
        rw [MetricCone.inner_self] at h
        linarith [(abs_le.mp h).1]
      have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hGatherNormSqBound j
      rw [Finset.sum_sub_distrib] at hs
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      rw [hCutNormSqEqSum]
      nlinarith [hErrorLeInvPow, hEk]
    · rw [Fintype.card_option, Fintype.card_fin, pow_succ]
      push_cast
      have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
      nlinarith
    · have hr : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
      have hm := F.m_le_Z
      have hZ2 : 2 ≤ E.Z * E.Z := by nlinarith
      push_cast
      nlinarith
  ·
    have hip : pairing2 F.p F.cutAtSix = ∑ j, pairing2 (E.ℛ.evalOrZero F.s F.q₁ (F.coords3 j)) (E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j)) := by
      rw [← hp, ← hCoEqCutAtSix]
      unfold ZeroDensityData2.combinedOutput
      rw [ZetaTheory.RealizationSystem.gram_finset_box_sum hFamilyAux _ _ hGatherInFixedPolar hCoGatherInFixedPolar hGatherFixedByStabilizer hCoGatherFixedByStabilizer, Fintype.sum_option]
      have h0 : pairing2 (E.ℛ.evalOrZero (profileFamily none) (F.modulusOf none) (F.digitsOf none)) (E.ℛ.evalOrZero (co none) (F.modulusOf none) (F.digitsOf none)) = 0 := by
        show pairing2 (E.ℛ.evalOrZero F.exceptionRateNNReal F.q F.X) (E.ℛ.evalOrZero 0 F.q F.X) = 0
        rw [E.ℛ.zero]
        exact gram_zero_right2 _
      rw [h0, zero_add]
      rfl
    have hGatherNormSqBound : ∀ j, norm2 (E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j)) ^ 2 - (E.Z ^ (k + κ + 1))⁻¹ ≤
        pairing2 (E.ℛ.evalOrZero F.s F.q₁ (F.coords3 j)) (E.ℛ.evalOrZero F.y F.q₁ (F.coords3 j)) := by
      intro j
      rw [MetricCone.inner_comm]
      exact h₄ E (hE.mono (by omega)) F j
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hGatherNormSqBound j
    rw [Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hMk := mul_inv_pow_le_of_le_pow E hM k
    rw [hip, hCutNormSqEqSum]
    nlinarith [hMk, hEk, inv_pos.mpr (pow_pos hZPos (k + 1))]

end ZetaTheory.ZeroDensityData2

end
