/- Reading edition
Proves grid-block disjointness, fixed-site profile monotonicity and bounds, and
band-constancy of weights, then evaluates the scaled self-pairing of a weighted fixed-site
profile as a sum over orbit representatives.
-/

module

public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.ZeroEstimates.G.GridLayerStepIntegrals

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.FixedSiteApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ProfileQuadraticForm

theorem eq_of_mem_same_band_point2 (g : ExtendedGridPoint) {i t : ℕ} {μ : ℝ} (hi : μ ∈ g.schemeTensor i) (ht : μ ∈ g.schemeTensor t) : i = t := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.schemeTensor a → μ ∈ g.schemeTensor b → False := by
    intro a b hab ha hb
    have hSuccLeB : a + 1 ≤ b := hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hSuccLeB
    have h1 : g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab' g.etaPos.le)) g.betaPos.le
    simp only [ExtendedGridPoint.schemeTensor, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i t with h | h | h
  · exact (key h hi ht).elim
  · exact h
  · exact (key h ht hi).elim

theorem lt_grid_size_of_mem_graded_family2 (E : ZeroDensityData2 L) {j t : ℕ} (hj : j < E.index7) (ht : t ∈ E.gradedFamily j) : t < E.g.K := by
  simp only [ZeroDensityData2.gradedFamily, Finset.mem_Ico] at ht
  rw [E.primeField]
  have h1 : (j + 1) * E.N₁ ≤ E.N₁ * E.index7 := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
  exact lt_of_lt_of_le ht.2 ((Nat.sub_le _ _).trans h1)

theorem interior_windows_separated (E : ZeroDensityData2 L) {j j' t : ℕ} (h : t ∈ E.gradedFamily j) (h' : t ∈ E.gradedFamily j') : j = j' := by
  simp only [ZeroDensityData2.gradedFamily, Finset.mem_Ico] at h h'
  have key : ∀ {a b : ℕ}, a < b → t < (a + 1) * E.N₁ - 1 → b * E.N₁ ≤ t → False := by
    intro a b hab ha hb
    have h1 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hab)
    exact lt_irrefl t (lt_of_lt_of_le (lt_of_lt_of_le ha (Nat.sub_le _ _)) (h1.trans hb))
  rcases lt_trichotomy j j' with hl | hl | hl
  · exact (key hl h.2 h'.1).elim
  · exact hl
  · exact (key hl h'.2 h.1).elim

theorem mem_band_union_iff_mem_graded_family2 (E : ZeroDensityData2 L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.schemeTensor i) :
    μ ∈ E.bandSet j ↔ i ∈ E.gradedFamily j := by
  simp only [ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    rwa [eq_of_mem_same_band_point2 E.g hμ hμt]
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem block_index_unique (E : ZeroDensityData2 L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.bandSet j) (h' : μ ∈ E.bandSet j') : j = j' := by
  simp only [ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop] at h h'
  obtain ⟨t, ht, hμt⟩ := h
  obtain ⟨t', ht', htSpec⟩ := h'
  rw [eq_of_mem_same_band_point2 E.g hμt htSpec] at ht
  exact interior_windows_separated E ht ht'

theorem measurable_set_band_union2 (E : ZeroDensityData2 L) (j : ℕ) : MeasurableSet (E.bandSet j) := by
  unfold ZeroDensityData2.bandSet
  exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)

open Classical in
theorem fixed_site_profile_apply (E : ZeroDensityData2 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.fixedSiteProfile σ r τ j k =
      if j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) ∧ k < r then (σ (τ, j) k / (E.A : ℝ)).toNNReal else 0 := rfl

theorem mem_fixed_sites_of_fixed (E : ZeroDensityData2 L) {τ : L ≃ₐ[ℚ] L} {j : ℕ} (hj : j < E.index7) (ht : E.frobeniusNormalize (τ, j) = (τ, j)) :
    (τ, j) ∈ E.siteImage := by
  classical
  simp only [ZeroDensityData2.siteImage, Finset.mem_image]
  exact ⟨(τ, j), by simp [hj], ht⟩

theorem fixed_site_profile_le_one (E : ZeroDensityData2 L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} (r : ℕ)
    (hσ : ∀ V ∈ E.siteImage, ∀ k, σ V k ≤ E.A) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) : E.fixedSiteProfile σ r τ j k ≤ 1 := by
  rw [fixed_site_profile_apply]
  split_ifs with hc
  · have h1 : σ (τ, j) k / (E.A : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (hσ _ (mem_fixed_sites_of_fixed E hc.1 hc.2.1) k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

theorem fixed_site_profile_succ_le (E : ZeroDensityData2 L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} (r : ℕ)
    (hσ : ∀ V ∈ E.siteImage, Antitone (σ V)) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.fixedSiteProfile σ r τ j (k + 1) ≤ E.fixedSiteProfile σ r τ j k := by
  rw [fixed_site_profile_apply, fixed_site_profile_apply]
  by_cases hc : j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) ∧ k + 1 < r
  · have hkLtR : k < r := by have := hc.2.2; omega
    have hc' : j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) ∧ k < r := ⟨hc.1, hc.2.1, hkLtR⟩
    rw [if_pos hc, if_pos hc']
    exact Real.toNNReal_le_toNNReal
      (div_le_div_of_nonneg_right (hσ _ (mem_fixed_sites_of_fixed E hc.1 hc.2.1) (Nat.le_succ k)) E.A.coe_nonneg)
  · rw [if_neg hc]
    exact zero_le

theorem fixed_site_profile_eq_zero_of_le (E : ZeroDensityData2 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {r k : ℕ} (hk : r ≤ k)
    (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.fixedSiteProfile σ r τ j k = 0 := by
  rw [fixed_site_profile_apply, if_neg]
  rintro ⟨_, _, h⟩
  omega

theorem weight_le_one (E : ZeroDensityData2 L) {v : WeightProfile L} (hWitness : ∀ τ j k, v τ j k ≤ 1) (τ : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.weight3 v τ k μ ≤ 1 := by
  classical
  simp only [ZeroDensityData2.weight3]
  by_cases hμ : ∃ j₀ ∈ Finset.range E.index7, μ ∈ E.bandSet j₀
  · obtain ⟨j₀, hGridLowerBound, hMemAtIndex⟩ := hμ
    rw [Finset.sum_eq_single j₀]
    · rw [Set.indicator_of_mem hMemAtIndex, Pi.one_apply, mul_one]
      exact hWitness τ j₀ k
    · intro b _ hb
      have hb' : μ ∉ E.bandSet b := fun h => hb (block_index_unique E h hMemAtIndex)
      simp [Set.indicator_apply, hb']
    · intro h
      exact (h hGridLowerBound).elim
  · rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro j hj
      have hj' : μ ∉ E.bandSet j := fun h => hμ ⟨j, hj, h⟩
      simp [Set.indicator_apply, hj']

theorem is_band_constant_weight2 (E : ZeroDensityData2 L) (v : WeightProfile L) (τ : L ≃ₐ[ℚ] L) : E.g.IsBandConstant (E.weight3 v τ) := by
  classical
  refine ⟨fun k i _ μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩
  · simp only [ZeroDensityData2.weight3]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    by_cases hc : i ∈ E.gradedFamily j
    · rw [Set.indicator_of_mem ((mem_band_union_iff_mem_graded_family2 E hμ).2 hc),
        Set.indicator_of_mem ((mem_band_union_iff_mem_graded_family2 E hμ').2 hc)]
      rfl
    · have h1 : μ ∉ E.bandSet j := fun h => hc ((mem_band_union_iff_mem_graded_family2 E hμ).1 h)
      have h2 : μ' ∉ E.bandSet j := fun h => hc ((mem_band_union_iff_mem_graded_family2 E hμ').1 h)
      simp [Set.indicator_apply, h1, h2]
  · simp only [ZeroDensityData2.weight3]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have h1 : μ ∉ E.bandSet j := by
      intro h
      simp only [ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop] at h
      obtain ⟨t, ht, hμt⟩ := h
      exact hμ t (lt_grid_size_of_mem_graded_family2 E (Finset.mem_range.mp hj) ht) hμt
    simp [Set.indicator_apply, h1]

theorem is_decreasing_profile_weight (E : ZeroDensityData2 L) {v : WeightProfile L} {m : ℕ} (hWitness : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) (τ : L ≃ₐ[ℚ] L) :
    IsDecreasingProfile m (E.weight3 v τ) := by
  refine ⟨fun k => ?_, ⟨1, fun k μ => weight_le_one E hWitness τ k μ⟩, fun k μ => ?_, fun k hk => ?_⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.index7, v τ j k * (E.bandSet j).indicator 1 μ)
    exact Finset.measurable_sum _
      (fun j _ => (measurable_one.indicator (measurable_set_band_union2 E j)).const_mul _)
  · simp only [ZeroDensityData2.weight3]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hanti τ j k) (zero_le))
  · funext μ
    have h0 : ∀ j, v τ j k = 0 := fun j => hm τ j k hk
    simp only [ZeroDensityData2.weight3, h0, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

theorem bounded_profile_on_weight2 (E : ZeroDensityData2 L) {v : WeightProfile L} {m : ℕ} (hWitness : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) : GaloisWeightFamily.On2 E.g m (E.weight3 v) :=
  fun τ => ⟨is_decreasing_profile_weight E hWitness hanti hm τ, is_band_constant_weight2 E v τ, fun k μ => weight_le_one E hWitness τ k μ⟩

theorem fixedSiteProfile_quadratic_eq (E : ZeroDensityData2 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {m F : ℕ} (hF : F ≤ m)
    (h0 : ∀ V j, 0 ≤ σ V j) (h1 : ∀ V j, σ V j ≤ E.A) :
    (E.A : ℝ) ^ 2 * totalCrossEnergy m (E.weight3 (E.fixedSiteProfile σ F)) (E.weight3 (E.fixedSiteProfile σ F)) =
      ∑ V ∈ E.siteImage, E.bandWidth * ∑ j ∈ Finset.range F, σ V j ^ 2 := by
  classical
  have hind : ∀ j μ, (E.bandSet j).indicator (1 : ℝ → ℝ) μ =
      ∑ t ∈ E.gradedFamily j, (E.g.schemeTensor t).indicator (1 : ℝ → ℝ) μ := by
    intro j μ
    by_cases h : μ ∈ E.bandSet j
    · obtain ⟨t, ht, hμt⟩ : ∃ t ∈ E.gradedFamily j, μ ∈ E.g.schemeTensor t := by
        simpa [ZeroDensityData2.bandSet] using h
      rw [Set.indicator_of_mem h, Finset.sum_eq_single t (fun t' _ ht' => Set.indicator_of_notMem
        (fun h => ht' (eq_of_mem_same_band_point2 E.g h hμt)) _) (fun h' => absurd ht h'),
        Set.indicator_of_mem hμt]
    · rw [Set.indicator_of_notMem h]
      refine (Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem (fun hμ => h ?_) _).symm
      simp only [ZeroDensityData2.bandSet, Set.mem_iUnion]
      exact ⟨t, ht, hμ⟩
  have hcard : ∀ j, ((E.gradedFamily j).card : ℝ) = (E.N₁ : ℝ) - 1 := by
    intro j
    have h2 := E.hFiberCondition
    have e : (j + 1) * E.N₁ - 1 - j * E.N₁ = E.N₁ - 1 := by rw [Nat.add_mul, one_mul]; omega
    rw [ZeroDensityData2.gradedFamily, Nat.card_Ico, e, Nat.cast_sub (by omega), Nat.cast_one]
  have hIndicatorDivIntegrable : ∀ j, IntegrableOn (fun μ : ℝ => (E.bandSet j).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
    intro j
    simp_rw [hind, Finset.sum_div]
    exact integrable_finset_sum _ fun t _ => ShiftedStep.integrableOn_shell_div E.g t
  have hIndicatorDivIntegral : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (E.bandSet j).indicator (1 : ℝ → ℝ) μ / μ = E.bandWidth := by
    intro j
    simp_rw [hind, Finset.sum_div]
    rw [integral_finsetSum _ fun t _ => ShiftedStep.integrableOn_shell_div E.g t]
    simp_rw [ShiftedStep.integral_shell_div_eq_eta]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, ZeroDensityData2.bandWidth]
  have hsq : ∀ τ k μ, ((E.weight3 (E.fixedSiteProfile σ F) τ k μ : ℝ≥0) : ℝ) * ((E.weight3 (E.fixedSiteProfile σ F) τ k μ : ℝ≥0) : ℝ) =
      ∑ j ∈ Finset.range E.index7, (E.fixedSiteProfile σ F τ j k : ℝ) ^ 2 * (E.bandSet j).indicator (1 : ℝ → ℝ) μ := by
    intro τ k μ
    simp only [ZeroDensityData2.weight3, NNReal.coe_sum]
    by_cases hμ : ∃ j₀ ∈ Finset.range E.index7, μ ∈ E.bandSet j₀
    · obtain ⟨j₀, hGridLowerBound, hMemAtIndex⟩ := hμ
      have hz : ∀ b ∈ Finset.range E.index7, b ≠ j₀ → μ ∉ E.bandSet b :=
        fun b _ hb h => hb (block_index_unique E h hMemAtIndex)
      have e1 : ∑ j ∈ Finset.range E.index7, ((E.fixedSiteProfile σ F τ j k * (E.bandSet j).indicator 1 μ : ℝ≥0) : ℝ) =
          E.fixedSiteProfile σ F τ j₀ k := by
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_apply, hMemAtIndex]
        · intro b hb hbj
          simp [Set.indicator_apply, hz b hb hbj]
        · intro h
          exact (h hGridLowerBound).elim
      have e2 : ∑ j ∈ Finset.range E.index7, (E.fixedSiteProfile σ F τ j k : ℝ) ^ 2 * (E.bandSet j).indicator (1 : ℝ → ℝ) μ =
          (E.fixedSiteProfile σ F τ j₀ k : ℝ) ^ 2 := by
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_apply, hMemAtIndex]
        · intro b hb hbj
          simp [Set.indicator_apply, hz b hb hbj]
        · intro h
          exact (h hGridLowerBound).elim
      rw [e1, e2, sq]
    · have hz : ∀ j ∈ Finset.range E.index7, μ ∉ E.bandSet j := fun j hj h => hμ ⟨j, hj, h⟩
      have e1 : ∑ j ∈ Finset.range E.index7, ((E.fixedSiteProfile σ F τ j k * (E.bandSet j).indicator 1 μ : ℝ≥0) : ℝ) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [Set.indicator_apply, hz j hj]
      have e2 : ∑ j ∈ Finset.range E.index7, (E.fixedSiteProfile σ F τ j k : ℝ) ^ 2 * (E.bandSet j).indicator (1 : ℝ → ℝ) μ =
          0 := Finset.sum_eq_zero fun j hj => by simp [Set.indicator_apply, hz j hj]
      rw [e1, e2, mul_zero]
  have hWeightSqIntegral : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ),
      ((E.weight3 (E.fixedSiteProfile σ F) τ k μ : ℝ≥0) : ℝ) * ((E.weight3 (E.fixedSiteProfile σ F) τ k μ : ℝ≥0) : ℝ) / μ =
        ∑ j ∈ Finset.range E.index7, (E.fixedSiteProfile σ F τ j k : ℝ) ^ 2 * E.bandWidth := by
    intro τ k
    have h : (fun μ : ℝ => ((E.weight3 (E.fixedSiteProfile σ F) τ k μ : ℝ≥0) : ℝ) *
        ((E.weight3 (E.fixedSiteProfile σ F) τ k μ : ℝ≥0) : ℝ) / μ) = fun μ =>
        ∑ j ∈ Finset.range E.index7, (E.fixedSiteProfile σ F τ j k : ℝ) ^ 2 * ((E.bandSet j).indicator (1 : ℝ → ℝ) μ / μ) := by
      funext μ
      rw [hsq, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _
    rw [h, integral_finsetSum _ fun j _ => (hIndicatorDivIntegrable j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hIndicatorDivIntegral]
  have hθ : ∀ τ j k, (E.A : ℝ) ^ 2 * (E.fixedSiteProfile σ F τ j k : ℝ) ^ 2 =
      if j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) ∧ k < F then σ (τ, j) k ^ 2 else 0 := by
    intro τ j k
    rw [← mul_pow]
    unfold ZeroDensityData2.fixedSiteProfile
    split_ifs with h
    · rw [Real.coe_toNNReal _ (div_nonneg (h0 _ _) E.A.coe_nonneg)]
      rcases eq_or_ne (E.A : ℝ) 0 with hA | hA
      · have hPairIntegralEq := h1 (τ, j) k
        rw [hA] at hPairIntegralEq ⊢
        have : σ (τ, j) k = 0 := le_antisymm hPairIntegralEq (h0 _ _)
        rw [this]
        ring
      · field_simp
    · simp
  have hfix : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.index7 →
      E.frobeniusNormalize (E.frobeniusNormalize x) = E.frobeniusNormalize x ∧ (E.frobeniusNormalize x).2 < E.index7 := by
    rintro ⟨τ', j'⟩ hj'
    have hm := E.hFiberBound2
    have h1 := Nat.mod_add_div (E.index7 - 1 - j') E.m₁
    have h2 := Nat.mod_lt (E.index7 - 1 - j') (by omega : 0 < E.m₁)
    rw [mul_comm] at h1
    have hRemainderDivZero : (E.index7 - 1 - (j' + (E.index7 - 1 - j') / E.m₁ * E.m₁)) / E.m₁ = 0 :=
      Nat.div_eq_of_lt (by simp only at hj'; omega)
    refine ⟨?_, ?_⟩
    · show (E.Frame2⁻¹ ^ ((E.index7 - 1 - (j' + (E.index7 - 1 - j') / E.m₁ * E.m₁)) / E.m₁) *
          (E.Frame2⁻¹ ^ ((E.index7 - 1 - j') / E.m₁) * τ'),
          j' + (E.index7 - 1 - j') / E.m₁ * E.m₁ + (E.index7 - 1 - (j' + (E.index7 - 1 - j') / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
        (E.Frame2⁻¹ ^ ((E.index7 - 1 - j') / E.m₁) * τ', j' + (E.index7 - 1 - j') / E.m₁ * E.m₁)
      rw [hRemainderDivZero, pow_zero, one_mul, zero_mul, add_zero]
    · show j' + (E.index7 - 1 - j') / E.m₁ * E.m₁ < E.index7
      simp only at hj'
      omega
  have hFixedPointFilter : E.siteImage = (Finset.univ ×ˢ Finset.range E.index7).filter (fun x => E.frobeniusNormalize x = x) := by
    ext x
    simp only [ZeroDensityData2.siteImage, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hfix y hy).2, (hfix y hy).1⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨x, hx, hx'⟩
  unfold totalCrossEnergy crossEnergy
  simp_rw [hWeightSqIntegral]
  rw [hFixedPointFilter, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.mul_sum, ← mul_assoc, hθ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < E.index7 := Finset.mem_range.1 hj
  by_cases ht : E.frobeniusNormalize (τ, j) = (τ, j)
  · simp only [hj', ht, true_and, if_true, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have e : (Finset.range m).filter (· < F) = Finset.range F := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp [ht]

end ProfileQuadraticForm

end ZetaTheory.ZeroDensityData2.FixedSiteApproximation

end
