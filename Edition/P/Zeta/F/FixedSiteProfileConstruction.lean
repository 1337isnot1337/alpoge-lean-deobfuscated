/- Reading edition
Proves blocks of the index partition are disjoint, computes the fixed-site profile and
shows it is bounded, antitone and eventually zero, then builds the band-constant weight
and its approximation properties.
-/

module

public import P.Zeta.C.ChainDecompositionOfDepthFunctions
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.F.FiberProfileGeometry
public import P.Zeta.B.BandApproximationProfileEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FixedSiteProfiles

theorem cell_index_eq_of_mem (g : ExtendedGridPoint) {i t : ℕ} {μ : ℝ} (hi : μ ∈ g.schemeTensor i) (ht : μ ∈ g.schemeTensor t) : i = t := by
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

theorem index_lt_depth_bound (E : ZeroDensityData2 L) {j t : ℕ} (hj : j < E.index7) (ht : t ∈ E.gradedFamily j) : t < E.g.K := by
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

theorem mem_block_iff_index_mem_of_mem_cell (E : ZeroDensityData2 L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.schemeTensor i) :
    μ ∈ E.bandSet j ↔ i ∈ E.gradedFamily j := by
  simp only [ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    rwa [cell_index_eq_of_mem E.g hμ hμt]
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem block_index_unique (E : ZeroDensityData2 L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.bandSet j) (h' : μ ∈ E.bandSet j') : j = j' := by
  simp only [ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop] at h h'
  obtain ⟨t, ht, hμt⟩ := h
  obtain ⟨t', ht', htSpec⟩ := h'
  rw [cell_index_eq_of_mem E.g hμt htSpec] at ht
  exact interior_windows_separated E ht ht'

theorem measurable_set_block (E : ZeroDensityData2 L) (j : ℕ) : MeasurableSet (E.bandSet j) := by
  unfold ZeroDensityData2.bandSet
  exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)

open Classical in
theorem fixedSiteProfile_apply (E : ZeroDensityData2 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.fixedSiteProfile σ r τ j k =
      if j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) ∧ k < r then (σ (τ, j) k / (E.A : ℝ)).toNNReal else 0 := rfl

theorem mem_orbit_reps (E : ZeroDensityData2 L) {τ : L ≃ₐ[ℚ] L} {j : ℕ} (hj : j < E.index7) (ht : E.frobeniusNormalize (τ, j) = (τ, j)) :
    (τ, j) ∈ E.siteImage := by
  classical
  simp only [ZeroDensityData2.siteImage, Finset.mem_image]
  exact ⟨(τ, j), by simp [hj], ht⟩

theorem fixedSiteProfile_le_one (E : ZeroDensityData2 L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} (r : ℕ)
    (hσ : ∀ V ∈ E.siteImage, ∀ k, σ V k ≤ E.A) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) : E.fixedSiteProfile σ r τ j k ≤ 1 := by
  rw [fixedSiteProfile_apply]
  split_ifs with hc
  · have h1 : σ (τ, j) k / (E.A : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (hσ _ (mem_orbit_reps E hc.1 hc.2.1) k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

theorem fixedSiteProfile_antitone (E : ZeroDensityData2 L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} (r : ℕ)
    (hσ : ∀ V ∈ E.siteImage, Antitone (σ V)) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.fixedSiteProfile σ r τ j (k + 1) ≤ E.fixedSiteProfile σ r τ j k := by
  rw [fixedSiteProfile_apply, fixedSiteProfile_apply]
  by_cases hc : j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) ∧ k + 1 < r
  · have hkLtR : k < r := by have := hc.2.2; omega
    have hc' : j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) ∧ k < r := ⟨hc.1, hc.2.1, hkLtR⟩
    rw [if_pos hc, if_pos hc']
    exact Real.toNNReal_le_toNNReal
      (div_le_div_of_nonneg_right (hσ _ (mem_orbit_reps E hc.1 hc.2.1) (Nat.le_succ k)) E.A.coe_nonneg)
  · rw [if_neg hc]
    exact zero_le

theorem fixedSiteProfile_eq_zero (E : ZeroDensityData2 L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {r k : ℕ} (hk : r ≤ k)
    (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.fixedSiteProfile σ r τ j k = 0 := by
  rw [fixedSiteProfile_apply, if_neg]
  rintro ⟨_, _, h⟩
  omega

theorem weight_le_one (E : ZeroDensityData2 L) {v : WeightProfile L} (hWitness : ∀ τ j k, v τ j k ≤ 1) (τ : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.weight3 v τ k μ ≤ 1 := by
  classical
  simp only [ZeroDensityData2.weight3]
  by_cases hμ : ∃ j₀ ∈ Finset.range E.index7, μ ∈ E.bandSet j₀
  · obtain ⟨j₀, hj0Mem, hj0Spec⟩ := hμ
    rw [Finset.sum_eq_single j₀]
    · rw [Set.indicator_of_mem hj0Spec, Pi.one_apply, mul_one]
      exact hWitness τ j₀ k
    · intro b _ hb
      have hb' : μ ∉ E.bandSet b := fun h => hb (block_index_unique E h hj0Spec)
      simp [Set.indicator_apply, hb']
    · intro h
      exact (h hj0Mem).elim
  · rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro j hj
      have hj' : μ ∉ E.bandSet j := fun h => hμ ⟨j, hj, h⟩
      simp [Set.indicator_apply, hj']

theorem weight_isBandConstant (E : ZeroDensityData2 L) (v : WeightProfile L) (τ : L ≃ₐ[ℚ] L) : E.g.IsBandConstant (E.weight3 v τ) := by
  classical
  refine ⟨fun k i _ μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩
  · simp only [ZeroDensityData2.weight3]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    by_cases hc : i ∈ E.gradedFamily j
    · rw [Set.indicator_of_mem ((mem_block_iff_index_mem_of_mem_cell E hμ).2 hc),
        Set.indicator_of_mem ((mem_block_iff_index_mem_of_mem_cell E hμ').2 hc)]
      rfl
    · have h1 : μ ∉ E.bandSet j := fun h => hc ((mem_block_iff_index_mem_of_mem_cell E hμ).1 h)
      have h2 : μ' ∉ E.bandSet j := fun h => hc ((mem_block_iff_index_mem_of_mem_cell E hμ').1 h)
      simp [Set.indicator_apply, h1, h2]
  · simp only [ZeroDensityData2.weight3]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have h1 : μ ∉ E.bandSet j := by
      intro h
      simp only [ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop] at h
      obtain ⟨t, ht, hμt⟩ := h
      exact hμ t (index_lt_depth_bound E (Finset.mem_range.mp hj) ht) hμt
    simp [Set.indicator_apply, h1]

theorem weight_isDecreasing (E : ZeroDensityData2 L) {v : WeightProfile L} {m : ℕ} (hWitness : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) (τ : L ≃ₐ[ℚ] L) :
    IsDecreasingProfile m (E.weight3 v τ) := by
  refine ⟨fun k => ?_, ⟨1, fun k μ => weight_le_one E hWitness τ k μ⟩, fun k μ => ?_, fun k hk => ?_⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.index7, v τ j k * (E.bandSet j).indicator 1 μ)
    exact Finset.measurable_sum _
      (fun j _ => (measurable_one.indicator (measurable_set_block E j)).const_mul _)
  · simp only [ZeroDensityData2.weight3]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hanti τ j k) (zero_le))
  · funext μ
    have h0 : ∀ j, v τ j k = 0 := fun j => hm τ j k hk
    simp only [ZeroDensityData2.weight3, h0, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

theorem weight_bounded_profile (E : ZeroDensityData2 L) {v : WeightProfile L} {m : ℕ} (hWitness : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) : GaloisWeightFamily.On2 E.g m (E.weight3 v) :=
  fun τ => ⟨weight_isDecreasing E hWitness hanti hm τ, weight_isBandConstant E v τ, fun k μ => weight_le_one E hWitness τ k μ⟩

open Classical in
def fibreDepth (E : ZeroDensityData2 L) (f : DepthProfile L) : DepthProfile L := fun τ j =>
  if j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) then E.classMass f (τ, j) else 0

open Classical in
theorem fibreDepth_apply (E : ZeroDensityData2 L) (f : DepthProfile L) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    fibreDepth E f τ j = if j < E.index7 ∧ E.frobeniusNormalize (τ, j) = (τ, j) then E.classMass f (τ, j) else 0 := rfl

theorem fibreDepth_le (E : ZeroDensityData2 L) {f : DepthProfile L} {F : ℕ} (hF : ∀ V, E.classMass f V ≤ F) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    fibreDepth E f τ j ≤ F := by
  rw [fibreDepth_apply]
  split_ifs
  · exact hF _
  · exact Nat.zero_le _

theorem gatherAt_fibreDepth (E : ZeroDensityData2 L) (f : DepthProfile L) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.classMass (fibreDepth E f) V = fibreDepth E f V.1 V.2 := by
  classical
  unfold ZeroDensityData2.classMass
  refine Finset.sum_eq_single V (fun b hb hbNe => ?_) (fun hV => ?_)
  · rw [Finset.mem_filter] at hb
    rw [fibreDepth_apply, if_neg]
    rintro ⟨_, ht⟩
    have ht' : E.frobeniusNormalize b = b := ht
    exact hbNe (ht'.symm.trans hb.2)
  · rw [fibreDepth_apply, if_neg]
    rintro ⟨hj, ht⟩
    exact hV (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hj⟩, ht⟩)

theorem weight_le_level_set (E : ZeroDensityData2 L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} {f : DepthProfile L} (r : ℕ)
    (hσ1 : ∀ V ∈ E.siteImage, ∀ k, σ V k ≤ E.A) (hSigmaNonneg9 : ∀ V ∈ E.siteImage, ∀ k, E.classMass f V ≤ k → σ V k = 0)
    (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) : E.weight3 (E.fixedSiteProfile σ r) τ k μ ≤ E.weightLevelSet (fibreDepth E f) τ k μ := by
  classical
  simp only [ZeroDensityData2.weight3, ZeroDensityData2.weightLevelSet]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hk : k < fibreDepth E f τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left (zero_le) (fixedSiteProfile_le_one E r hσ1 τ j k)
  · rw [if_neg hk]
    have h0 : E.fixedSiteProfile σ r τ j k = 0 := by
      rw [fixedSiteProfile_apply]
      split_ifs with hc
      · rw [fibreDepth_apply, if_pos ⟨hc.1, hc.2.1⟩, not_lt] at hk
        rw [hSigmaNonneg9 _ (mem_orbit_reps E hc.1 hc.2.1) k hk, zero_div, Real.toNNReal_zero]
      · rfl
    rw [h0, zero_mul]

end FixedSiteProfiles

open FixedSiteProfiles in
theorem profile_and_approx_of_family (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → DepthProfile L) (n m F : ℕ) (Λ : ℝ), E.IsSeparatedFamily f n m F Λ →
      GaloisWeightFamily.On2 E.g m (E.weight3 (E.fixedSiteProfile (E.chainProfile (sumDepths f)) F)) ∧
        E.liftStable m F (E.Z ^ k)⁻¹ (E.weight3 (E.fixedSiteProfile (E.chainProfile (sumDepths f)) F)) := by
  intro k
  obtain ⟨c, hc⟩ := weight_stability_of_level_bound hH k
  refine ⟨c, fun E hE ι _ _ f n m F Λ h => ?_⟩
  have hBoundA : ∀ V ∈ E.siteImage, ∀ j, E.chainProfile (sumDepths f) V j ≤ E.A := fun V hV j =>
    (E.family_fiber_profile_le h hV j).trans h.hFLambdaDivPLeA
  have hAntitone4 : ∀ V ∈ E.siteImage, Antitone (E.chainProfile (sumDepths f) V) := fun V hV =>
    (E.fiber_profile_antitone_nonneg (sumDepths f) hV).1
  have hSigmaNonneg9 : ∀ V ∈ E.siteImage, ∀ j, E.classMass (sumDepths f) V ≤ j → E.chainProfile (sumDepths f) V j = 0 :=
    fun V hV j hj => E.fiber_profile_zero_of_size_le (sumDepths f) hV hj
  have hon : GaloisWeightFamily.On2 E.g m (E.weight3 (E.fixedSiteProfile (E.chainProfile (sumDepths f)) F)) :=
    weight_bounded_profile E (fixedSiteProfile_le_one E F hBoundA) (fixedSiteProfile_antitone E F hAntitone4)
      (fun τ j k' hk' => fixedSiteProfile_eq_zero E _ (h.hFLeM.trans hk') τ j)
  refine ⟨hon, ?_⟩
  have hm1 : 1 ≤ m := h.one_le_n.trans h.n_le_m
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  have hFLeZCube : (F : ℝ) ≤ E.Z ^ 3 := by
    calc (F : ℝ) ≤ m := by exact_mod_cast h.hFLeM
      _ ≤ E.Z := h.m_le_Z
      _ ≤ E.Z ^ 3 := le_self_pow₀ hOneLeZ (by norm_num)
  refine hc E hE m F _ (fibreDepth E (sumDepths f)) hm1 h.m_le_Z h.mLeN hFLeZCube (fun τ j => ?_) hon
    (fun τ k' μ => weight_le_level_set E F hBoundA hSigmaNonneg9 τ k' μ) (fun V => ?_)
  · exact (fibreDepth_le E h.aggregate_sum_flat_le τ j).trans h.hFLeM
  · rw [gatherAt_fibreDepth]
    exact fibreDepth_le E h.aggregate_sum_flat_le V.1 V.2

end ZetaTheory.ZeroDensityData2

end
