/- Reading edition
Proves disjointness and measurability of grid windows and blocks, band-constancy and
level-set upper bounds for weight profiles, and idempotence and index bounds for the orbit
representative map.
-/

module
public import P.Zeta.C.ChainDecompositionOfDepthFunctions
public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.Zeta.F.FiberProfileGeometry
public import P.Zeta.S.SchemeFamilySumAndSizeBounds
public import P.ZeroEstimates.R.ReductionAtPrimeProperties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.SiteSplitting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FieldIndex

theorem eq_of_mem_same_band_point (g : ExtendedGridPoint) {i t : ℕ} {μ : ℝ} (hi : μ ∈ g.schemeTensor i) (ht : μ ∈ g.schemeTensor t) : i = t := by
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

theorem block_index_unique (E : ZeroDensityData2 L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.bandSet j) (h' : μ ∈ E.bandSet j') :
    j = j' := by
  simp only [ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop] at h h'
  obtain ⟨t, ht, hμt⟩ := h
  obtain ⟨t', ht', htSpec⟩ := h'
  rw [eq_of_mem_same_band_point E.g hμt htSpec] at ht
  exact interior_windows_separated E ht ht'

theorem mem_band_union_iff_mem_graded_family (E : ZeroDensityData2 L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.schemeTensor i) :
    μ ∈ E.bandSet j ↔ i ∈ E.gradedFamily j := by
  simp only [ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    rwa [eq_of_mem_same_band_point E.g hμ hμt]
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem lt_grid_size_of_mem_graded_family (E : ZeroDensityData2 L) {j t : ℕ} (hj : j < E.index7) (ht : t ∈ E.gradedFamily j) : t < E.g.K := by
  simp only [ZeroDensityData2.gradedFamily, Finset.mem_Ico] at ht
  rw [E.primeField]
  have h1 : (j + 1) * E.N₁ ≤ E.N₁ * E.index7 := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
  exact lt_of_lt_of_le ht.2 ((Nat.sub_le _ _).trans h1)

theorem measurable_set_band_union (E : ZeroDensityData2 L) (j : ℕ) : MeasurableSet (E.bandSet j) := by
  unfold ZeroDensityData2.bandSet
  exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)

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

theorem is_band_constant_weight (E : ZeroDensityData2 L) (v : WeightProfile L) (τ : L ≃ₐ[ℚ] L) : E.g.IsBandConstant (E.weight3 v τ) := by
  classical
  refine ⟨fun k i _ μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩
  · simp only [ZeroDensityData2.weight3]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    by_cases hc : i ∈ E.gradedFamily j
    · rw [Set.indicator_of_mem ((mem_band_union_iff_mem_graded_family E hμ).2 hc),
        Set.indicator_of_mem ((mem_band_union_iff_mem_graded_family E hμ').2 hc)]
      rfl
    · have h1 : μ ∉ E.bandSet j := fun h => hc ((mem_band_union_iff_mem_graded_family E hμ).1 h)
      have h2 : μ' ∉ E.bandSet j := fun h => hc ((mem_band_union_iff_mem_graded_family E hμ').1 h)
      simp [Set.indicator_apply, h1, h2]
  · simp only [ZeroDensityData2.weight3]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have h1 : μ ∉ E.bandSet j := by
      intro h
      simp only [ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop] at h
      obtain ⟨t, ht, hμt⟩ := h
      exact hμ t (lt_grid_size_of_mem_graded_family E (Finset.mem_range.mp hj) ht) hμt
    simp [Set.indicator_apply, h1]

theorem bounded_profile_on_weight (E : ZeroDensityData2 L) {v : WeightProfile L} {m : ℕ} (hWitness : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) : GaloisWeightFamily.On2 E.g m (E.weight3 v) := by
  intro τ
  refine ⟨⟨fun k => ?_, ⟨1, fun k μ => weight_le_one E hWitness τ k μ⟩, fun k μ => ?_, fun k hk => ?_⟩,
    is_band_constant_weight E v τ, fun k μ => weight_le_one E hWitness τ k μ⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.index7, v τ j k * (E.bandSet j).indicator 1 μ)
    exact Finset.measurable_sum _
      (fun j _ => (measurable_one.indicator (measurable_set_band_union E j)).const_mul _)
  · simp only [ZeroDensityData2.weight3]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hanti τ j k) (zero_le))
  · funext μ
    have h0 : ∀ j, v τ j k = 0 := fun j => hm τ j k hk
    simp only [ZeroDensityData2.weight3, h0, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

theorem weight_le_weightLevelSet (E : ZeroDensityData2 L) {v : WeightProfile L} {g : DepthProfile L} (hWitness : ∀ τ j k, v τ j k ≤ 1)
    (h0 : ∀ τ j k, ¬ k < g τ j → v τ j k = 0) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.weight3 v τ k μ ≤ E.weightLevelSet g τ k μ := by
  classical
  simp only [ZeroDensityData2.weight3, ZeroDensityData2.weightLevelSet]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hk : k < g τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left (zero_le) (hWitness τ j k)
  · rw [if_neg hk, h0 τ j k hk, zero_mul]

theorem site_projection_idempotent2 (E : ZeroDensityData2 L) (x : (L ≃ₐ[ℚ] L) × ℕ) : E.frobeniusNormalize (E.frobeniusNormalize x) = E.frobeniusNormalize x := by
  have hm := E.hFiberBound2
  have h1 := Nat.div_add_mod' (E.index7 - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.index7 - 1 - x.2) (show E.m₁ > 0 by omega)
  have h3 := Nat.div_mul_le_self (E.index7 - 1 - x.2) E.m₁
  have h0 : (E.index7 - 1 - (x.2 + (E.index7 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0 := by
    apply Nat.div_eq_of_lt
    omega
  show (E.Frame2⁻¹ ^ ((E.index7 - 1 - (x.2 + (E.index7 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁) *
      (E.Frame2⁻¹ ^ ((E.index7 - 1 - x.2) / E.m₁) * x.1),
    x.2 + (E.index7 - 1 - x.2) / E.m₁ * E.m₁ + (E.index7 - 1 - (x.2 + (E.index7 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
      (E.Frame2⁻¹ ^ ((E.index7 - 1 - x.2) / E.m₁) * x.1, x.2 + (E.index7 - 1 - x.2) / E.m₁ * E.m₁)
  rw [h0, pow_zero, one_mul, zero_mul, add_zero]

theorem representative_snd_lt (E : ZeroDensityData2 L) {x : (L ≃ₐ[ℚ] L) × ℕ} (hx : x.2 < E.index7) : (E.frobeniusNormalize x).2 < E.index7 := by
  have h3 := Nat.div_mul_le_self (E.index7 - 1 - x.2) E.m₁
  show x.2 + (E.index7 - 1 - x.2) / E.m₁ * E.m₁ < E.index7
  omega

end FieldIndex

end ZetaTheory.ZeroDensityData2.SiteSplitting
