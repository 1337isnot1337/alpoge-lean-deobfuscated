/- Reading edition
Defines scheme and weight restrictions to representative sets, proves additive weight
decomposition over slices and cardinality bounds, and verifies invariance of low-order
modular reductions under high-digit replacement.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.C.CellBlockCombinatorics
public import P.Zeta.M.ModularVectorCouplingsAndTranslations

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.SliceDecomposition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2.CellBlocks

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : ZeroDensityData2 L)

open Classical in
def restrictScheme (f : DepthProfile L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) : DepthProfile L :=
  fun τ j => if j < E.index7 ∧ E.frobeniusNormalize (τ, j) ∈ A then f τ j else 0

def sliceScheme (f : DepthProfile L) (V : (L ≃ₐ[ℚ] L) × ℕ) : DepthProfile L := restrictScheme E f {V}

open Classical in
def restrictWeights2 (v : WeightProfile L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) : WeightProfile L :=
  fun τ j k => if E.frobeniusNormalize (τ, j) ∈ A then v τ j k else 0

theorem restrict_weights_singleton (v : WeightProfile L) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    restrictWeights2 E v {V} = E.restrictToClass v V := by
  funext τ j k
  simp only [restrictWeights2, ZeroDensityData2.restrictToClass]
  by_cases hV : E.frobeniusNormalize (τ, j) = V
  · rw [if_pos (Finset.mem_singleton.2 hV), if_pos hV]
  · rw [if_neg (fun h => hV (Finset.mem_singleton.1 h)), if_neg hV]

theorem weight_restrict_all_reps (v : WeightProfile L) : E.weight3 (restrictWeights2 E v E.siteImage) = E.weight3 v := by
  funext τ k μ
  unfold ZeroDensityData2.weight3
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [restrictWeights2]
  rw [if_pos (mem_orbit_reps E τ (Finset.mem_range.1 hj))]

open Classical in
theorem weight_restrict_insert (v : WeightProfile L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.weight3 (restrictWeights2 E v (insert V A)) = E.weight3 (restrictWeights2 E v A) + E.weight3 (E.restrictToClass v V) := by
  funext τ k μ
  simp only [Pi.add_apply, ZeroDensityData2.weight3]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [restrictWeights2, ZeroDensityData2.restrictToClass, Finset.mem_insert]
  by_cases h1 : E.frobeniusNormalize (τ, j) = V
  · have h2 : E.frobeniusNormalize (τ, j) ∉ A := h1 ▸ hV
    rw [if_pos (Or.inl h1), if_neg h2, if_pos h1, zero_mul, zero_add]
  · by_cases h2 : E.frobeniusNormalize (τ, j) ∈ A
    · rw [if_pos (Or.inr h2), if_pos h2, if_neg h1, zero_mul, add_zero]
    · rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg h2, if_neg h1, zero_mul, zero_add]

theorem weight_eq_sum_slices (v : WeightProfile L) : E.weight3 v = ∑ V ∈ E.siteImage, E.weight3 (E.restrictToClass v V) := by
  classical
  funext τ k μ
  simp only [Finset.sum_apply, ZeroDensityData2.weight3, ZeroDensityData2.restrictToClass]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (mem_orbit_reps E τ (Finset.mem_range.1 hj))]

theorem weight_restrict_le_level_set {v : WeightProfile L} {f : DepthProfile L} (h : ∀ τ k μ, E.weight3 v τ k μ ≤ E.weightLevelSet f τ k μ)
    (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.weight3 (restrictWeights2 E v A) τ k μ ≤ E.weightLevelSet (restrictScheme E f A) τ k μ := by
  by_cases hμ : ∃ otherIndex < E.index7, μ ∈ E.bandSet otherIndex
  · obtain ⟨otherIndex, hj0, h0⟩ := hμ
    have hAtTauKMu := h τ k μ
    rw [weight_apply_of_mem_cell E _ hj0 h0, level_apply_of_mem_cell E _ hj0 h0] at hAtTauKMu
    rw [weight_apply_of_mem_cell E _ hj0 h0, level_apply_of_mem_cell E _ hj0 h0]
    simp only [restrictWeights2]
    by_cases hA : E.frobeniusNormalize (τ, otherIndex) ∈ A
    · have hc : restrictScheme E f A τ otherIndex = f τ otherIndex := by
        simp only [restrictScheme]
        exact if_pos ⟨hj0, hA⟩
      rw [if_pos hA, hc]
      exact hAtTauKMu
    · rw [if_neg hA]
      exact zero_le
  · push_neg at hμ
    rw [weight_eq_zero_of_not_mem E _ hμ]
    exact zero_le

theorem profile_on_weight_restrict {m : ℕ} {v : WeightProfile L} (h : GaloisWeightFamily.On2 E.g m (E.weight3 v)) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :
    GaloisWeightFamily.On2 E.g m (E.weight3 (restrictWeights2 E v A)) := by
  intro τ
  obtain ⟨⟨hm, ⟨B, hB⟩, ha, hz⟩, ⟨hc, ho⟩, h1⟩ := h τ
  classical
  set S : Set ℝ := ⋃ j ∈ (Finset.range E.index7).filter (fun j => E.frobeniusNormalize (τ, j) ∈ A), E.bandSet j with hS
  have hMeasurableS : MeasurableSet S := Finset.measurableSet_biUnion _ fun j _ => measurableSet_cell_union E j
  have hMemSIff : ∀ {otherIndex : ℕ} {μ : ℝ}, otherIndex < E.index7 → μ ∈ E.bandSet otherIndex → (μ ∈ S ↔ E.frobeniusNormalize (τ, otherIndex) ∈ A) := by
    intro otherIndex μ hj0 h0
    rw [hS, Set.mem_iUnion₂]
    constructor
    · rintro ⟨j, hj, hMuMem⟩
      have hImageMemA := (Finset.mem_filter.1 hj).2
      by_cases hjLe2 : j = otherIndex
      · exact hjLe2 ▸ hImageMemA
      · exact (cell_unions_disjoint E hjLe2 hMuMem h0).elim
    · intro hA
      exact ⟨otherIndex, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj0, hA⟩, h0⟩
  have key : ∀ k, E.weight3 (restrictWeights2 E v A) τ k = S.indicator (E.weight3 v τ k) := by
    intro k
    funext μ
    by_cases hμ : ∃ otherIndex < E.index7, μ ∈ E.bandSet otherIndex
    · obtain ⟨otherIndex, hj0, h0⟩ := hμ
      rw [weight_apply_of_mem_cell E _ hj0 h0]
      simp only [restrictWeights2]
      by_cases hA : E.frobeniusNormalize (τ, otherIndex) ∈ A
      · rw [if_pos hA, Set.indicator_of_mem ((hMemSIff hj0 h0).2 hA), weight_apply_of_mem_cell E _ hj0 h0]
      · rw [if_neg hA, Set.indicator_of_notMem (fun hm' => hA ((hMemSIff hj0 h0).1 hm'))]
    · push_neg at hμ
      rw [weight_eq_zero_of_not_mem E _ hμ]
      by_cases hS' : μ ∈ S
      · rw [Set.indicator_of_mem hS', weight_eq_zero_of_not_mem E _ hμ]
      · rw [Set.indicator_of_notMem hS']
  have hle : ∀ k μ, E.weight3 (restrictWeights2 E v A) τ k μ ≤ E.weight3 v τ k μ := by
    intro k μ
    rw [key]
    exact Set.indicator_le_self S _ μ
  refine ⟨⟨fun k => ?_, ⟨B, fun k μ => (hle k μ).trans (hB k μ)⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨?_, ?_⟩,
    fun k μ => (hle k μ).trans (h1 k μ)⟩
  · rw [key]
    exact (hm k).indicator hMeasurableS
  · rw [key, key]
    exact Set.indicator_le_indicator (ha k μ)
  · rw [key, hz k hk, Set.indicator_zero']
  · intro k i hi μ hμ μ' hμ'
    rw [key]
    have hiff : μ ∈ S ↔ μ' ∈ S := by
      rw [hS, Set.mem_iUnion₂, Set.mem_iUnion₂]
      simp only [mem_cell_union_iff_mem_block E hμ, mem_cell_union_iff_mem_block E hμ']
    by_cases hMuMemS : μ ∈ S
    · rw [Set.indicator_of_mem hMuMemS, Set.indicator_of_mem (hiff.1 hMuMemS)]
      exact hc k i hi μ hμ μ' hμ'
    · rw [Set.indicator_of_notMem hMuMemS, Set.indicator_of_notMem (fun h' => hMuMemS (hiff.2 h'))]
  · intro k μ hμ
    have h0 := ho k μ hμ
    rw [key]
    by_cases hMuMemS : μ ∈ S
    · rw [Set.indicator_of_mem hMuMemS, h0]
    · rw [Set.indicator_of_notMem hMuMemS]

theorem hMapLevels {m : ℕ} {f : DepthProfile L} (h : ∀ τ j, f τ j ≤ m) : GaloisWeightFamily.On2 E.g m (E.weightLevelSet f) := by
  intro τ
  have hle : ∀ k μ, E.weightLevelSet f τ k μ ≤ 1 := by
    intro k μ
    by_cases hμ : ∃ otherIndex < E.index7, μ ∈ E.bandSet otherIndex
    · obtain ⟨otherIndex, hj0, h0⟩ := hμ
      rw [level_apply_of_mem_cell E _ hj0 h0]
      split_ifs
      · exact le_refl _
      · exact zero_le
    · push_neg at hμ
      rw [level_eq_zero_of_not_mem E _ hμ]
      exact zero_le
  refine ⟨⟨fun k => ?_, ⟨1, hle⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨?_, ?_⟩, hle⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.index7, if k < f τ j then (E.bandSet j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hk : k < f τ j
    · simp only [hk, if_true]
      exact measurable_const.indicator (measurableSet_cell_union E j)
    · simp only [hk, if_false]
      exact measurable_const
  · simp only [ZeroDensityData2.weightLevelSet]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h1 : k + 1 < f τ j
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      exact zero_le
  · funext μ
    simp only [ZeroDensityData2.weightLevelSet, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := h τ j
    rw [if_neg (by omega)]
  · intro k i hi μ hμ μ' hμ'
    simp only [ZeroDensityData2.weightLevelSet]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ∈ E.gradedFamily j
    · rw [Set.indicator_of_mem ((mem_cell_union_iff_mem_block E hμ).2 hij),
        Set.indicator_of_mem ((mem_cell_union_iff_mem_block E hμ').2 hij), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (fun h' => hij ((mem_cell_union_iff_mem_block E hμ).1 h')),
        Set.indicator_of_notMem (fun h' => hij ((mem_cell_union_iff_mem_block E hμ').1 h'))]
  · intro k μ hμ
    refine level_eq_zero_of_not_mem E _ fun j hj hmem => ?_
    simp only [ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨t, ht, hμt⟩ := hmem
    exact hμ t (lt_top_index_of_mem_block E ht hj) hμt

open Classical in
theorem scheme_bounded_support_valid {m : ℕ} {f : DepthProfile L} (h : ∀ τ j, f τ j ≤ m) (h0 : ∀ τ j, E.index7 ≤ j → f τ j = 0) :
    E.ImportedChain m (E.total_layout_size_le f) f := by
  suffices H : ∀ (n : ℕ) (f : DepthProfile L), (∀ τ j, f τ j ≤ m) → (∀ τ j, E.index7 ≤ j → f τ j = 0) →
      E.total_layout_size_le f = n → E.ImportedChain m n f from H _ f h h0 rfl
  intro n
  induction n with
  | zero =>
    intro f hm hz ht
    have hf : f = 0 := by
      funext τ j
      by_cases hj : j < E.index7
      · have h1 := (Finset.sum_eq_zero_iff.1 ht) τ (Finset.mem_univ _)
        exact (Finset.sum_eq_zero_iff.1 h1) j (Finset.mem_range.2 hj)
      · exact hz τ j (not_lt.1 hj)
    exact ⟨fun _ => 0, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ τ j => Nat.zero_le _⟩, hf.symm⟩
  | succ n ih =>
    intro f hm hz ht
    obtain ⟨τ, j, hj, hpos⟩ : ∃ τ j, j < E.index7 ∧ 0 < f τ j := by
      by_contra hNonzero
      push_neg at hNonzero
      have : E.total_layout_size_le f = 0 := Finset.sum_eq_zero fun τ _ =>
        Finset.sum_eq_zero fun j hj => Nat.le_zero.1 (hNonzero τ j (Finset.mem_range.1 hj))
      omega
    have hUpdate3 := total_update_add_eq E f τ hj (f τ j - 1)
    set f' : DepthProfile L := Function.update f τ (Function.update (f τ) j (f τ j - 1)) with hf'
    have hle : ∀ τ' j', f' τ' j' ≤ f τ' j' := by
      intro τ' j'
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2
          simp [hf']
        · simp [hf', Function.update_of_ne h2]
      · simp [hf', Function.update_of_ne h1]
    have hSizeFPrimeEq : E.total_layout_size_le f' = n := by omega
    obtain ⟨F', hF', hFPrimeSpec⟩ := ih f' (fun τ' j' => (hle τ' j').trans (hm τ' j'))
      (fun τ' j' hj' => Nat.eq_zero_of_le_zero ((hle τ' j').trans (hz τ' j' hj').le)) hSizeFPrimeEq
    refine ⟨fun i => if i = n + 1 then f else F' i, ⟨?_, fun i hi => ?_, fun i hi τ' j' => ?_⟩, if_pos rfl⟩
    · show (if (0 : ℕ) = n + 1 then f else F' 0) = 0
      rw [if_neg (show ¬ (0 : ℕ) = n + 1 by omega)]
      exact hF'.1
    · by_cases hBounds2 : i = n
      · refine ⟨τ, j, hj, ?_⟩
        dsimp only
        rw [if_pos (show i + 1 = n + 1 by omega), if_neg (show ¬ i = n + 1 by omega), hBounds2, hFPrimeSpec]
        simp [hf', Nat.sub_add_cancel hpos]
      · dsimp only
        rw [if_neg (show ¬ i + 1 = n + 1 by omega), if_neg (show ¬ i = n + 1 by omega)]
        exact hF'.2.1 i (by omega)
    · dsimp only
      by_cases hBounds2 : i = n + 1
      · rw [if_pos hBounds2]
        exact hm τ' j'
      · rw [if_neg hBounds2]
        exact hF'.2.2 i (by omega) τ' j'

theorem total_size_slice_scheme (f : DepthProfile L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.total_layout_size_le (sliceScheme E f V) = E.classMass f V := by
  unfold ZeroDensityData2.total_layout_size_le ZeroDensityData2.classMass sliceScheme restrictScheme
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j hj => ?_
  by_cases hV : E.frobeniusNormalize (τ, j) = V
  · rw [if_pos ⟨Finset.mem_range.1 hj, Finset.mem_singleton.2 hV⟩, if_pos hV]
  · rw [if_neg (fun hc => hV (Finset.mem_singleton.1 hc.2)), if_neg hV]

theorem restrict_scheme_disjoint_slice (f f' : DepthProfile L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.disjointSupports (restrictScheme E f A) (sliceScheme E f' V) := by
  intro x y _ _ hfx hfy hxy
  simp only [sliceScheme, restrictScheme] at hfx hfy
  have hA : E.frobeniusNormalize (x.1, x.2) ∈ A := by
    by_contra hn
    exact hfx (by rw [if_neg (fun hc => hn hc.2)])
  have hV' : E.frobeniusNormalize (y.1, y.2) = V := by
    by_contra hn
    exact hfy (by rw [if_neg (fun hc => hn (Finset.mem_singleton.1 hc.2))])
  simp only [Prod.mk.eta] at hA hV'
  rw [hxy, hV'] at hA
  exact hV hA

theorem total_size_le_cube_div_four {m : ℕ} {f : DepthProfile L} (hm : (m : ℝ) ≤ E.Z) (h : ∀ τ j, f τ j ≤ m) :
    (E.total_layout_size_le f : ℝ) ≤ E.Z ^ 3 / 4 := by
  have hZPos : (0 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  have h1 : E.total_layout_size_le f ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.index7 * m) := by
    unfold ZeroDensityData2.total_layout_size_le
    calc ∑ τ, ∑ j ∈ Finset.range E.index7, f τ j ≤ ∑ automorphism2 : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.index7, m :=
          Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => h τ j
      _ = _ := by simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : (E.total_layout_size_le f : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.index7 : ℝ) * m) := by exact_mod_cast h1
  have hd := card_galois_le_scale_div_four E
  have hK := num_blocks_le_scale_div_two E
  calc (E.total_layout_size_le f : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.index7 : ℝ) * m) := h2
    _ ≤ (E.Z / 4) * ((E.Z / 2) * E.Z) := by gcongr
    _ ≤ E.Z ^ 3 / 4 := by
      rw [show E.Z / 4 * (E.Z / 2 * E.Z) = E.Z ^ 3 / 8 by ring]
      linarith [pow_nonneg hZPos 3]

theorem reps_card_le_Z_sq : (E.siteImage.card : ℝ) ≤ E.Z ^ 2 := by
  have hZPos : (0 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  have h1 : E.siteImage.card ≤ Fintype.card (L ≃ₐ[ℚ] L) * E.index7 := by
    classical
    unfold ZeroDensityData2.siteImage
    exact Finset.card_image_le.trans (le_of_eq (by simp [Finset.card_product]))
  have h2 : (E.siteImage.card : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.index7 := by exact_mod_cast h1
  have hd := card_galois_le_scale_div_four E
  have hK := num_blocks_le_scale_div_two E
  calc (E.siteImage.card : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.index7 := h2
    _ ≤ (E.Z / 4) * (E.Z / 2) := by gcongr
    _ ≤ E.Z ^ 2 := by nlinarith

theorem admissible_top_of_admissible {m r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (hY : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top) :
    E.AdmissibleModulus m r E.top := by
  refine ⟨hY, ?_, Or.inr rfl⟩
  have hEstimateE := upsilon_le_one_add_two_scale E
  have hHundredLeZ := E.hundred_le
  have hZPos : (0 : ℝ) ≤ E.Z := by linarith
  have hc : r + 2 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have a2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have a3 : E.Z * 10000 ≤ E.Z ^ 3 := by nlinarith
    have hZCubeMulLe := mul_le_mul_of_nonneg_left a2 (pow_nonneg hZPos 3)
    have : ((r + 2 * E.υ : ℕ) : ℝ) ≤ E.Z ^ 5 := by
      push_cast
      nlinarith
    exact Nat.cast_le.1 (this.trans (Nat.le_ceil _))
  show E.P ^ r * E.Υ ^ 2 ≤ E.top
  unfold ZeroDensityData2.Υ ZeroDensityData2.top
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right E.p.1.P.prop.pos (by omega)

theorem reduce_replace_high_digits {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : SampleDomain → ResidueVector E.w.D E.top)
    (H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)) : E.upper_companion r (E.liftWithHigh r X H) = E.upper_companion r X := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ (le_ceil_pow_five_of_le_cube E hr)
  have e : ∀ n : ℕ, ((n % E.top : ℕ) : ZMod (E.P ^ r)) = (n : ZMod (E.P ^ r)) :=
    fun n => (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ hdvd)
  funext o j
  rw [reduce_apply_eq_cast E r (E.liftWithHigh r X H)]
  simp only [ZeroDensityData2.liftWithHigh]
  rw [ZMod.val_natCast, e, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

theorem nondegenerate_replace_high_digits {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : SampleDomain → ResidueVector E.w.D E.top)
    (H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)) (h : Uniform2 (fun o => (X o, H o))) : Uniform2 (E.liftWithHigh r X H) := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have htop := decomposition_eq E hr
  have hInputBound := nondegenerate_pair_reduce2 E hr X H h
  obtain ⟨hu, -⟩ := ZetaTheory.RealizationSystem.liftWithHigh (E.upper_companion r X) H hInputBound
  have key : ∀ (N : ℕ) [NeZero N], N = E.P ^ r * E.complementModulus r →
      Uniform2 (fun o (j : E.w.D) => ((((E.upper_companion r X o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    convert hu
  exact key E.top htop

end ZetaTheory.ZeroDensityData2.SliceDecomposition

end
