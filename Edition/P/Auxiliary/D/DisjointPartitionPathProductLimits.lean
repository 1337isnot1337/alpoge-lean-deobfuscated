/- Reading edition
Constructs product limits for two path families and proves agreement with path addition on
disjoint supports by comparing their approximating matrix values.
-/

module

public import P.Auxiliary.L.LevelLimitWitnessConstruction

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionPathLevels

variable {F F' : Flat} {I I' : Finset BinaryIndex} {r : TaggedMatrixRank (LevelIndex I × LevelIndex I') (LevelIndex I × LevelIndex I')}

abbrev IsProductLevelLimit (F F' : Flat) (I I' : Finset BinaryIndex) (r : TaggedMatrixRank (LevelIndex I × LevelIndex I') (LevelIndex I × LevelIndex I')) : Prop :=
  ConvergesToForm F (levelUltrafilter : Filter (ℕ × TripleIndex)) 1 (fun c z => (reflectedLevelFamily F' I c.1 z).mul (reflectedLevelFamily F' I' c.2 z))
    (fun k z => (weightedColumnBlocks F I k.1 z).mul (weightedColumnBlocks F I' k.2 z)) r

theorem radius_tendsto_zero_mul {S C C' : Type} {𝒰 : Filter S} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)]
    {u : C → ∀ σ, Compatibility (𝒜 σ)} {u' : C' → ∀ σ, Compatibility (ℬ σ)} (h : VanishingRadius 𝒰 u) (h' : VanishingRadius 𝒰 u') :
    VanishingRadius 𝒰 fun (c : C × C') σ => (u c.1 σ).mul (u' c.2 σ) := fun c => by
  simpa only [Compatibility.radius_mul, max_self] using (h c.1).max (h' c.2)

theorem exists_eigen_product_level_limit (hm : IsVerticalReflection F F') (hF : F.PositivelyHomogeneous) (hF' : F'.PositivelyHomogeneous) (I I' : Finset BinaryIndex) :
    ∃ r, IsProductLevelLimit F F' I I' r ∧ r.IsEigen := by
  refine exists_eigen_rank_ultralimit F levelUltrafilter one_pos _ _ (radius_tendsto_zero_mul reflected_level_radius_tendsto_zero reflected_level_radius_tendsto_zero)
    (radius_tendsto_zero_mul level_family_radius_tendsto_zero level_family_radius_tendsto_zero) fun c k => ?_
  obtain ⟨B, hB⟩ := eventually_level_pair_bounded hm hF hF' c.1 k.1
  obtain ⟨B', hB'⟩ := eventually_level_pair_bounded hm hF hF' c.2 k.2
  refine ⟨B * B', ?_⟩
  filter_upwards [hB, hB'] with z hB hB'
  rw [pair_ex_mul]
  exact mul_le_mul hB hB' (WeightedTensor.ex_nonneg F 1 _) ((WeightedTensor.ex_nonneg F 1 _).trans hB)

theorem IsProductLevelLimit.reflect2 (hm : IsVerticalReflection F F') (h : IsProductLevelLimit F F' I I' r) : IsProductLevelLimit F' F I I' r.reflect2 := by
  have h' : ConvergesToForm F' (levelUltrafilter : Filter (ℕ × TripleIndex)) 1 (fun k z => ((weightedColumnBlocks F I k.1 z).mul (weightedColumnBlocks F I' k.2 z)).reflect2)
      (fun c z => ((reflectedLevelFamily F' I c.1 z).mul (reflectedLevelFamily F' I' c.2 z)).reflect2) r.reflect2 := ConvergesToForm.reflect2 hm @h
  simp only [reflect_mul2, reflect_reflected_level_family] at h'
  exact @h'

theorem IsProductLevelLimit.product_row_le_left (hF : F.PositivelyHomogeneous) (h : IsProductLevelLimit F F' I I' r) {x : PartitionPath BinaryIndex} (hx : IsAdmissible I x)
    (hσ : 0 < quantileNorm I x) (b : ℝ) (k : LevelIndex I') : r.RowDominatedBy (parameterIndex I x b, k) (pathIndex I PartitionPath.topPath, k) := by
  rw [parameter_index_of_pos hx hσ]
  exact ConvergesToForm.product_row_le_left F one_pos @h level_family_radius_tendsto_zero (Eventually.of_forall fun z => (level_top_eqv_identity z).2) (eventually_parameter_value_nonpos hF _) k

theorem IsProductLevelLimit.product_row_le_right (hF : F.PositivelyHomogeneous) (h : IsProductLevelLimit F F' I I' r) {x : PartitionPath BinaryIndex} (hx : IsAdmissible I' x)
    (hσ : 0 < quantileNorm I' x) (b : ℝ) (k : LevelIndex I) : r.RowDominatedBy (k, parameterIndex I' x b) (k, pathIndex I' PartitionPath.topPath) := by
  rw [parameter_index_of_pos hx hσ]
  exact ConvergesToForm.product_row_le_right F one_pos @h level_family_radius_tendsto_zero (Eventually.of_forall fun z => (level_top_eqv_identity z).2) (eventually_parameter_value_nonpos hF _) k

theorem limits_eq_of_eventual_ratio_bounds {S : Type} {𝒰 : Filter S} [𝒰.NeBot] {P Q : S → ℝ} {p q : ℝ} (hP : Tendsto P 𝒰 (𝓝 p))
    (hQ : Tendsto Q 𝒰 (𝓝 q)) (h : ∀ η > (1 : ℝ), ∀ᶠ σ in 𝒰, P σ ≤ η * Q σ ∧ Q σ ≤ η * P σ) : p = q := by
  have key : ∀ {p q : ℝ}, (∀ η > (1 : ℝ), p ≤ η * q) → p ≤ q := fun {p q} hpq => by
    have hlim : Tendsto (fun η : ℝ => η * q) (𝓝[>] 1) (𝓝 (1 * q)) :=
      (tendsto_id.mul_const q).mono_left nhdsWithin_le_nhds
    rw [one_mul] at hlim
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hpq)
  exact le_antisymm
    (key fun η hη => le_of_tendsto_of_tendsto hP (hQ.const_mul η) ((h η hη).mono fun _ h => h.1))
    (key fun η hη => le_of_tendsto_of_tendsto hQ (hP.const_mul η) ((h η hη).mono fun _ h => h.2))

section cover
variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)}
  {a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)}

def addedPathMatrixValue (F : Flat) (I I' : Finset BinaryIndex) (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (matrixPair 1 (fun k => (canonicalConfig (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
    (fun i => (canonicalConfig (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1

def productPathMatrixValue (F : Flat) (I I' : Finset BinaryIndex) (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (matrixPair 1 (fun k => ((canonicalConfig I j (b k).c.1).mul (canonicalConfig I' j (b k).c.2)).up (-(b k).h))
    (fun i => ((canonicalConfig I j (a i).c.1).mul (canonicalConfig I' j (a i).c.2)).up (a i).h) m).ex F 1

variable (m : Matrix κ ι ℚ) (hb : ∀ k, IsAdmissible I (b k).c.1 ∧ IsAdmissible I' (b k).c.2)
  (ha : ∀ i, IsAdmissible I (a i).c.1 ∧ IsAdmissible I' (a i).c.2)
include hb ha

theorem tendsto_added_path_matrix_value {r₀ : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h₀ : IsLimitRelation F r₀) : Tendsto (addedPathMatrixValue F I I' b a m) hyperUltrafilter
    (𝓝 (r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m)) := by
  have h := h₀ (I ∪ I') (Tag.map (fun p : PartitionPath BinaryIndex × PartitionPath BinaryIndex => p.1.add p.2) ∘ b)
    (Tag.map (fun p : PartitionPath BinaryIndex × PartitionPath BinaryIndex => p.1.add p.2) ∘ a) m
    (fun k => (hb k).1.add (hb k).2) fun i => (ha i).1.add (ha i).2
  exact h.congr fun _ => rfl

theorem IsProductLevelLimit.tendsto_product_path_matrix_value (h : IsProductLevelLimit F F' I I' r) :
    Tendsto (fun z : ℕ × TripleIndex => productPathMatrixValue F I I' b a m z.2.2.2) levelUltrafilter
      (𝓝 (r.N (Tag.map (Prod.map (pathIndex I) (pathIndex I')) ∘ b) (Tag.map (Prod.map (pathIndex I) (pathIndex I')) ∘ a) m)) := by
  refine (h _ _ m).congr fun z => matrix_ex_eq_of_eqv one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, Prod.map, level_family_path_index (hb k).1, level_family_path_index (hb k).2, one_mul]
    exact eqv_refl _
  · simp only [Function.comp, Tag.map, Prod.map, one_mul]
    exact eqv_up (eqv_mul (reflected_path_index_eqv (ha i).1 z) (reflected_path_index_eqv (ha i).2 z)) _

theorem eventually_added_product_comparable (hd : Disjoint I I') {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    addedPathMatrixValue F I I' b a m j ≤ η * productPathMatrixValue F I I' b a m j ∧ productPathMatrixValue F I I' b a m j ≤ η * addedPathMatrixValue F I I' b a m j :=
  eventual_disjoint_path_estimate F hd b a m hb ha hη

theorem IsProductLevelLimit.agree_on_supported_paths {r₀ : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : IsProductLevelLimit F F' I I' r) (h₀ : IsLimitRelation F r₀)
    (hd : Disjoint I I') :
    r.N (Tag.map (Prod.map (pathIndex I) (pathIndex I')) ∘ b) (Tag.map (Prod.map (pathIndex I) (pathIndex I')) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m := by
  have hP := (tendsto_added_path_matrix_value m hb ha h₀).comp tendsto_level_last_hyperfilter
  have hQ := IsProductLevelLimit.tendsto_product_path_matrix_value m hb ha @h
  refine NNReal.coe_injective (limits_eq_of_eventual_ratio_bounds hP hQ fun η hη => ?_).symm
  filter_upwards [tendsto_level_last_atTop.eventually (eventually_added_product_comparable (F := F) m hb ha hd hη)] with z hz
  rwa [Function.comp_apply]

end cover

theorem eventually_nonempty_both_word_types (I I' : Finset BinaryIndex) :
    ∀ᶠ z in (levelUltrafilter : Filter (ℕ × TripleIndex)), Nonempty (CMFieldProperties2 I z.2.2.2) ∧ Nonempty (CMFieldProperties2 I' z.2.2.2) :=
  ((eventually_card_le_level_last I).mono fun _ => CMFieldProperties2.nonempty_of_card_le2).and ((eventually_card_le_level_last I').mono fun _ => CMFieldProperties2.nonempty_of_card_le2)

theorem ComparisonData.nonempty_disjoint_index_witness {r₀ : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (S : ComparisonData F F' r₀) (hd : Disjoint I I') :
    Nonempty (ProductExtension r₀ I I') := by
  obtain ⟨limitA, hA, hsA⟩ := exists_eigen_level_limit S.mirror S.of_le_const_level S.hHomogeneous2 I
  obtain ⟨limitB, hB, hsB⟩ := exists_eigen_level_limit S.mirror S.of_le_const_level S.hHomogeneous2 I'
  obtain ⟨r, h, hs⟩ := exists_eigen_product_level_limit S.mirror S.of_le_const_level S.hHomogeneous2 I I'
  have h' : IsProductLevelLimit F' F I I' r.reflect2 := IsProductLevelLimit.reflect2 S.mirror @h
  exact ⟨{
    A := S.descend_point_through_preimmersion @hA hsA
    B := S.descend_point_through_preimmersion @hB hsB
    r := r
    stackedShiftMatrix := hs
    mul := ConvergesToForm.mul F one_pos @hA @hB @h reflected_level_radius_tendsto_zero level_family_radius_tendsto_zero reflected_level_radius_tendsto_zero level_family_radius_tendsto_zero
      (eventually_nonempty_both_word_types I I')
    agree := fun _ _ m hb ha => IsProductLevelLimit.agree_on_supported_paths m hb ha @h S.hRegular4 hd
    product_column_le_left := fun _ b u hx hσ => OrderedMatrixRank.RowDominatedBy.column_le_of_reflected_row_le (IsProductLevelLimit.product_row_le_left S.hHomogeneous2 @h' hx hσ (-b) u)
    product_column_le_right := fun _ b u hx hσ => OrderedMatrixRank.RowDominatedBy.column_le_of_reflected_row_le (IsProductLevelLimit.product_row_le_right S.hHomogeneous2 @h' hx hσ (-b) u)
    product_row_le_left := fun _ b τ hx hσ => IsProductLevelLimit.product_row_le_left S.of_le_const_level @h hx hσ b τ
    product_row_le_right := fun _ b τ hx hσ => IsProductLevelLimit.product_row_le_right S.of_le_const_level @h hx hσ b τ }⟩

end AuxiliaryTheory.PlanarValuation.PartitionPathLevels
