/- Reading edition
Defines product level limits for pairs of index sets, proves existence and reflection, and
compares added and product path pairings to identify the limit with a base relation,
yielding product extensions.
-/

module

public import P.Auxiliary.L.LevelLimitCoordinateExtensionPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionPathLevels

variable {F F' : Flat} {I I' : Finset BinaryIndex} {r : TaggedMatrixRank (LevelIndex I × LevelIndex I') (LevelIndex I × LevelIndex I')}

abbrev IsProductLevelLimit (F F' : Flat) (I I' : Finset BinaryIndex) (r : TaggedMatrixRank (LevelIndex I × LevelIndex I') (LevelIndex I × LevelIndex I')) :
    Prop :=
  ConvergesToForm F (levelUltrafilter : Filter (ℕ × TripleIndex)) 1 (fun c z => (reflectedLevelFamily F' I c.1 z).mul (reflectedLevelFamily F' I' c.2 z))
    (fun k z => (weightedColumnBlocks F I k.1 z).mul (weightedColumnBlocks F I' k.2 z)) r

theorem radius_tendsto_zero_mul {S C C' : Type} {𝒰 : Filter S} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)]
    [∀ σ, Fintype (ℬ σ)]
    {u : C → ∀ σ, Compatibility (𝒜 σ)} {u' : C' → ∀ σ, Compatibility (ℬ σ)} (h : VanishingRadius 𝒰 u) (h' : VanishingRadius 𝒰 u') :
    VanishingRadius 𝒰 fun (c : C × C') σ => (u c.1 σ).mul (u' c.2 σ) := fun c => by
  simpa only [Compatibility.radius_mul, max_self] using (h c.1).max (h' c.2)

theorem exists_eigen_product_level_limit (hm : IsVerticalReflection F F') (hF : F.PositivelyHomogeneous) (hF' : F'.PositivelyHomogeneous) (I I' : Finset BinaryIndex) :
    ∃ r, IsProductLevelLimit F F' I I' r ∧ r.IsEigen :=
  exists_eigen_rank_ultralimit F levelUltrafilter one_pos _ _ (radius_tendsto_zero_mul reflected_level_radius_tendsto_zero reflected_level_radius_tendsto_zero)
    (radius_tendsto_zero_mul level_family_radius_tendsto_zero level_family_radius_tendsto_zero) fun c k => by
      obtain ⟨B, hB⟩ := eventually_level_pair_bounded hm hF hF' c.1 k.1
      obtain ⟨B', hB'⟩ := eventually_level_pair_bounded hm hF hF' c.2 k.2
      refine ⟨B * B', (hB.and hB').mono fun z hz => ?_⟩
      rw [pair_ex_mul]
      exact mul_le_mul hz.1 hz.2 (WeightedTensor.ex_nonneg ..) ((WeightedTensor.ex_nonneg ..).trans hz.1)

theorem IsProductLevelLimit.reflect2 (hm : IsVerticalReflection F F') (h : IsProductLevelLimit F F' I I' r) :
    IsProductLevelLimit F' F I I' r.reflect2 := by
  intro ι κ _ _ b a m
  have h' := ConvergesToForm.reflect2 hm @h b a m
  simp only [reflect_mul2, reflect_reflected_level_family] at h'
  exact h'

theorem IsProductLevelLimit.product_row_le_left (hF : F.PositivelyHomogeneous) (h : IsProductLevelLimit F F' I I' r) {x : PartitionPath BinaryIndex} (hx : IsAdmissible I x)
    (hσ : 0 < quantileNorm I x) (b : ℝ) (k : LevelIndex I') :
    r.RowDominatedBy (parameterIndex I x b, k) (pathIndex I PartitionPath.zeroPath, k) :=
  ConvergesToForm.product_row_le_left F one_pos @h level_family_radius_tendsto_zero (.of_forall fun z => (level_top_eqv_identity z).2)
    (by rw [parameter_index_of_pos hx hσ]; exact eventually_parameter_value_nonpos hF _) k

theorem IsProductLevelLimit.product_row_le_right (hF : F.PositivelyHomogeneous) (h : IsProductLevelLimit F F' I I' r) {x : PartitionPath BinaryIndex} (hx : IsAdmissible I' x)
    (hσ : 0 < quantileNorm I' x) (b : ℝ) (k : LevelIndex I) :
    r.RowDominatedBy (k, parameterIndex I' x b) (k, pathIndex I' PartitionPath.zeroPath) :=
  ConvergesToForm.product_row_le_right F one_pos @h level_family_radius_tendsto_zero (.of_forall fun z => (level_top_eqv_identity z).2)
    (by rw [parameter_index_of_pos hx hσ]; exact eventually_parameter_value_nonpos hF _) k

section cover
variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)}
  {a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)}

def addedPathMatrixValue (F : Flat) (I I' : Finset BinaryIndex) (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex))
    (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (matrixPair 1 (fun k => (canonicalConfig (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
    (fun i => (canonicalConfig (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1

def productPathMatrixValue (F : Flat) (I I' : Finset BinaryIndex) (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex))
    (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (matrixPair 1 (fun k => ((canonicalConfig I j (b k).c.1).mul (canonicalConfig I' j (b k).c.2)).up (-(b k).h))
    (fun i => ((canonicalConfig I j (a i).c.1).mul (canonicalConfig I' j (a i).c.2)).up (a i).h) m).ex F 1

variable (m : Matrix κ ι ℚ) (hb : ∀ k, IsAdmissible I (b k).c.1 ∧ IsAdmissible I' (b k).c.2)
  (ha : ∀ i, IsAdmissible I (a i).c.1 ∧ IsAdmissible I' (a i).c.2)
include hb ha

theorem tendsto_added_path_matrix_value {r₀ : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h₀ : IsLimitRelation F r₀) :
    Tendsto (addedPathMatrixValue F I I' b a m) hyperUltrafilter
      (𝓝 (r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m)) := by
  exact h₀ (I ∪ I') (Tag.map (fun p : PartitionPath BinaryIndex × PartitionPath BinaryIndex => p.1.add p.2) ∘ b)
    (Tag.map (fun p : PartitionPath BinaryIndex × PartitionPath BinaryIndex => p.1.add p.2) ∘ a) m
    (fun k => (hb k).1.add (hb k).2) fun i => (ha i).1.add (ha i).2

theorem IsProductLevelLimit.tendsto_product_path_matrix_value (h : IsProductLevelLimit F F' I I' r) :
    Tendsto (fun z : ℕ × TripleIndex => productPathMatrixValue F I I' b a m z.2.2.2) levelUltrafilter
      (𝓝 (r.N (Tag.map (Prod.map (pathIndex I) (pathIndex I')) ∘ b)
        (Tag.map (Prod.map (pathIndex I) (pathIndex I')) ∘ a) m)) := by
  refine (h _ _ m).congr fun z => matrix_ex_eq_of_eqv one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, Prod.map, one_mul, level_family_path_index (hb k).1, level_family_path_index (hb k).2]
    exact eqv_refl _
  · simp only [Function.comp, Tag.map, Prod.map, one_mul]
    exact eqv_up (eqv_mul (reflected_path_index_eqv (ha i).1 z) (reflected_path_index_eqv (ha i).2 z)) _

theorem eventually_added_product_comparable (hd : Disjoint I I') {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    addedPathMatrixValue F I I' b a m j ≤ η * productPathMatrixValue F I I' b a m j ∧
      productPathMatrixValue F I I' b a m j ≤ η * addedPathMatrixValue F I I' b a m j :=
  eventual_disjoint_path_estimate F hd b a m hb ha hη

theorem IsProductLevelLimit.agree_on_supported_paths {r₀ : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : IsProductLevelLimit F F' I I' r)
    (h₀ : IsLimitRelation F r₀) (hd : Disjoint I I') :
    r.N (Tag.map (Prod.map (pathIndex I) (pathIndex I')) ∘ b) (Tag.map (Prod.map (pathIndex I) (pathIndex I')) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m := by
  have hX := h.tendsto_product_path_matrix_value m hb ha
  have hY := (tendsto_added_path_matrix_value m hb ha h₀).comp tendsto_level_last_hyperfilter
  have hEventuallyOfOneLtEta := fun {η : ℝ} (hη : 1 < η) =>
    tendsto_level_last_atTop.eventually (eventually_added_product_comparable (F := F) m hb ha hd hη)
  refine NNReal.eq (le_antisymm ?_ ?_) <;>
    refine (le_iff_forall_one_lt_le_mul₀ (NNReal.coe_nonneg _)).2 fun η hη => ?_ <;>
    rw [mul_comm]
  · exact le_of_tendsto_of_tendsto hX (hY.const_mul η) ((hEventuallyOfOneLtEta hη).mono fun _ h => h.2)
  · exact le_of_tendsto_of_tendsto hY (hX.const_mul η) ((hEventuallyOfOneLtEta hη).mono fun _ h => h.1)

end cover

theorem ComparisonData.nonempty_disjoint_index_witness {r₀ : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (S : ComparisonData F F' r₀)
    (hd : Disjoint I I') :
    Nonempty (ProductExtension r₀ I I') := by
  obtain ⟨r₁, h₁, s₁⟩ := exists_eigen_level_limit S.mirror S.of_le_const_level S.admissible4 I
  obtain ⟨r₂, h₂, s₂⟩ := exists_eigen_level_limit S.mirror S.of_le_const_level S.admissible4 I'
  obtain ⟨r, h, s⟩ := exists_eigen_product_level_limit S.mirror S.of_le_const_level S.admissible4 I I'
  have hEventuallyPairs : ∀ᶠ z in (levelUltrafilter : Filter (ℕ × TripleIndex)),
      Nonempty (CMFieldProperties2 I z.2.2.2) ∧ Nonempty (CMFieldProperties2 I' z.2.2.2) :=
    ((eventually_card_le_level_last I).and (eventually_card_le_level_last I')).mono fun _ h =>
      ⟨CMFieldProperties2.nonempty_of_card_le2 h.1, CMFieldProperties2.nonempty_of_card_le2 h.2⟩
  exact ⟨{
    A := S.descend_point_through_preimmersion h₁ s₁
    B := S.descend_point_through_preimmersion h₂ s₂
    r := r
    symmetry2 := s
    mul := ConvergesToForm.mul F one_pos @h₁ @h₂ @h reflected_level_radius_tendsto_zero level_family_radius_tendsto_zero reflected_level_radius_tendsto_zero
      level_family_radius_tendsto_zero hEventuallyPairs
    agree := fun b a m hb ha => IsProductLevelLimit.agree_on_supported_paths m hb ha @h S.isLimit2 hd
    product_column_le_left := fun x b u' hx hσ => OrderedMatrixRank.RowDominatedBy.column_le_of_reflected_row_le
      (IsProductLevelLimit.product_row_le_left S.admissible4 (IsProductLevelLimit.reflect2 S.mirror @h) hx hσ (-b) u')
    product_column_le_right := fun x b u hx hσ => OrderedMatrixRank.RowDominatedBy.column_le_of_reflected_row_le
      (IsProductLevelLimit.product_row_le_right S.admissible4 (IsProductLevelLimit.reflect2 S.mirror @h) hx hσ (-b) u)
    product_row_le_left := fun x b τ' hx hσ => IsProductLevelLimit.product_row_le_left S.of_le_const_level @h hx hσ b τ'
    product_row_le_right := fun x b τ hx hσ => IsProductLevelLimit.product_row_le_right S.of_le_const_level @h hx hσ b τ }⟩

end AuxiliaryTheory.PlanarValuation.PartitionPathLevels
