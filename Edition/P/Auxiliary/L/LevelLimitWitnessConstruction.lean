/- Reading edition
Given ComparisonData, IsLevelLimit and exponential tag scaling, builds CoordinateExtension
r₀ I by proving agreement on admissible paths, both cut laws and identity padding formulas.
-/

module

public import P.Auxiliary.A.AugmentedMatrixDefectScaling
public import P.Auxiliary.P.PartitionPathLevelUltralimits
public import P.Auxiliary.S.ScaledPartitionPathLimitFormulas

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionPathLevels

variable {F F' : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {r : TaggedMatrixRank (LevelIndex I) (LevelIndex I)}

theorem IsLevelLimit.agree_on_supported_paths {r₀ : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : IsLevelLimit F F' I r) (h₀ : IsLimitRelation F r₀)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, IsAdmissible I (b k).c) (ha : ∀ i, IsAdmissible I (a i).c) :
    r.N (Tag.map (pathIndex I) ∘ b) (Tag.map (pathIndex I) ∘ a) m = r₀.N b a m := by
  refine NNReal.coe_injective (tendsto_nhds_unique (h _ _ m) (((h₀ I b a m hb ha).comp tendsto_level_last_hyperfilter).congr
    fun z => matrix_ex_eq_of_eqv one_pos (fun k => ?_) (fun i => ?_) m))
  · simp only [Function.comp, Tag.map, level_family_path_index (hb k), one_mul]
    exact eqv_refl _
  · simp only [Function.comp, Tag.map, one_mul]
    exact eqv_up (eqv_symm (reflected_path_index_eqv (ha i) z)) _

theorem IsLevelLimit.row_le_of_nonpos_score (hF : F.PositivelyHomogeneous) (h : IsLevelLimit F F' I r) (p : PositivePathParameter I) :
    r.RowDominatedBy (.inr p) (pathIndex I PartitionPath.zeroPath) :=
  ConvergesToForm.row_le_of_nonpos_score F one_pos @h level_family_radius_tendsto_zero (Eventually.of_forall fun z => (level_top_eqv_identity z).2) (eventually_parameter_value_nonpos hF p)

theorem IsLevelLimit.parameter_column_below_top (hm : IsVerticalReflection F F') (hF' : F'.PositivelyHomogeneous) (h : IsLevelLimit F F' I r) (p : PositivePathParameter I) :
    r.ColumnDominatedBy (.inr p) (pathIndex I PartitionPath.zeroPath) :=
  OrderedMatrixRank.RowDominatedBy.column_le_of_reflected_row_le (IsLevelLimit.row_le_of_nonpos_score hF' (IsLevelLimit.reflect2 hm @h) p)

theorem IsLevelLimit.tendsto_parameter_path_pair (h : IsLevelLimit F F' I r) (p : PositivePathParameter I) (hx : IsAdmissible I x) :
    Tendsto (fun z : ℕ × TripleIndex => (pair2 1 (levelConfigFamily F I (.inr p) z) (canonicalConfig I z.2.2.2 x)).ex F 1) levelUltrafilter
      (𝓝 (r.one2 ⟨.inr p, 0⟩ ⟨pathIndex I x, 0⟩)) :=
  (ConvergesToForm.one2 F @h _ _).congr fun z => pair_ex_eq_of_eqv one_pos (eqv_refl _) (reflected_path_index_eqv hx z)

theorem eventually_lt_rpow_one_add_recip {ϑ p : ℝ} (hp : p < ϑ) : ∀ᶠ n : ℕ in atTop, p < ϑ ^ (1 + (1 / (n + 1) : ℝ)) := by
  have hOneAddInvTendsto : Tendsto (fun n : ℕ => 1 + (1 / (n + 1) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  have hlim := (tendsto_const_nhds (x := ϑ)).rpow hOneAddInvTendsto (Or.inr one_pos)
  rw [Real.rpow_one] at hlim
  exact hlim.eventually_const_lt hp

theorem IsLevelLimit.target (hF : F.PositivelyHomogeneous) (h : IsLevelLimit F F' I r) (hx : IsAdmissible I x) (hσ : 0 < quantileNorm I x)
    (hWitness : GaussianMomentLimits F I x) (b : ℝ) :
    UpperCut r (pathIndex I PartitionPath.zeroPath) (fun y => pathIndex I (scaleOrTop x y)) (quantileNorm I x) b (parameterIndex I x b) := by
  rw [parameter_index_of_pos hx hσ]
  refine ⟨IsLevelLimit.row_le_of_nonpos_score hF @h _, fun y hy => le_of_forall_gt_imp_ge_of_dense fun p hp => ?_,
    le_of_forall_lt_imp_le_of_dense fun p hp => ?_⟩
  · exact le_of_tendsto (IsLevelLimit.tendsto_parameter_path_pair @h _ (hx.scaleOrTop y)) (eventually_level_of_iterated fun m =>
      Eventually.of_forall fun n => eventually_threshold_pair_ex_le hF hx hσ hWitness (one_div_succ_mem_Ioc n).1 (one_div_succ_mem_Ioc m) hy hp)
  · rw [scaled_path_zero]
    refine ge_of_tendsto (IsLevelLimit.tendsto_parameter_path_pair @h _ (admissible_zeroPath I)) (eventually_level_of_iterated fun m =>
      (eventually_lt_rpow_one_add_recip hp).mono fun n hn => ?_)
    filter_upwards [eventually_gaussian_lower_bound hF hx hσ hWitness (one_div_succ_mem_Ioc n).1 (one_div_succ_mem_Ioc m) hn] with Ξ hEvLower
    filter_upwards [hEvLower] with j hj
    exact hj.trans_eq (pair_ex_eq_of_eqv one_pos (eqv_refl _) (eqv_symm zero_path_approximation_trivial))

theorem source_of_reflected_target {C R : Type} {r : TaggedMatrixRank C R} {c₀ u : C} {pr : ℝ → R} {σ b : ℝ} (hσ : 0 < σ)
    (h : UpperCut r.reflect2 c₀ pr σ (-b) u) : LowerCut r c₀ pr σ b u where
  below := OrderedMatrixRank.RowDominatedBy.column_le_of_reflected_row_le h.below
  kill y hy := by simpa only [reflected_one_zero_tags, mul_neg] using h.kill y hy
  mass := (tail_le_one_sub_tail_neg hσ b).trans (h.mass.trans_eq (reflected_one_zero_tags r _ _))

def optionalReflectedFamily (F : Flat) (I : Finset BinaryIndex) : Option (PositivePathParameter I) → ∀ σ : TripleIndex, WeightedTensorFamily (BalancedWord I σ.2.2)
  | none, _ => WeightedTensorFamily.basis2 _
  | some p, σ => (parameterFamily F I p σ).reflect2

def optionalLevelIndex (I : Finset BinaryIndex) (o : Option (PositivePathParameter I)) : LevelIndex I := o.elim (pathIndex I PartitionPath.zeroPath) .inr

theorem eventually_nonempty_balanced_words (I : Finset BinaryIndex) : ∀ᶠ σ in (tripleUltrafilter : Filter TripleIndex), Nonempty (BalancedWord I σ.2.2) :=
  (tendsto_triple_last_atTop.eventually (eventually_ge_atTop #I)).mono fun _ => BalancedWord.nonempty_of_card_le2

theorem optional_family_radius_bounded : BoundedSupport (tripleUltrafilter : Filter TripleIndex) (optionalReflectedFamily F I)
  | none => ⟨0, Eventually.of_forall fun _ => by simp [optionalReflectedFamily, WeightedTensorFamily.radius2, WeightedTensorFamily.basis2]⟩
  | some p => by simpa only [optionalReflectedFamily, WeightedTensorFamily.radius_reflect] using parameter_family_radius_bounded p

theorem optional_family_pair_control (hm : IsVerticalReflection F F') (hF' : F'.PositivelyHomogeneous) :
    BoundedPairing F (tripleUltrafilter : Filter TripleIndex) (optionalReflectedFamily F' I) fun (_ : Unit) σ => WeightedTensorFamily.basis2 (BalancedWord I σ.2.2) := by
  refine fun c _ => ⟨1, fun η hη => ?_⟩
  filter_upwards [tendsto_triple_last_atTop.eventually (eventually_ge_atTop #I)] with σ hσ
  have := BalancedWord.nonempty_of_card_le2 hσ
  rcases c with _ | p
  · exact (pair_ex_eq_of_eqv one_pos (WeightedTensorFamily.identity_scale_eqv_identity η) (WeightedTensorFamily.identity_scale_eqv_identity η)).trans_le (ex_identity_pair_eq_one F zero_le_one 1).le
  · rw [optionalReflectedFamily, ← reflect_scale, pair_ex_swap_of_mirror hm]
    refine (pair_ex_le_identity_of_nonpos one_pos (scaled_threshold_score_zero_of_card hF' hη.1.le _ hσ).le _).trans ?_
    exact (pair_ex_eq_of_eqv one_pos (eqv_refl _) (reflect_eqv_identity (WeightedTensorFamily.identity_scale_eqv_identity η))).trans_le
      (ex_identity_pair_eq_one F' zero_le_one 1).le

theorem reflected_optional_index_eqv (c : Option (PositivePathParameter I)) (z : ℕ × TripleIndex) :
    (reflectedLevelFamily F I (optionalLevelIndex I c) z).Eqv (scaledSeq (optionalReflectedFamily F I) c z) := by
  rcases c with _ | p
  · exact eqv_trans (reflected_level_top_eqv_identity z) (eqv_symm (WeightedTensorFamily.identity_scale_eqv_identity _))
  · rw [scaledSeq, optionalReflectedFamily, ← reflect_scale]
    exact eqv_refl _

theorem IsLevelLimit.identity_columns_formula (hm : IsVerticalReflection F F') (hF : F.PositivelyHomogeneous) (hF' : F'.PositivelyHomogeneous) (h : IsLevelLimit F F' I r)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → LevelIndex I) (v : Matrix ρ ι ℚ) {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i, ∃ o, optionalLevelIndex I o = a i) :
    (r.N (fun _ : ρ => ⟨pathIndex I PartitionPath.zeroPath, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨pathIndex I PartitionPath.zeroPath, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨pathIndex I PartitionPath.zeroPath, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  choose o ho using ha
  obtain rfl : a = fun i => optionalLevelIndex I (o i) := funext fun i => (ho i).symm
  set r' : TaggedMatrixRank (Option (PositivePathParameter I)) Unit :=
    r.pull (Tag.mapOrderHom (optionalLevelIndex I)) (Tag.mapOrderHom fun _ => pathIndex I PartitionPath.zeroPath) with hr'
  have hrk : ConvergesToForm F (A := fun z : ℕ × TripleIndex => BalancedWord I z.2.2.2) levelUltrafilter 1 (scaledSeq (optionalReflectedFamily F' I))
      (fun _ _ => WeightedTensorFamily.basis2 _) r' :=
    ConvergesToForm.congr F one_pos (ConvergesToForm.pull F @h (optionalLevelIndex I) fun _ : Unit => pathIndex I PartitionPath.zeroPath)
      (fun c => Eventually.of_forall (reflected_optional_index_eqv c)) fun _ => Eventually.of_forall level_top_eqv_identity
  have hbelow : ∀ c, r'.ColumnDominatedBy c none := by
    rintro (_ | p) ι κ _ _ b a m t
    · exact le_rfl
    · have e : ∀ c, Tag.mapOrderHom (optionalLevelIndex I) ∘ (fun o : Option ι => o.elim ⟨c, t⟩ a) =
          fun o => o.elim ⟨optionalLevelIndex I c, t⟩ (Tag.map (optionalLevelIndex I) ∘ a) := fun c => funext fun o => by cases o <;> rfl
      simp only [hr', OrderedMatrixRank.pull, e]
      exact IsLevelLimit.parameter_column_below_top hm hF' @h p _ _ m t
  have hpure := norm_fromCols_one_eq_of_pairing_limit hF (eventually_nonempty_balanced_words I) optional_family_radius_bounded (optional_family_pair_control hm hF') (c₀ := none)
    (Eventually.of_forall fun _ => eqv_refl _) @hrk hbelow o v hc
  simp only [hr', OrderedMatrixRank.pull, Sum.comp_elim] at hpure
  exact hpure

theorem identity_rows_of_reflected_columns {C R κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] {r : TaggedMatrixRank C R} {c₀ : C} {r₀ : R}
    {b : κ → R} {v : Matrix κ ρ ℚ} {c : ℝ}
    (h : (r.reflect2.N (fun _ : ρ => ⟨c₀, 0⟩) (Sum.elim (fun k => ⟨b k, c⟩) fun _ : ρ => ⟨r₀, 0⟩)
        (Matrix.fromCols v.transpose 1) : ℝ) =
      (Real.exp c - 1) * r.reflect2.N (fun _ : ρ => ⟨c₀, 0⟩) (fun k => ⟨b k, 0⟩) v.transpose + Fintype.card ρ) :
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨r₀, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨c₀, 0⟩) v + Fintype.card ρ := by
  rw [r.dual_rank_apply, r.dual_rank_apply, Sum.comp_elim, Matrix.transpose_fromCols, Matrix.transpose_transpose,
    Matrix.transpose_one] at h
  simpa only [Function.comp_def, Tag.neg2, neg_zero] using h

theorem exists_optional_level_index {c : LevelIndex I} {g : ℝ → ℝ}
    (h : c = pathIndex I PartitionPath.zeroPath ∨ ∃ x b, IsAdmissible I x ∧ 0 < quantileNorm I x ∧ c = parameterIndex I x (g b)) : ∃ o, optionalLevelIndex I o = c := by
  rcases h with rfl | ⟨x, b, hx, hσ, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨(x, g b), hx, hσ⟩, (parameter_index_of_pos hx hσ _).symm⟩

structure ComparisonData (F F' : Flat) (r₀ : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)) : Prop where
  mirror : IsVerticalReflection F F'
  posHomog : F.PositivelyHomogeneous
  posHomogMirror : F'.PositivelyHomogeneous
  limitRelation : IsLimitRelation F r₀
  filtrationModel : PartitionFiltrationModel r₀

variable {r₀ : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (S : ComparisonData F F' r₀) (h : IsLevelLimit F F' I r)
include S h

theorem ComparisonData.lowerCut (x : PartitionPath BinaryIndex) (b : ℝ) (hx : IsAdmissible I x) (hσ : 0 < quantileNorm I x) :
    LowerCut r (pathIndex I PartitionPath.zeroPath) (fun y => pathIndex I (scaleOrTop x y)) (quantileNorm I x) b (parameterIndex I x (-b)) :=
  source_of_reflected_target hσ (IsLevelLimit.target S.posHomogMirror (IsLevelLimit.reflect2 S.mirror @h) hx hσ
    (mirror_path_limits S.mirror S.limitRelation S.filtrationModel hx) (-b))

theorem ComparisonData.target (x : PartitionPath BinaryIndex) (b : ℝ) (hx : IsAdmissible I x) (hσ : 0 < quantileNorm I x) :
    UpperCut r (pathIndex I PartitionPath.zeroPath) (fun y => pathIndex I (scaleOrTop x y)) (quantileNorm I x) b (parameterIndex I x b) :=
  IsLevelLimit.target S.posHomog @h hx hσ (path_limits_of_matrix_laws S.limitRelation S.filtrationModel hx) b

omit S h in
def ComparisonData.toCoordinateExtension (S : ComparisonData F F' r₀) (h : IsLevelLimit F F' I r) (hs : r.IsTagHomogeneous) : CoordinateExtension r₀ I where
  C := LevelIndex I
  R := LevelIndex I
  r := r
  pc := pathIndex I
  pr := pathIndex I
  lowerCutCol x b := parameterIndex I x (-b)
  sτ := parameterIndex I
  tagHomogeneous := hs
  agree := IsLevelLimit.agree_on_supported_paths @h S.limitRelation
  source := S.lowerCut @h
  target := S.target @h
  identity_columns_formula a v _ hc ha := IsLevelLimit.identity_columns_formula S.mirror S.posHomog S.posHomogMirror @h a v hc fun i => exists_optional_level_index (ha i)
  identity_rows_formula b v _ hc hb := identity_rows_of_reflected_columns (IsLevelLimit.identity_columns_formula S.mirror.symm S.posHomogMirror S.posHomog (IsLevelLimit.reflect2 S.mirror @h)
    b v.transpose hc fun k => exists_optional_level_index (g := id) (hb k))

end AuxiliaryTheory.PlanarValuation.PartitionPathLevels
