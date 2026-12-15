/- Reading edition
Constructs embeddings of both coordinate extensions into a product rank and compares
generated filtration subspaces through pullbacks along pairs of admissible paths.
-/

module

public import P.Auxiliary.C.CoordinateRankEmbeddings

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.ProductRank
open SubmoduleModel.Sub

variable {r₀ : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I I' : Finset BinaryIndex} (w : ProductExtension r₀ I I')
  {ι κ μ ι' κ' μ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ'] [Fintype μ']

theorem product_rank_multiplicative : IsKroneckerMultiplicative w.A.r w.B.r w.r := w.mul

theorem product_column_le_left {u : w.A.C} (hu : IsCoordinateColumn w.A u) (u' : w.B.C) : w.r.ColumnDominatedBy (u, u') (w.A.pc PartitionPath.topPath, u') := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [col_dominated_refl _, w.product_column_le_left x b u' hx hσ]

theorem product_column_le_right (u : w.A.C) {u' : w.B.C} (hu : IsCoordinateColumn w.B u') : w.r.ColumnDominatedBy (u, u') (u, w.B.pc PartitionPath.topPath) := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [col_dominated_refl _, w.product_column_le_right x b u hx hσ]

theorem product_row_le_left {τ : w.A.R} (hτ : IsCoordinateRow w.A τ) (τ' : w.B.R) : w.r.RowDominatedBy (τ, τ') (w.A.pr PartitionPath.topPath, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [row_dominated_refl _, w.product_row_le_left x b τ' hx hσ]

theorem product_row_le_right (τ : w.A.R) {τ' : w.B.R} (hτ : IsCoordinateRow w.B τ') : w.r.RowDominatedBy (τ, τ') (τ, w.B.pr PartitionPath.topPath) := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [row_dominated_refl _, w.product_row_le_right x b τ hx hσ]

theorem top_unit_rank_eq_one {I : Finset BinaryIndex} (F : CoordinateExtension r₀ I) :
    F.r.N (level2 0 fun _ => F.pr PartitionPath.topPath) (level2 0 fun _ => F.pc PartitionPath.topPath) (1 : Matrix Unit Unit ℚ) = 1 :=
  NNReal.eq (by simpa using rank_one_top_path_eq_card F Unit)

theorem left_coordinate_embedding : CoordinateRankEmbedding w.A w.r (fun u => (u, w.B.pc PartitionPath.topPath)) fun τ => (τ, w.B.pr PartitionPath.topPath) where
  stackedShiftMatrix := w.stackedShiftMatrix
  matrix_agree {ι κ} _ _ b a m := by
    have h := w.mul b a m (level2 0 fun _ : Unit => w.B.pr PartitionPath.topPath) (level2 0 fun _ : Unit => w.B.pc PartitionPath.topPath) 1
    rw [top_unit_rank_eq_one, mul_one,
      ← w.r.reindex3 _ _ _ (Equiv.prodUnique ι Unit).symm (Equiv.prodUnique κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, level2]
    · funext i; simp [Tag.map, Tag.mul, level2]
    · ext k i; simp
  parameter_column_below_top _ hu := product_column_le_left w hu _
  row_le_of_nonpos_score _ hτ := product_row_le_left w hτ _

theorem right_coordinate_embedding : CoordinateRankEmbedding w.B w.r (fun u => (w.A.pc PartitionPath.topPath, u)) fun τ => (w.A.pr PartitionPath.topPath, τ) where
  stackedShiftMatrix := w.stackedShiftMatrix
  matrix_agree {ι κ} _ _ b a m := by
    have h := w.mul (level2 0 fun _ : Unit => w.A.pr PartitionPath.topPath) (level2 0 fun _ : Unit => w.A.pc PartitionPath.topPath) 1 b a m
    rw [top_unit_rank_eq_one, one_mul,
      ← w.r.reindex3 _ _ _ (Equiv.uniqueProd ι Unit).symm (Equiv.uniqueProd κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, level2]
    · funext i; simp [Tag.map, Tag.mul, level2]
    · ext k i; simp
  parameter_column_below_top _ hu := product_column_le_right w _ hu
  row_le_of_nonpos_score _ hτ := product_row_le_right w _ hτ

variable {w} {ρ : RankRealization w.r}
  (W : UnitIntervalModel ρ (w.A.pc PartitionPath.topPath, w.B.pc PartitionPath.topPath) (w.A.pr PartitionPath.topPath, w.B.pr PartitionPath.topPath))
  {a : ι → w.A.C} {a' : ι' → w.B.C} {b : κ → w.A.R} {b' : κ' → w.B.R}
  (ha : ∀ i, IsCoordinateColumn w.A (a i)) (ha' : ∀ i, IsCoordinateColumn w.B (a' i)) (hb : ∀ k, IsCoordinateRow w.A (b k)) (hb' : ∀ k, IsCoordinateRow w.B (b' k))
  (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ)

include ha hb' in
theorem dim_column_sum_times_row_preimage : FiniteRankModel.size2 (M := W.N) ((span2 q fun i => commutant_bound_of_pow_sub W (a i, w.B.pc PartitionPath.topPath)).vectorTimesRow
      (importedIteratedJumpAckermannBound p' fun k => nsmul_eq_zero_of_mem_kernel W (w.A.pr PartitionPath.topPath, b' k))) =
    FiniteRankModel.size2 (M := W.N) (span2 q fun i => commutant_bound_of_pow_sub W (a i, w.B.pc PartitionPath.topPath)) *
      FiniteRankModel.size2 (M := W.N) (importedIteratedJumpAckermannBound p' fun k => nsmul_eq_zero_of_mem_kernel W (w.A.pr PartitionPath.topPath, b' k)) := by
  classical
  rw [(left_coordinate_embedding w).dim_sigma_col_read_eq_rank W ha, (right_coordinate_embedding w).dim_jump_row_read_eq_rank W hb', product_eq_left_inf_right, left_column_sum, right_row_preimage,
    dim_sigma_inf_jump_eq_rank (a := fun i : ι × μ' => (a i.1, w.B.pc PartitionPath.topPath))
      (b := fun k : μ × κ' => (w.A.pr PartitionPath.topPath, b' k.2)) (fun i => product_column_le_left w (ha i.1) _)
      (fun k => product_row_le_right w _ (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    IsKroneckerMultiplicative.level2 (product_rank_multiplicative w) (fun _ => w.A.pr PartitionPath.topPath) a q (fun _ => w.B.pr PartitionPath.topPath) (fun _ => w.B.pc PartitionPath.topPath) 1,
    IsKroneckerMultiplicative.level2 (product_rank_multiplicative w) (fun _ => w.A.pr PartitionPath.topPath) a q b' (fun _ => w.B.pc PartitionPath.topPath) p', rank_one_top_path_eq_card, mul_sub]

include hb ha' in
theorem dim_row_preimage_times_column_sum : FiniteRankModel.size2 (M := W.N) ((importedIteratedJumpAckermannBound p fun k => nsmul_eq_zero_of_mem_kernel W (b k, w.B.pr PartitionPath.topPath)).vectorTimesRow
      (span2 q' fun i => commutant_bound_of_pow_sub W (w.A.pc PartitionPath.topPath, a' i))) =
    FiniteRankModel.size2 (M := W.N) (importedIteratedJumpAckermannBound p fun k => nsmul_eq_zero_of_mem_kernel W (b k, w.B.pr PartitionPath.topPath)) *
      FiniteRankModel.size2 (M := W.N) (span2 q' fun i => commutant_bound_of_pow_sub W (w.A.pc PartitionPath.topPath, a' i)) := by
  classical
  rw [(left_coordinate_embedding w).dim_jump_row_read_eq_rank W hb, (right_coordinate_embedding w).dim_sigma_col_read_eq_rank W ha', product_eq_left_inf_right, left_row_preimage, right_column_sum, inf_comm,
    dim_sigma_inf_jump_eq_rank (a := fun i : μ × ι' => (w.A.pc PartitionPath.topPath, a' i.2))
      (b := fun k : κ × μ' => (b k.1, w.B.pr PartitionPath.topPath)) (fun i => product_column_le_right w _ (ha' i.2))
      (fun k => product_row_le_left w (hb k.1) _), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    IsKroneckerMultiplicative.level2 (product_rank_multiplicative w) (fun _ => w.A.pr PartitionPath.topPath) (fun _ => w.A.pc PartitionPath.topPath) 1
      (fun _ => w.B.pr PartitionPath.topPath) a' q',
    IsKroneckerMultiplicative.level2 (product_rank_multiplicative w) b (fun _ => w.A.pc PartitionPath.topPath) p (fun _ => w.B.pr PartitionPath.topPath) a' q', rank_one_top_path_eq_card, sub_mul]

include ha ha' in
theorem dim_column_sum_times_column_sum : FiniteRankModel.size2 (M := W.N) ((span2 q fun i => commutant_bound_of_pow_sub W (a i, w.B.pc PartitionPath.topPath)).vectorTimesRow
      (span2 q' fun i => commutant_bound_of_pow_sub W (w.A.pc PartitionPath.topPath, a' i))) =
    FiniteRankModel.size2 (M := W.N) (span2 q fun i => commutant_bound_of_pow_sub W (a i, w.B.pc PartitionPath.topPath)) *
      FiniteRankModel.size2 (M := W.N) (span2 q' fun i => commutant_bound_of_pow_sub W (w.A.pc PartitionPath.topPath, a' i)) := by
  classical
  rw [(left_coordinate_embedding w).dim_sigma_col_read_eq_rank W ha, (right_coordinate_embedding w).dim_sigma_col_read_eq_rank W ha', product_eq_left_inf_right, left_column_sum, right_column_sum]
  have h := FiniteRankModel.dim_sup_add_dim_inf (M := W.N)
    (span2 (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => commutant_bound_of_pow_sub W (a i.1, w.B.pc PartitionPath.topPath))
    (span2 ((1 : Matrix μ μ ℚ) ⊗ₖ q') fun i => commutant_bound_of_pow_sub W (w.A.pc PartitionPath.topPath, a' i.2))
  have e : (Sum.elim (fun i : ι × μ' => commutant_bound_of_pow_sub W (a i.1, w.B.pc PartitionPath.topPath))
      fun i : μ × ι' => commutant_bound_of_pow_sub W (w.A.pc PartitionPath.topPath, a' i.2)) =
      fun i => commutant_bound_of_pow_sub W (kronPaddingCols (w.A.pc PartitionPath.topPath) (w.B.pc PartitionPath.topPath) a a' μ μ' i) := by
    funext i; cases i <;> rfl
  rw [← span_fromCols, e, dim_sigma_col_read_eq_rank (by rintro (i | i); exacts [product_column_le_left w (ha i.1) _, product_column_le_right w _ (ha' i.2)]),
    kron_padded_col_rank_bound w.stackedShiftMatrix (product_rank_multiplicative w) (identity_columns_formula _ ha q) (identity_columns_formula _ ha' q') (rank_one_top_path_eq_card _ μ) (rank_one_top_path_eq_card _ μ')
      (fun i => product_column_le_left w (ha i)) fun u j => product_column_le_right w u (ha' j),
    dim_sigma_col_read_eq_rank (a := fun i : ι × μ' => (a i.1, w.B.pc PartitionPath.topPath)) fun i => product_column_le_left w (ha i.1) _,
    dim_sigma_col_read_eq_rank (a := fun i : μ × ι' => (w.A.pc PartitionPath.topPath, a' i.2)) fun i => product_column_le_right w _ (ha' i.2),
    IsKroneckerMultiplicative.level2 (product_rank_multiplicative w) (fun _ => w.A.pr PartitionPath.topPath) a q (fun _ => w.B.pr PartitionPath.topPath) (fun _ => w.B.pc PartitionPath.topPath) 1,
    IsKroneckerMultiplicative.level2 (product_rank_multiplicative w) (fun _ => w.A.pr PartitionPath.topPath) (fun _ => w.A.pc PartitionPath.topPath) 1
      (fun _ => w.B.pr PartitionPath.topPath) a' q',
    rank_one_top_path_eq_card, rank_one_top_path_eq_card] at h
  linarith

include hb hb' in
theorem dim_row_preimage_times_row_preimage : FiniteRankModel.size2 (M := W.N) ((importedIteratedJumpAckermannBound p fun k => nsmul_eq_zero_of_mem_kernel W (b k, w.B.pr PartitionPath.topPath)).vectorTimesRow
      (importedIteratedJumpAckermannBound p' fun k => nsmul_eq_zero_of_mem_kernel W (w.A.pr PartitionPath.topPath, b' k))) =
    FiniteRankModel.size2 (M := W.N) (importedIteratedJumpAckermannBound p fun k => nsmul_eq_zero_of_mem_kernel W (b k, w.B.pr PartitionPath.topPath)) *
      FiniteRankModel.size2 (M := W.N) (importedIteratedJumpAckermannBound p' fun k => nsmul_eq_zero_of_mem_kernel W (w.A.pr PartitionPath.topPath, b' k)) := by
  classical
  have e : (Sum.elim (fun k : κ × μ' => nsmul_eq_zero_of_mem_kernel W (b k.1, w.B.pr PartitionPath.topPath))
      fun k : μ × κ' => nsmul_eq_zero_of_mem_kernel W (w.A.pr PartitionPath.topPath, b' k.2)) =
      fun k => nsmul_eq_zero_of_mem_kernel W (kronPaddingCols (w.A.pr PartitionPath.topPath) (w.B.pr PartitionPath.topPath) b b' μ μ' k) := by
    funext k; cases k <;> rfl
  rw [(left_coordinate_embedding w).dim_jump_row_read_eq_rank W hb, (right_coordinate_embedding w).dim_jump_row_read_eq_rank W hb', product_eq_left_inf_right, left_row_preimage, right_row_preimage, ← cutOut_fromRows, e,
    dim_jump_row_read_eq_rank (by rintro (k | k); exacts [product_row_le_left w (hb k.1) _, product_row_le_right w _ (hb' k.2)]),
    kron_padded_row_rank_bound w.stackedShiftMatrix (product_rank_multiplicative w) (coordinate_rows_rank_bound _ hb p) (coordinate_rows_rank_bound _ hb' p') (rank_one_top_path_eq_card _ μ) (rank_one_top_path_eq_card _ μ')
      (fun k => product_row_le_left w (hb k)) fun τ k => product_row_le_right w τ (hb' k), ← Matrix.one_kronecker_one,
    IsKroneckerMultiplicative.level2 (product_rank_multiplicative w) (fun _ => w.A.pr PartitionPath.topPath) (fun _ => w.A.pc PartitionPath.topPath) 1 (fun _ => w.B.pr PartitionPath.topPath)
      (fun _ => w.B.pc PartitionPath.topPath) 1, rank_one_top_path_eq_card, rank_one_top_path_eq_card]
  ring

theorem dim_product_of_coordinate_families {U : ι → W.N.Sub Unit} {U' : ι' → W.N.Sub Unit}
    (hU : ∀ i, IsCoordinateSubspace (F := w.A) (fun u => (u, w.B.pc PartitionPath.topPath)) (fun τ => (τ, w.B.pr PartitionPath.topPath)) W (U i))
    (hU' : ∀ i, IsCoordinateSubspace (F := w.B) (fun u => (w.A.pc PartitionPath.topPath, u)) (fun τ => (w.A.pr PartitionPath.topPath, τ)) W (U' i))
    {S : W.N.Sub μ} {T : W.N.Sub μ'} (hS : (∃ q, S = span2 q U) ∨ ∃ p, S = importedIteratedJumpAckermannBound p U)
    (hT : (∃ q, T = span2 q U') ∨ ∃ p, T = importedIteratedJumpAckermannBound p U') : FiniteRankModel.size2 (M := W.N) (S.vectorTimesRow T) = FiniteRankModel.size2 S * FiniteRankModel.size2 T := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := exists_column_sum_representation hU q
    obtain ⟨a', q', ha', e'⟩ := exists_column_sum_representation hU' q'
    rw [e, e']; exact dim_column_sum_times_column_sum W ha ha' q q'
  · obtain ⟨a, q, ha, e⟩ := exists_column_sum_representation hU q
    obtain ⟨b', p', hb', e'⟩ := exists_row_preimage_representation hU' p'
    rw [e, e']; exact dim_column_sum_times_row_preimage W ha hb' q p'
  · obtain ⟨b, p, hb, e⟩ := exists_row_preimage_representation hU p
    obtain ⟨a', q', ha', e'⟩ := exists_column_sum_representation hU' q'
    rw [e, e']; exact dim_row_preimage_times_column_sum W ha' hb q' p
  · obtain ⟨b, p, hb, e⟩ := exists_row_preimage_representation hU p
    obtain ⟨b', p', hb', e'⟩ := exists_row_preimage_representation hU' p'
    rw [e, e']; exact dim_row_preimage_times_row_preimage W hb hb' p p'

def tagOrderMap {C C' : Type} (f : C → C') : Tag C →o Tag C' where
  toFun := Tag.map f
  monotone' _ _ h := ⟨congrArg f h.1, h.2⟩

def AdmissiblePathPair (I I' : Finset BinaryIndex) : Type := {p : PartitionPath BinaryIndex × PartitionPath BinaryIndex // IsAdmissible I p.1 ∧ IsAdmissible I' p.2}

def pathSumPullback (I I' : Finset BinaryIndex) (ρ₀ : RankRealization r₀) :=
  ρ₀.pull (tagOrderMap fun p : AdmissiblePathPair I I' => p.1.1.add p.1.2) (tagOrderMap fun p : AdmissiblePathPair I I' => p.1.1.add p.1.2)

def productCoordinatePullback (ρ : RankRealization w.r) :=
  ρ.pull (tagOrderMap fun p : AdmissiblePathPair I I' => (w.A.pc p.1.1, w.B.pc p.1.2))
    (tagOrderMap fun p : AdmissiblePathPair I I' => (w.A.pr p.1.1, w.B.pr p.1.2))

def AdmissiblePathPair.topPath (I I' : Finset BinaryIndex) : AdmissiblePathPair I I' := ⟨(PartitionPath.topPath, PartitionPath.topPath), adapted_chain_top_path I, adapted_chain_top_path I'⟩

theorem shared_interval_data_top_path (ρ₀ : RankRealization r₀) (ρ : RankRealization w.r) :
    SharedIntervalData (ρ := pathSumPullback I I' ρ₀) (ρ' := productCoordinatePullback ρ) ⟨AdmissiblePathPair.topPath I I', 0⟩ ⟨AdmissiblePathPair.topPath I I', 0⟩
      (ρ₀.U ⟨PartitionPath.topPath, 0⟩ ⊔ ρ₀.K ⟨PartitionPath.topPath, 0⟩) (ρ₀.K ⟨PartitionPath.topPath, 0⟩)
      (ρ.U ⟨(w.A.pc PartitionPath.topPath, w.B.pc PartitionPath.topPath), 0⟩ ⊔ ρ.K ⟨(w.A.pr PartitionPath.topPath, w.B.pr PartitionPath.topPath), 0⟩)
      (ρ.K ⟨(w.A.pr PartitionPath.topPath, w.B.pr PartitionPath.topPath), 0⟩) where
  hA := congrArg (fun x => ρ₀.U ⟨x, 0⟩ ⊔ ρ₀.K ⟨x, 0⟩) (add_zero2 PartitionPath.topPath).1.symm
  hB := congrArg (fun x => ρ₀.K ⟨x, 0⟩) (add_zero2 PartitionPath.topPath).1.symm
  hA' := rfl
  hB' := rfl
  hN b a m := w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m (fun k => (b k).c.2) fun i => (a i).c.2

variable {ρ₀ : RankRealization r₀} (m : StepRealization ρ₀)

theorem comparable_of_shift_decomposition {x : PartitionPath BinaryIndex} (hx : x.ImportedChain) (γ : ℝ → AdmissiblePathPair I I') (h₀ : γ 0 = AdmissiblePathPair.topPath I I')
    (hγ : ∀ y, (γ y).1.1.add (γ y).1.2 = shift3 x y) (b : ℝ) :
    MutuallyComparable (ρ := pathSumPullback I I' ρ₀) (ρ' := productCoordinatePullback ρ) ⟨AdmissiblePathPair.topPath I I', 0⟩ m.W W Unit ((m.F x).step b)
      (W.read Unit (ρ.cut2 ⟨(w.A.pr PartitionPath.topPath, w.B.pr PartitionPath.topPath), 0⟩
        (fun y => (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have L := shared_interval_data_top_path ρ₀ ρ
  rw [← h₀] at L
  have e : (pathSumPullback I I' ρ₀).cut2 ⟨γ 0, 0⟩ γ 0 b = cutSubspace ρ₀ x 0 b := by
    rw [cutSubspace, ← funext hγ, ← (add_zero2 PartitionPath.topPath).1, h₀]
    rfl
  have h := SharedIntervalData.cut2 (ρ := pathSumPullback I I' ρ₀) (ρ' := productCoordinatePullback ρ) (W := m.W) (W' := W) (γ := γ) L b
  rw [e, h₀] at h
  rw [m.step x hx]
  exact h

theorem exists_comparable_left_generated (h : PartitionFiltrationModel r₀) {S : m.W.N.Sub μ} (hS : BasicGenerated (supportedSteps PartitionPath.ImportedChain m.F I) μ S) :
    ∃ S' : W.N.Sub μ, MutuallyComparable (ρ := pathSumPullback I I' ρ₀) (ρ' := productCoordinatePullback ρ) ⟨AdmissiblePathPair.topPath I I', 0⟩ m.W W μ S S' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, IsCoordinateSubspace (F := w.A) (fun u => (u, w.B.pc PartitionPath.topPath)) (fun τ => (τ, w.B.pr PartitionPath.topPath)) W (U k)) ∧
        ((∃ q, S' = span2 q U) ∨ ∃ p, S' = importedIteratedJumpAckermannBound p U) := by
  refine SharedIntervalData.exists_generated_comparable (ρ := pathSumPullback I I' ρ₀) (ρ' := productCoordinatePullback ρ) (shared_interval_data_top_path ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : IsAdmissible I x := ⟨hx, hI⟩
  exact ⟨_, comparable_of_shift_decomposition W m hx (fun y => ⟨(shift3 x y, PartitionPath.topPath), hx'.shift3 y, adapted_chain_top_path I'⟩)
    (Subtype.ext (Prod.ext (ite_eq_left le_rfl) rfl)) (fun y => (add_zero2 _).1) b, (left_coordinate_embedding w).cut_is_coordinate_subspace W h hx' b⟩

theorem exists_comparable_right_generated (h : PartitionFiltrationModel r₀) {T : m.W.N.Sub μ} (hT : BasicGenerated (supportedSteps PartitionPath.ImportedChain m.F I') μ T) :
    ∃ T' : W.N.Sub μ, MutuallyComparable (ρ := pathSumPullback I I' ρ₀) (ρ' := productCoordinatePullback ρ) ⟨AdmissiblePathPair.topPath I I', 0⟩ m.W W μ T T' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, IsCoordinateSubspace (F := w.B) (fun u => (w.A.pc PartitionPath.topPath, u)) (fun τ => (w.A.pr PartitionPath.topPath, τ)) W (U k)) ∧
        ((∃ q, T' = span2 q U) ∨ ∃ p, T' = importedIteratedJumpAckermannBound p U) := by
  refine SharedIntervalData.exists_generated_comparable (ρ := pathSumPullback I I' ρ₀) (ρ' := productCoordinatePullback ρ) (shared_interval_data_top_path ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : IsAdmissible I' x := ⟨hx, hI⟩
  exact ⟨_, comparable_of_shift_decomposition W m hx (fun y => ⟨(PartitionPath.topPath, shift3 x y), adapted_chain_top_path I, hx'.shift3 y⟩)
    (Subtype.ext (Prod.ext rfl (ite_eq_left le_rfl))) (fun y => (add_zero2 _).2) b, (right_coordinate_embedding w).cut_is_coordinate_subspace W h hx' b⟩

end AuxiliaryTheory.PlanarValuation.ProductRank
