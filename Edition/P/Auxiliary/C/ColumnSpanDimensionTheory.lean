/- Reading edition
Develops the column span of integer matrices acting on subobjects, proving monotonicity,
behaviour under products and block matrices, dimension additivity for block diagonal
matrices, and difference bounds by summed relative dimensions.
-/

module
public import P.Auxiliary.N.NormalizedStepDimensionIntegral
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2
public import P.Auxiliary.F.FiltrationSupportAndDensity

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.ColumnSpan
open SubmoduleModel.Sub FiniteRankModel
universe u

variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem dim_nonneg (A : M.Sub ρ) : 0 ≤ size2 A := ENNReal.toReal_nonneg
theorem dim_mono {A B : M.Sub ρ} (h : A ≤ B) : size2 A ≤ size2 B := ValuedLattice.val_mono h

theorem rel_map_le (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    ValuedLattice.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ ValuedLattice.rel A B := by
  rw [← FiniteRankModel.rel_toReal, ← FiniteRankModel.rel_toReal]
  exact ENNReal.toReal_mono (FiniteRankModel.rel_ne_top _ _) (M.rel_map_le t A B)

theorem dim_map_sub_dim_map_le (t : Matrix ρ' ρ K) {A B : M.Sub ρ} (h : B ≤ A) :
    size2 (M := M) (A.map t) - size2 (M := M) (B.map t) ≤ size2 A - size2 B := by
  have e := rel_map_le (M := M) t A B
  simp only [ValuedLattice.rel, FiniteRankModel.val_eq_dim, inf_eq_right.2 h, inf_eq_right.2 (SubmoduleModel.Sub.map_mono2 t h)] at e
  exact e

theorem dim_map_le (t : Matrix ρ' ρ K) (A : M.Sub ρ) : size2 (M := M) (A.map t) ≤ size2 A := FiniteRankModel.dim_map_le t A

theorem dim_map_eq_of_left_inv [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    size2 (M := M) (A.map t) = size2 A := by
  rw [FiniteRankModel.dim_eq_map_add_ker t A, SubmoduleModel.Sub.comap_bot_of_leftInverse h, inf_bot_eq, FiniteRankModel.dim_bot, add_zero]

section
omit [Fintype κ] [Fintype κ']
theorem mapVector_le_columnSpan2 (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    mapVector (fun j => (v j i : K)) (U i) ≤ columnSpan v U :=
  le_iSup (fun i => SubmoduleModel.Sub.mapVector (fun j => (v j i : K)) (U i)) i

theorem columnSpan_le {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, mapVector (fun j => (v j i : K)) (U i) ≤ S) : columnSpan v U ≤ S := iSup_le h

theorem columnSpan_mono (v : Matrix ρ κ ℤ) : Monotone (columnSpan (M := M) v) := fun _ _ h =>
  columnSpan_le fun i => (SubmoduleModel.Sub.vectorImage_mono _ (h i)).trans (mapVector_le_columnSpan2 v _ i)

theorem columnSpan_bot (v : Matrix ρ κ ℤ) : columnSpan (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (columnSpan_le fun _ => (SubmoduleModel.Sub.map_bot2 _).le)

theorem columnSpan_eq_top_of_basis_columns [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : columnSpan v U = ⊤ := by
  choose f hf using h
  refine top_unique (le_trans (SubmoduleModel.Sub.le_iff_mem.2 fun x _ => ?_) (iSup_le fun j => mapVector_le_columnSpan2 v U (f j)))
  rw [FiniteRankModel.iSup_val]
  have e : x = ∑ j, fun j' => ((v j' (f j) : ℤ) : K) • x j := by
    funext j'
    simp [Finset.sum_apply, hf]
  rw [e]
  exact Submodule.sum_mem_iSup fun j => SubmoduleModel.Sub.mem_vectorImage.2 ⟨x j, by rw [(hf j).1]; exact SubmoduleModel.Sub.mem_top2 _, rfl⟩

theorem columnSpan_top_of_has_basis_columns [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hWitness : HasStandardBasisColumns v) : columnSpan (M := M) v ⊤ = ⊤ :=
  columnSpan_eq_top_of_basis_columns fun j => (hWitness j).imp fun _ hi => ⟨rfl, hi⟩

theorem map_columnSpan (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (columnSpan v U).map (intMatrixCast K p) = columnSpan (p * v) U := by
  simp only [columnSpan, FiniteRankModel.map_iSup2, SubmoduleModel.Sub.map_vectorImage]
  congr 1
  funext i
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem columnSpan_fromCols2 (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    columnSpan (Matrix.fromCols v v') U = columnSpan v (fun i => U (.inl i)) ⊔ columnSpan v' fun i => U (.inr i) := by
  simp only [columnSpan, iSup_sum, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

theorem columnSpan_zero (U : κ → M.Sub Unit) : columnSpan (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 <| columnSpan_le fun i => by
    show (U i).map _ ≤ ⊥
    convert (SubmoduleModel.Sub.map_zero2 (U i)).le using 2
    ext
    simp

theorem mapVector_mul_of_ne_zero {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : mapVector (fun j => q * w j) U = mapVector w U := by
  have e : (Matrix.of fun j (_ : Unit) => q * w j) = q • Matrix.of fun j (_ : Unit) => w j := by ext; simp
  simp only [SubmoduleModel.Sub.mapVector]
  rw [e, SubmoduleModel.Sub.map_smul_of_isUnit (IsUnit.mk0 q hq)]
end

private theorem columnSpan_eq_map_prod (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    columnSpan v U = (SubmoduleModel.Sub.stack U).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 : K)) :=
  FiniteRankModel.iSup_scaled_eq_map (intMatrixCast K v) U

theorem rel_columnSpan_le_sum2 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    ValuedLattice.rel (columnSpan v U) (columnSpan v V) ≤ ∑ i, ValuedLattice.rel (U i) (V i) := by
  rw [columnSpan_eq_map_prod, columnSpan_eq_map_prod]
  refine (rel_map_le _ _ _).trans ?_
  rw [← FiniteRankModel.rel_toReal, M.rel_stack, ENNReal.toReal_sum fun _ _ => FiniteRankModel.rel_ne_top _ _]
  exact (Finset.sum_congr rfl fun i _ => FiniteRankModel.rel_toReal _ _).le

theorem dim_columnSpan_sub_le_sum_rel (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    size2 (columnSpan v U) - size2 (columnSpan v V) ≤ ∑ i, ValuedLattice.rel (U i) (V i) := by
  have e := rel_columnSpan_le_sum2 v U V
  simp only [ValuedLattice.rel, FiniteRankModel.val_eq_dim] at e ⊢
  linarith [dim_mono (M := M) (inf_le_right : columnSpan v U ⊓ columnSpan v V ≤ columnSpan v V)]

theorem dim_columnSpan_sub_le_sum_sub (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    size2 (columnSpan v U) - size2 (columnSpan v V) ≤ ∑ i, (size2 (U i) - size2 (V i)) :=
  (dim_columnSpan_sub_le_sum_rel v U V).trans_eq <| Finset.sum_congr rfl fun i _ => by
    rw [ValuedLattice.rel, inf_eq_right.2 (h i)]; rfl

theorem dim_columnSpan_one2 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    size2 (columnSpan (1 : Matrix ρ ρ ℤ) U) = ∑ j, size2 (U j) := by
  rw [columnSpan_eq_map_prod, dim_map_eq_of_left_inv (s := Matrix.of fun (p : Unit × ρ) k => ((1 : Matrix ρ ρ ℤ) k p.2 : K)),
    FiniteRankModel.dim_prod]
  ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩
  simp [Matrix.mul_apply, Matrix.one_apply, @eq_comm _ j']

omit [Fintype κ'] in
theorem columnSpan_mul_le (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : columnSpan (v * q) U' ≤ columnSpan v U :=
  columnSpan_le fun i' => SubmoduleModel.Sub.le_iff_mem.2 fun x hx => by
    obtain ⟨y, hy, hxy⟩ := SubmoduleModel.Sub.mem_vectorImage.1 hx
    have e : x = ∑ i, fun j => (v j i : K) • ((q i i' : K) • y) := by
      rw [hxy]
      funext j
      simp [Matrix.mul_apply, Finset.sum_apply, Finset.sum_smul, mul_smul]
    rw [e]
    refine (columnSpan v U).1.sum_mem fun i _ => ?_
    by_cases hq : q i i' = 0
    · convert (columnSpan v U).1.zero_mem using 1; funext j; simp [hq]
    · exact SubmoduleModel.Sub.le_iff_mem.1 (mapVector_le_columnSpan2 v U i) _ (SubmoduleModel.Sub.mem_vectorImage.2
        ⟨_, SubmoduleModel.Sub.le_iff_mem.1 (h i i' hq) _ ((U' i').1.smul_mem (q i i' : K) hy), rfl⟩)

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem dim_columnSpan_fromRows_zero (V : κ → M.Sub Unit) :
    size2 (columnSpan (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = size2 (columnSpan v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [e, ← map_columnSpan, dim_map_eq_of_left_inv (s := intMatrixCast K (Matrix.fromCols (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ ρ' ℤ)))]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem add_dim_le_dim_columnSpan_triangular : size2 (columnSpan v fun i => U (.inl i)) + size2 (columnSpan v' fun i => U (.inr i)) ≤
    size2 (columnSpan (Matrix.fromBlocks v w 0 v') U) := by
  set X := columnSpan (Matrix.fromBlocks v w 0 v') U
  let P : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have hP : P * Matrix.fromBlocks v w 0 v' = Matrix.fromCols 0 v' := by
    ext i (j | j) <;> simp [P, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hP0 : P * Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = 0 := by
    ext i j
    simp [P, Matrix.mul_apply, Fintype.sum_sum_type]
  have hMapEq : X.map (intMatrixCast K P) = columnSpan v' fun i => U (.inr i) := by
    rw [map_columnSpan, hP, columnSpan_fromCols2, columnSpan_zero, bot_sup_eq]
  have hSpanLe : columnSpan (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      X ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast K P) ⊥ := by
    refine le_inf (columnSpan_le fun i => ?_) (SubmoduleModel.Sub.map_le_iff_le_comap2.1 (by rw [map_columnSpan, hP0, columnSpan_zero]))
    have e : (fun j => ((Matrix.fromRows v (0 : Matrix ρ' κ ℤ) j i : ℤ) : K)) =
        fun j => ((Matrix.fromBlocks v w 0 v' j (.inl i) : ℤ) : K) := by
      funext j; cases j <;> simp
    rw [e]; exact mapVector_le_columnSpan2 _ U (.inl i)
  have := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast K P) X
  rw [hMapEq] at this
  linarith [dim_mono hSpanLe, dim_columnSpan_fromRows_zero (ρ' := ρ') v fun i => U (.inl i)]

theorem dim_columnSpan_blockDiagonal : size2 (columnSpan (Matrix.fromBlocks v 0 0 v') U) =
    size2 (columnSpan v fun i => U (.inl i)) + size2 (columnSpan v' fun i => U (.inr i)) := by
  refine le_antisymm ((dim_mono (columnSpan_le ?_)).trans (FiniteRankModel.dim_sum _ _).le) (add_dim_le_dim_columnSpan_triangular v 0 v' U)
  intro i
  refine SubmoduleModel.Sub.le_iff_mem.2 fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := SubmoduleModel.Sub.mem_vectorImage.1 hx
  subst hxy
  refine SubmoduleModel.Sub.mem_prod2.2 ⟨?_, ?_⟩ <;> rcases i with i | i
  · exact SubmoduleModel.Sub.le_iff_mem.1 (mapVector_le_columnSpan2 v _ i) _ (SubmoduleModel.Sub.mem_vectorImage.2 ⟨y, hy, by funext j; simp⟩)
  · convert (columnSpan v fun i => U (.inl i)).1.zero_mem using 1; funext j; simp
  · convert (columnSpan v' fun i => U (.inr i)).1.zero_mem using 1; funext j; simp
  · exact SubmoduleModel.Sub.le_iff_mem.1 (mapVector_le_columnSpan2 v' _ i) _ (SubmoduleModel.Sub.mem_vectorImage.2 ⟨y, hy, by funext j; simp⟩)
end Blocks

end AuxiliaryTheory.ColumnSpan
