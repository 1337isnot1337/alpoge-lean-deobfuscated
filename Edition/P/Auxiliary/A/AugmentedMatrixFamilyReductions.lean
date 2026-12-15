/- Reading edition
Constructs augmented matrix families from weighted column blocks and shifted scalar
matrices, proves reduction criteria, and compares volumes under row transformations and
block decompositions.
-/

module

public import P.Auxiliary.A.AsymptoticVolumeOfMatrixFamilies

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace ConeMatrices
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {A : ArithmeticModel} {σ : UltrafilterScale} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
  [Fintype κ'] {a : ℝ}

section MatrixFamilyComparison
variable {X X' : SubFamily A σ} {t : X.MatrixFamily Unit} {t' : X'.MatrixFamily Unit}

def vectorTimesRow (v : ρ → ℤ) (t : X.MatrixFamily Unit) : X.MatrixFamily ρ := fun J => of fun j i => v j * t J () i

omit [Fintype ρ] in
theorem vector_times_row_eq_mul (v : ρ → ℤ) (t : X.MatrixFamily Unit) :
    vectorTimesRow v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  funext J; ext j i; simp [vectorTimesRow, Matrix.mul_apply]

omit [Fintype ρ] in
theorem reducesTo.vectorTimesRow (h : reducesTo a X' t' X t) (v : ρ → ℤ) : reducesTo a X' (vectorTimesRow v t') X (vectorTimesRow v t) := by
  rw [vector_times_row_eq_mul, vector_times_row_eq_mul]; exact h.mul _

theorem MatrixExpBound.vectorTimesRow (h : MatrixExpBound σ a t) (v : ρ → ℤ) : MatrixExpBound σ a (vectorTimesRow v t) := by
  rw [vector_times_row_eq_mul]; exact (MatrixExpBound.mul (by simpa using cube_bounded_const σ 1) (matrix_exp_bound_const _) h).mono (by simp)

theorem compare_top_of_basis_rows [DecidableEq ρ] {φ : ℝ} {s : X.MatrixFamily ρ} (h : ∀ j, reducesTo a (SubFamily.top A σ Unit)
    (vectorTimesRow (X := SubFamily.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (scalarMatrix σ Unit φ)) X s) :
    reducesTo a (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ) X s := by
  refine zero_add a ▸ (reducesTo.of_reindex (X := SubFamily.sigma2 fun _ : ρ => SubFamily.top A σ Unit) (fun _ => Sigma.fst)
    fun J x _ => ⟨SubFamily.mem_sigma_iff2.2 fun _ => mem_top2 _, ?_⟩).trans' (reducesTo.sigma2 h)
  funext k
  simp [arithmeticAction_apply, sigmaMatrices, vectorTimesRow, scalarMatrix_apply, Matrix.one_apply, Fintype.sum_sigma, ite_smul]

end MatrixFamilyComparison

theorem compare_vector_times_top_row (v : ρ → ℤ) (φ : ℝ) :
    reducesTo 0 (SubFamily.top A σ Unit) (vectorTimesRow (X := SubFamily.top A σ Unit) v (scalarMatrix σ Unit φ)) (SubFamily.top A σ ρ)
      (scalarMatrix σ ρ φ) := by
  refine ⟨_, matrix_exp_bound_const (σ := σ) (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ =>
    ⟨mem_top2 _, ?_⟩⟩
  rw [action_scalarMatrix]; funext k; simp [arithmeticAction_apply, vectorTimesRow, scalarMatrix_apply, mul_smul, smul_comm _ (rationalExp _ _)]

variable {X : κ → SubFamily A σ} {X' : κ' → SubFamily A σ} {t : ∀ i, (X i).MatrixFamily Unit} {t' : ∀ i, (X' i).MatrixFamily Unit}

def weightedColumnBlocks (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).MatrixFamily Unit) : (SubFamily.sigma2 X).MatrixFamily ρ :=
  sigmaMatrices fun i => vectorTimesRow (v · i) (t i)
abbrev augmentedSystem (ρ : Type) [Fintype ρ] (X : κ → SubFamily A σ) : SubFamily A σ := (SubFamily.sigma2 X).append2 (SubFamily.top A σ ρ)
def joinShiftedUnit (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).MatrixFamily Unit) : (augmentedSystem ρ X).MatrixFamily ρ :=
  fun J => fromCols (weightedColumnBlocks v t J) (scalarMatrix σ ρ φ J)

theorem mem_augmented_system_iff {J : ℕ} {x} :
    x ∈ ((augmentedSystem ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  mem_prod2.trans ((and_iff_left (mem_top2 _)).trans SubFamily.mem_sigma_iff2)

theorem compare_column_blocks_augmented (φ : ℝ) (v : Matrix ρ κ ℤ) :
    reducesTo 0 (SubFamily.sigma2 X) (weightedColumnBlocks v t) (augmentedSystem ρ X) (joinShiftedUnit φ v t) := reducesTo.restrict_left _ _ _ _

theorem compare_top_augmented (φ : ℝ) (v : Matrix ρ κ ℤ) :
    reducesTo 0 (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ) (augmentedSystem ρ X) (joinShiftedUnit φ v t) := reducesTo.inr2 _ _ _ _

theorem compare_column_augmented (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    reducesTo 0 (X i) (vectorTimesRow (v · i) (t i)) (augmentedSystem ρ X) (joinShiftedUnit φ v t) :=
  (reducesTo.genericFiberProjection X _ i).trans (compare_column_blocks_augmented φ v)

theorem full_augmented (φ : ℝ) (v : Matrix ρ κ ℤ) : Full2 (augmentedSystem ρ X) (joinShiftedUnit φ v t) :=
  (compare_top_augmented φ v).full2 (full_scaled_identity φ)

theorem lowSup_le_pow {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : SubFamily A σ} {s : Y.MatrixFamily ρ}
    (h : ∀ i, reducesTo a (X i) (vectorTimesRow (v · i) (t i)) Y s) (h' : reducesTo a (SubFamily.top A σ ρ) (scalarMatrix σ ρ φ) Y s) :
    reducesTo a (augmentedSystem ρ X) (joinShiftedUnit φ v t) Y s := (reducesTo.sigma2 h).append2 h'

theorem compare_augmented_top_of_exp_bound {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, MatrixExpBound σ c (t i)) (hc : -c ≤ φ) :
    reducesTo 0 (augmentedSystem ρ X) (joinShiftedUnit φ v t) (SubFamily.top A σ ρ) (scalarMatrix σ ρ (-c)) :=
  lowSup_le_pow (fun i => ((h i).vectorTimesRow _).compare_scaled_identity_of_bound) ((compare_scaled_identities (-c) φ).mono (by linarith))

theorem compare_augmented_right_mul {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → reducesTo a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    reducesTo a (augmentedSystem ρ X') (joinShiftedUnit φ' (v * q) t') (augmentedSystem ρ X) (joinShiftedUnit φ v t) := by
  refine lowSup_le_pow (fun i' => ?_) (((compare_scaled_identities φ φ').mono hφ).trans (compare_top_augmented φ v))
  rw [show vectorTimesRow ((v * q) · i') (t' i') = fun J => ∑ i, (q i i' : ℚ) • vectorTimesRow (v · i) (t' i') J by
    funext J; ext j b
    simp only [vectorTimesRow, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring]
  refine reducesTo.sum2 _ fun i => ?_
  by_cases hq : q i i' = 0
  · simpa [hq] using reducesTo.topPath
  · exact (((reducesTo.of_scalar (scalar_exp_bound_const σ _) fun _ => rfl).trans' ((h i i' hq).vectorTimesRow _)).trans
      (compare_column_augmented φ v i)).mono (by simp)

theorem compare_augmented_append_identity [DecidableEq ρ] {X : κ ⊕ ρ → SubFamily A σ} {t : ∀ i, (X i).MatrixFamily Unit} {φ φ' : ℝ}
    (hφ : φ ≤ φ') (v : Matrix ρ κ ℤ)
    (h : ∀ j, reducesTo 0 (X (.inr j)) (t (.inr j)) (SubFamily.top A σ Unit) (scalarMatrix σ Unit φ))
    (h' : ∀ j, reducesTo 0 (SubFamily.top A σ Unit) (scalarMatrix σ Unit φ) (X (.inr j)) (t (.inr j))) :
    reducesTo 0 (augmentedSystem ρ X) (joinShiftedUnit φ' (fromCols v 1) t) (augmentedSystem ρ fun i => X (.inl i))
      (joinShiftedUnit φ v fun i => t (.inl i)) ∧
    reducesTo 0 (augmentedSystem ρ fun i => X (.inl i)) (joinShiftedUnit φ v fun i => t (.inl i)) (augmentedSystem ρ X)
      (joinShiftedUnit φ' (fromCols v 1) t) :=
  ⟨lowSup_le_pow (Sum.rec (compare_column_augmented φ v) fun j =>
      (((h j).vectorTimesRow _).trans (compare_vector_times_top_row _ φ)).trans (compare_top_augmented φ v))
      (((compare_scaled_identities φ φ').mono (by linarith)).trans (compare_top_augmented φ v)),
    lowSup_le_pow (fun k => compare_column_augmented φ' (fromCols v 1) (.inl k))
      (compare_top_of_basis_rows fun j => ((h' j).vectorTimesRow _).trans (compare_column_augmented φ' (fromCols v 1) (.inr j)))⟩

theorem volume_le_of_det_one_left_mul (d : DegreeTheory A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    AsymptoticLE σ (volume3 d (augmentedSystem ρ X) (joinShiftedUnit φ (p * v) t)) (volume3 d (augmentedSystem ρ X) (joinShiftedUnit φ v t)) := by
  set P := (Int.castRingHom ℚ).mapMatrix p
  have hP : P * (Int.castRingHom ℚ).mapMatrix p' = 1 := by rw [← map_mul, hp, _root_.map_one]
  have hB : reducesTo 0 (augmentedSystem ρ X) (joinShiftedUnit φ (p * v) t) (augmentedSystem ρ X) fun J => P * joinShiftedUnit φ v t J := by
    refine lowSup_le_pow (fun i => ?_) (reducesTo.trans ⟨_, matrix_exp_bound_const (σ := σ)
      ((Int.castRingHom ℚ).mapMatrix p'), .of_forall fun J x _ => ⟨mem_top2 _, ?_⟩⟩
      ((compare_top_augmented φ v).mul fun _ => P))
    · rw [show vectorTimesRow ((p * v) · i) (t i) = fun J => P * vectorTimesRow (v · i) (t i) J by
        funext J; ext j b; simp [P, vectorTimesRow, Matrix.mul_apply, Finset.sum_mul, mul_assoc]]
      exact (compare_column_augmented φ v i).mul _
    · rw [arithmeticAction_mul_apply, action_scalarMatrix, action_scalarMatrix, _root_.map_smul, ← arithmeticAction_mul_apply, hP, arithmeticAction_one_apply]
  refine (hB.volume_le_of_zero_error d (full_augmented φ _)).trans fun ε hε => ?_
  filter_upwards [full_augmented (t := t) φ v, eventually_scale_pos σ] with J hIndexJ pos
  have hd : P.det = 1 := by rw [← RingHom.map_det, det, _root_.map_one]
  simp only [volume3, d.rationalVolume_mul_of_surjective ((augmentedSystem ρ X).word J) hIndexJ (hd ▸ one_ne_zero), hd]
  simp; positivity

theorem volume_augmented_block_triangular (d : DegreeTheory A) {X : κ ⊕ κ' → SubFamily A σ} (t : ∀ i, (X i).MatrixFamily Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    volume3 d (augmentedSystem (ρ ⊕ ρ') X) (joinShiftedUnit φ (fromBlocks v w 0 v') t) J =
      volume3 d ((augmentedSystem ρ fun i => X (.inl i)).append2 (augmentedSystem ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (joinShiftedUnit φ v (fun i => t (.inl i)) J) (fromCols (weightedColumnBlocks w (fun i => t (.inr i)) J) 0) 0
          (joinShiftedUnit φ v' (fun i => t (.inr i)) J)) J := by
  let f : ((Σ k, (X (.inl k)).ι J) ⊕ ρ) ⊕ ((Σ k, (X (.inr k)).ι J) ⊕ ρ') →
      (Σ i, (X i).ι J) ⊕ (ρ ⊕ ρ')
    | .inl (.inl ⟨k, b⟩) => .inl ⟨.inl k, b⟩ | .inl (.inr j) => .inr (.inl j)
    | .inr (.inl ⟨k, b⟩) => .inl ⟨.inr k, b⟩ | .inr (.inr j) => .inr (.inr j)
  let g : (Σ i, (X i).ι J) ⊕ (ρ ⊕ ρ') →
      ((Σ k, (X (.inl k)).ι J) ⊕ ρ) ⊕ ((Σ k, (X (.inr k)).ι J) ⊕ ρ')
    | .inl ⟨.inl k, b⟩ => .inl (.inl ⟨k, b⟩) | .inl ⟨.inr k, b⟩ => .inr (.inl ⟨k, b⟩)
    | .inr (.inl j) => .inl (.inr j) | .inr (.inr j) => .inr (.inr j)
  let e : _ ≃ _ := ⟨f, g, by rintro ((⟨_, _⟩ | _) | (⟨_, _⟩ | _)) <;> rfl,
    by rintro (⟨_ | _, _⟩ | _ | _) <;> rfl⟩
  refine height_reindex_eq d e (generated_direct_sum ((augmentedSystem ρ _).word J) ((augmentedSystem ρ' _).word J)) (fun x => ?_) ?_
  · rw [mem_augmented_system_iff, mem_prod2, mem_augmented_system_iff, mem_augmented_system_iff]
    exact ⟨fun h => ⟨fun k => h (.inl k), fun k => h (.inr k)⟩, fun h => Sum.rec h.1 h.2⟩
  · rintro (k | k) ((⟨c, b⟩ | j) | (⟨c, b⟩ | j)) <;>
      simp [e, f, joinShiftedUnit, weightedColumnBlocks, sigmaMatrices, vectorTimesRow, scalarMatrix_apply] <;> split_ifs <;> simp_all

end ConeMatrices
end AuxiliaryTheory
