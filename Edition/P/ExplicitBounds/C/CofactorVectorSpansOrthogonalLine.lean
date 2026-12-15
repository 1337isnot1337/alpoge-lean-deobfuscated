/- Reading edition
Uses determinant expansion to show that the signed maximal minors of N − 1 independent
rows form a nonzero scalar multiple of every nonzero common orthogonal vector.
-/

import P.ExplicitBounds.N.NumberFieldExplicitArithmeticBounds
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open Matrix Module

theorem skip_index_eq_succ_above {m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    skipColumn (N := m + 1) j i = j.succAbove i := by
  ext
  simp only [skipColumn, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all

theorem cofactor_sum_eq_det_cons {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (v : Fin (m + 1) → R) :
    ∑ j, signedMaximalMinor (N := m + 1) y j * v j =
      (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).det := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → R)).submatrix Fin.succ j.succAbove
      = Matrix.of fun b i => y b (skipColumn (N := m + 1) j i) := by
    ext b i
    simp [skip_index_eq_succ_above]
  rw [h]
  simp only [signedMaximalMinor, Matrix.of_apply, Fin.cons_zero]
  exact mul_right_comm _ _ _

theorem cofactor_dotProduct_row_eq_zero {R : Type} [CommRing R] {m : ℕ} (y : Fin m → Fin (m + 1) → R)
    (b : Fin m) : signedMaximalMinor (N := m + 1) y ⬝ᵥ y b = 0 := by
  rw [dotProduct, cofactor_sum_eq_det_cons]
  refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm ?_
  funext k
  simp

theorem cofactor_ne_zero_of_linearIndependent {F : Type} [Field F] {m : ℕ} (y : Fin m → Fin (m + 1) → F)
    (hy : LinearIndependent F y) : signedMaximalMinor (N := m + 1) y ≠ 0 := by
  have hlt : finrank F (Submodule.span F (Set.range y)) < finrank F (Fin (m + 1) → F) := by
    rw [finrank_span_eq_card hy, Module.finrank_fin_fun]
    simp
  obtain ⟨v, hWitness⟩ : ∃ v, v ∉ Submodule.span F (Set.range y) := by
    by_contra h
    push_neg at h
    have htop : Submodule.span F (Set.range y) = ⊤ := eq_top_iff.2 fun v _ => h v
    rw [htop, finrank_top] at hlt
    exact lt_irrefl _ hlt
  have hli : LinearIndependent F (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F) :=
    linearIndependent_finCons.2 ⟨hy, hWitness⟩
  have hunit : IsUnit (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)) :=
    Matrix.linearIndependent_rows_iff_isUnit.1 hli
  have hConsDetNeZero : (Matrix.of (Fin.cons v y : Fin (m + 1) → Fin (m + 1) → F)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
  intro h0
  apply hConsDetNeZero
  rw [← cofactor_sum_eq_det_cons, h0]
  simp

theorem cofactor_eq_nonzero_smul_orthogonal : CofactorsProportionalToNormal := by
  intro N F _ hN y hy ξ hξ hXiCondition
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let L := (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F).mulVecLin
  have hrank : finrank F (LinearMap.range L) = m := by
    have h := Matrix.rank_eq_finrank_span_row (Matrix.of y : Matrix (Fin m) (Fin (m + 1)) F)
    unfold Matrix.rank at h
    rw [h]
    exact (finrank_span_eq_card hy).trans (Fintype.card_fin m)
  have hFinrankKerOne : finrank F (LinearMap.ker L) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hrank, Module.finrank_fin_fun] at h
    omega
  have hmem : ∀ v : Fin (m + 1) → F, (∀ b, v ⬝ᵥ y b = 0) → v ∈ LinearMap.ker L := by
    intro v hWitness
    rw [LinearMap.mem_ker]
    funext b
    change y b ⬝ᵥ v = 0
    rw [dotProduct_comm]
    exact hWitness b
  have hXiMemKer := hmem ξ hXiCondition
  have hxk := hmem (signedMaximalMinor (N := m + 1) y) (cofactor_dotProduct_row_eq_zero y)
  have hXiKerNeZero : (⟨ξ, hXiMemKer⟩ : LinearMap.ker L) ≠ 0 := fun h => hξ (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hXiKerNeZero).1 hFinrankKerOne ⟨_, hxk⟩
  have hc' : c • ξ = signedMaximalMinor (N := m + 1) y := congrArg Subtype.val hc
  refine ⟨c, ?_, fun j => ?_⟩
  · rintro rfl
    apply cofactor_ne_zero_of_linearIndependent y hy
    rw [← hc', zero_smul]
  · rw [← hc']
    simp

end ArithBounds.SubspaceTheorem2
