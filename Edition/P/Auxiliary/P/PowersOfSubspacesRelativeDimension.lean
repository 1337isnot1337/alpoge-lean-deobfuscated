/- Reading edition
Proves properties of diagonal powers of a subspace, including monotonicity, splitting over
sums and invariance under invertible matrices, and that relative dimension scales by the
cardinality of the index.
-/

module

public import P.Analytic.P.PairedImportBundleE

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem pow_mono2 {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V := pow_mono h

theorem pow_sum_eq_block_sum (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).blockSum (pow κ U) := by
  ext
  simp [mem_step_iff_fixed, mem_prod2, Sum.forall]

theorem comap_pow_of_left_inverse [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (U : M.Sub Unit) : (pow κ U).comap2 t = pow ι U := by
  refine le_antisymm ?_ (map_le_iff_le_comap2.mp (map_pow_le t U))
  rw [← comap_one (pow ι U), ← h, ← comap_comap2]
  exact comap_mono2 t (map_le_iff_le_comap2.mp (map_pow_le s U))
end SubmoduleModel.Sub

namespace MeasuredSystem
variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open SubmoduleModel SubmoduleModel.Sub

private theorem coordinateMatrix_mul_symm [DecidableEq ι] (e : ι ≃ κ) : coordinateMatrix R e * coordinateMatrix R e.symm = 1 := by
  rw [coordinateMatrix_mul]
  ext i j
  simp [coordinateMatrix, Matrix.one_apply, eq_comm]

theorem rel_pow_equiv (e : ι ≃ κ) (U V : M.toSubmoduleModel.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h := e.symm_symm ▸ coordinateMatrix_mul_symm (R := R) e.symm
  rw [← map_pow_of_mul_eq_one h U, ← map_pow_of_mul_eq_one h V]
  exact M.rel_map_eq (coordinateMatrix_mul_symm e) _ _

private theorem rel_pow_fin_eq_mul (n : ℕ) (U V : M.toSubmoduleModel.Sub Unit) :
    M.rel (pow (Fin n) U) (pow (Fin n) V) = n * M.rel U V := by
  induction n with
  | zero =>
    rw [M.rel_eq_zero_of_le (le_iff_pointwise.mpr fun x _ => mem_step_iff_fixed.mpr fun i => i.elim0)]
    simp
  | succ n ih =>
    rw [M.rel_pow_equiv finSumFinEquiv, pow_sum_eq_block_sum, pow_sum_eq_block_sum, M.rel_blockSum, ih,
      ← M.rel_pow_equiv finOneEquiv, pow_unit, pow_unit]
    push_cast
    ring

theorem rel_pow_eq_card_mul (ι : Type) [Fintype ι] (U V : M.toSubmoduleModel.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  rw [← M.rel_pow_equiv (Fintype.equivFin ι), rel_pow_fin_eq_mul]

theorem rel_sup_eq_right_of_le {A C : M.toSubmoduleModel.Sub ι} (h : A ≤ C) (B : M.toSubmoduleModel.Sub ι) :
    M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.rel_sup_left, sup_comm A, sup_assoc, sup_eq_right.mpr h, M.rel_sup_left]

theorem rel_submodular (A B N : M.toSubmoduleModel.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have hb : B ⊓ N ≤ B := inf_le_left
  have h₁ : M.rel (A ⊔ B) (B ⊓ N ⊔ A) = M.rel B (B ⊓ N ⊔ A) := by
    rw [← M.rel_sup_left_comm B, sup_assoc, sup_eq_right.mpr (hb.trans le_sup_right)]
  calc M.rel (A ⊔ B) N + M.rel (A ⊓ B) N
      ≤ M.rel B (B ⊓ N ⊔ A) + M.rel A N + M.rel (B ⊓ (B ⊓ N ⊔ A)) (B ⊓ N) := by
        refine add_le_add ((M.rel_triangle _ (B ⊓ N ⊔ A) N).trans_eq ?_)
          ((M.rel_mono_left (le_inf inf_le_right (inf_le_left.trans le_sup_right)) N).trans_eq
            (M.rel_eq_of_inf_eq ?_))
        · rw [h₁, M.rel_sup_eq_right_of_le inf_le_right]
        · rw [inf_assoc, inf_inf_distrib_left]
    _ = M.rel A N + M.rel B N := by
        rw [← M.rel_refl B N, ← M.rel_refl B (B ⊓ N ⊔ A),
          M.rel_add (le_inf hb (le_sup_left : B ⊓ N ≤ B ⊓ N ⊔ A)) inf_le_left]
        ac_rfl

theorem rel_map_add_kernel_le (t : Matrix κ ι R) (A : M.toSubmoduleModel.Sub ι) {N : M.toSubmoduleModel.Sub ι}
    {N' : M.toSubmoduleModel.Sub κ} (h : N.map t ≤ N') :
    M.rel (A.map t) N' + M.rel (A ⊓ comap2 t ⊥) N ≤ M.rel A N := by
  rw [← M.rel_refl A N, M.rel_eq_rel_map_add_rel_kernel t inf_le_left]
  exact add_le_add (M.rel_anti_right _ ((map_mono2 t inf_le_right).trans h))
    (M.rel_anti_right _ inf_le_right)
end MeasuredSystem

end AuxiliaryTheory
