/- Reading edition
Constructs a spanning family for a matrix kernel with scaled coordinate sizes bounded in
terms of the column count and entry sizes.
-/

module
public import P.Arithmetic.B.BoundedLinearSystemSolutions
import all P.Arithmetic.H.HeightControlledMatrixSolutions

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta NumberField Matrix

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : Good G) {i b : ℕ}
  {m n : Type*} [Finite m] [Fintype n]
include hG

theorem exists_bounded_kernel_generators {A : Matrix m n F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (scaledHeightSize F J).size (A k l) ≤ G^[i] b) :
    ∃ z : n → n → F, (∀ a l, (scaledHeightSize F J).size (z a l) ≤ G^[i + 7] b) ∧
      ∀ c, A *ᵥ c = 0 ↔ c ∈ Submodule.span F (Set.range z) := by
  classical
  obtain ⟨t, hli, hcol⟩ := exists_independent_spanning_columns A
  set B := A.submatrix id ((↑) : t → n)
  have ht : Nat.card t ≤ G^[i] b := by
    refine le_trans ?_ hn
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_univ t
  have hB : ∀ k l, (scaledHeightSize F J).size (B k l) ≤ G^[i] b := fun k l => hA k l
  choose y hy using hcol
  have hSizeLe : ∀ a l, (scaledHeightSize F J).size (y a l) ≤ G^[i + 5] b := fun a l =>
    solution_size_le_of_independent hG ht hB (fun k => hA k a) hli (hy a) l
  refine ⟨fun a => Pi.single a 1 - extendByZero9 t (y a), fun a l => ?_, fun x => ?_⟩
  · have h1 : (scaledHeightSize F J).size ((Pi.single a (1 : F) : n → F) l) ≤ G^[i + 5] b := by
      by_cases hl : l = a
      · subst hl
        simp
      · simp [hl]
    have h2 : (scaledHeightSize F J).size (extendByZero9 t (y a) l) ≤ G^[i + 5] b := by
      by_cases hl : l ∈ t
      · simpa [extendByZero9, hl] using hSizeLe a ⟨l, hl⟩
      · simp [extendByZero9, hl]
    exact hG.up ((scaledHeightSize F J).scheme_sub_le_sum_pair hG h1 h2) (by omega)
  constructor
  · intro hx
    have h0 : ∑ a, x a • y a = 0 := mulVec_injective_iff.mpr hli (by
      rw [Matrix.mulVec_sum, Matrix.mulVec_zero, ← hx, mul_vec_eq_sum_smul_col A]
      simp [Matrix.mulVec_smul, hy])
    have he : ∑ a, x a • extendByZero9 t (y a) = 0 := by
      funext k
      by_cases hk : k ∈ t
      · simpa [extendByZero9, hk, Finset.sum_apply] using congr_fun h0 ⟨k, hk⟩
      · simp [extendByZero9, hk]
    have hx' : x = ∑ a, x a • (Pi.single a 1 - extendByZero9 t (y a)) := by
      simp only [smul_sub, Finset.sum_sub_distrib, he, sub_zero]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx']
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · intro hx
    have hle : Submodule.span F (Set.range fun a => (Pi.single a 1 - extendByZero9 t (y a) : n → F)) ≤
        LinearMap.ker A.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      simp [Matrix.mulVec_sub, mul_vec_extend_zero, hy, B]
    simpa using hle hx

end ArithmeticCore.FrobeniusProjectiveFiltration
