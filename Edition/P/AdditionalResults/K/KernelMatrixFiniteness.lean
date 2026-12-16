/- Reading edition
Shows matrix representatives of a morphism are unique, a nonzero kernel vector forces an
infinite kernel, and a kernel of exponent δ has at most δ^n elements.
-/

import P.AdditionalResults.T.TorsionParametrizationReductions
import P.AdditionalResults.I.IntegerMatrixDichotomyAndModularFacts

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.SmallKernelIsogenyFromScaledInverse
open NumberFieldHeights4 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative

variable {F α κ : Type} [Field F] [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
  {i : F →+* Algebraic2} {G H : GroupSchemeOver F} {t : TorsionFamily α (PointsOverEmbedding i G)} {t' : TorsionFamily κ (PointsOverEmbedding i H)}

theorem matrix_rep_unique (ht' : IsTorsionParametrization t') {f : G ⟶ H} {a b : Matrix κ α ℤ} (ha : IsTorsionCompatible t t' f a)
    (hb : IsTorsionCompatible t t' f b) : a = b := by
  ext k l
  apply int_eq_of_zmod_eq
  intro n
  have h := (ht' n).1 ((ha n (Pi.single l 1)).symm.trans (hb n (Pi.single l 1)))
  have h2 := congrFun (congrArg Multiplicative.toAdd h) k
  first
  | simpa [mulVec_single_one] using h2
  | simpa using h2
  | (simp [mulVec, dotProduct, Pi.single_apply] at h2; exact h2)

theorem kernel_infinite_of_mulVec_zero (ht : IsTorsionParametrization t) {f : G ⟶ H} {a : Matrix κ α ℤ} (ha : IsTorsionCompatible t t' f a)
    {v : α → ℤ} (hWitness : v ≠ 0) (hav : a *ᵥ v = 0) : ¬ (kernel i f).Finite := by
  intro hfin
  haveI := hfin.to_subtype
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hWitness (funext h)
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (Nat.card (kernel i f) + (v j).natAbs + 1)
  let n : ℕ+ := ⟨p, hp.pos⟩
  have hn : (n : ℕ) = p := rfl
  haveI : Fact (Nat.Prime (n : ℕ)) := ⟨hp⟩
  let w : α → ZMod n := fun k => (v k : ZMod n)
  have hw : intMatrixCast4 (ZMod n) a *ᵥ w = 0 := by
    funext k
    have h0 := congrArg (Int.cast : ℤ → ZMod n) (congrFun hav k)
    simp only [mulVec, dotProduct, Pi.zero_apply, Int.cast_sum, Int.cast_mul, Int.cast_zero] at h0
    simp only [intMatrixCast4, mulVec, dotProduct, Matrix.map_apply, w, Pi.zero_apply]
    first | exact h0 | simpa using h0
  let φ : ZMod n → kernel i f := fun c => ⟨t n (Multiplicative.ofAdd (c • w)), by
    show t n (Multiplicative.ofAdd (c • w)) ≫ f.hom.hom = 1
    rw [ha n, Matrix.mulVec_smul, hw, smul_zero, ofAdd_zero, map_one]⟩
  have hφ : Function.Injective φ := by
    intro c c' hcc
    have h1 : Multiplicative.ofAdd (c • w) = Multiplicative.ofAdd (c' • w) :=
      (ht n).1 (congrArg Subtype.val hcc)
    have h2 := congrFun (congrArg Multiplicative.toAdd h1) j
    simp only [toAdd_ofAdd, Pi.smul_apply, smul_eq_mul, w] at h2
    exact mul_right_cancel₀ (intCast_ne_zero_of_lt2 (v j) n hj (by omega)) h2
  have hc := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_zmod] at hc
  omega

theorem encard_kernel_le (ht : IsTorsionParametrization t) {f : G ⟶ H} {δ : ℕ} (hδ : 0 < δ)
    (hk : ∀ P ∈ kernel i f, P ^ δ = 1) :
    (kernel i f).encard ≤ ((δ ^ Fintype.card α : ℕ) : ℕ∞) := by
  let n : ℕ+ := ⟨δ, hδ⟩
  have hsub : kernel i f ⊆ Set.range (t n) := fun P hP =>
    MonoidHom.mem_range.mp (((ht n).2 P).2 (hk P hP))
  calc (kernel i f).encard ≤ (Set.range (t n)).encard := by
        first | exact Set.encard_le_encard hsub | exact Set.encard_mono hsub
    _ ≤ (Set.univ : Set (Multiplicative (α → ZMod n))).encard := by
        rw [← Set.image_univ]; exact Set.encard_image_le _ _
    _ = ((δ ^ Fintype.card α : ℕ) : ℕ∞) := by
        rw [Set.encard_univ]
        exact card_torsion_vectors α n

end TorsionPoints2.P.SmallKernelIsogenyFromScaledInverse

open TorsionPoints2.P.SmallKernelIsogenyFromScaledInverse in
theorem TorsionPoints2.P.kernel_finiteness_proof : TorsionPoints2.SmallKernelIsogenyFromScaledInverse := by
  intro F α κ _ _ _ _ _ i G H t t' U X Y ht ht' hD hXY hU hfin
  obtain ⟨f, hf⟩ := hfin
  obtain ⟨a, haU, haMat, -⟩ := hD.mat f
  have hinj : ∃ a ∈ U, ∃ δ, TorsionPoints2.HasScaledLeftInverse a δ := by
    rcases left_inverse_or_kernel a with h | ⟨v, hWitness, hav⟩
    · exact ⟨a, haU, h⟩
    · exact absurd hf (kernel_infinite_of_mulVec_zero ht haMat hWitness hav)
  obtain ⟨b, hbU, δ, hbDelta, hδ⟩ := hU hinj
  obtain ⟨f', hf'⟩ := hD.mor b hbU
  obtain ⟨b', -, hbMat, hk⟩ := hD.mat f'
  have hbEq : b' = b := matrix_rep_unique ht' hbMat hf'
  subst hbEq
  refine ⟨f', (encard_kernel_le ht hδ.1 (hk δ hδ)).trans ?_⟩
  exact_mod_cast (Nat.pow_le_pow_left hbDelta _).trans hXY
