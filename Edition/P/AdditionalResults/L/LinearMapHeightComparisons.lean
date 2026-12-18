/- Reading edition
Shows that linear homogeneous coordinate maps raise affine height by at most a constant.
On a homogeneous ideal, height is controlled by selected coordinates when those
coordinates never vanish simultaneously.
-/

import P.AdditionalResults.H.HeightDescentStepStatements
set_option autoImplicit false

namespace ValuationHeights3.G
open MvPolynomial BoundContext ArithmeticBackground
variable {ι τ : Type} [Fintype ι] [Fintype τ]

theorem affine_height_linear_forms_le_add_const (a : τ → MvPolynomial ι Qbar) (h : ∀ j, (a j).IsHomogeneous 1) : ∃ C : ℝ, ∀ z, algebraicTupleLogHeight (fun j => aeval z (a j)) ≤ algebraicTupleLogHeight z + C := by
  simpa only [Nat.cast_one, one_mul] using IntegralBasis.absLogHeight2 a h
theorem affine_height_le_projection_add_const {I : Ideal (MvPolynomial ι Qbar)} (hom : Hom I) (e : τ → ι) (nd : ∀ x : ι → Qbar, I ≤ defectIdeal Qbar x → x ∘ e = 0 → x = 0) :
    ∃ C : ℝ, ∀ x : ι → Qbar, I ≤ defectIdeal Qbar x → algebraicTupleLogHeight x ≤ algebraicTupleLogHeight (x ∘ e) + C := by
  obtain ⟨t, G, h⟩ := DerivationHeights.IntegralChangeOfBasis.exists_power_combination_mem hom (F := fun j => X (e j)) (δ := 1) (fun j => isHomogeneous_X Qbar (e j)) fun x a b =>
    nd x (fun P p => a P p) (funext fun j => by simpa [DerivationHeights.IntegralChangeOfBasis.weightedCopies] using congrFun b j)
  obtain ⟨C₁, h₁⟩ := IntegralBasis.absLogHeight2 (fun p : ι × τ => G p.1 p.2) fun p => (h p.1).2 p.2
  obtain ⟨C₂, h₂⟩ := affine_height_linear_forms_le_add_const (fun i : ι => ∑ j, (X ((i, j), j) : MvPolynomial ((ι × τ) × τ) Qbar)) fun i =>
    .sum _ _ _ fun j _ => isHomogeneous_X _ _
  refine ⟨C₁ + C₂, fun x a => ?_⟩
  have b := h₂ fun p => aeval x (G p.1.1 p.1.2) * (x ∘ e) p.2
  have c := affineHeight_pow x (t + 1)
  rw [show (fun i => x i ^ (t + 1)) = fun i => ∑ j, aeval x (G i j) * (x ∘ e) j from funext fun i => by
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, Function.comp_apply] using RingHom.mem_ker.1 (a (h i).1)] at c
  simp only [map_sum, aeval_X] at b
  push_cast at c
  linarith [h₁ x, IntegralBasis.IntegralChangeOfBasis.affineHeight_outer_mul_le (fun p : ι × τ => aeval x (G p.1 p.2)) (x ∘ e)]

end ValuationHeights3.G
