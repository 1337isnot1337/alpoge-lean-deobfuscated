/- Reading edition
Shows that an integer step filtration and its centered version both have norm at most the
step radius when the dimension theory has unit mass.
-/

module

public import P.AuxiliaryBounds.F.FiltrationCenteringAndStepBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

theorem norm_from_zero_le_of_radius_bound {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} (hM : M.mass2 = 1) {z : M.F} {R : ℕ}
    (h : IsIntegerStep z R) : norm2 z ≤ R := by
  have hsq := h.norm_sq_eq_weighted_step_sum
  set g : ℝ → ℝ := fun a => FiniteRankModel.size2 (z.step a) with hg
  have hanti : ∀ a b : ℝ, a ≤ b → g b ≤ g a := fun a b hab =>
    FiniteRankModel.dim_strictMono.monotone (z.anti hab)
  have hS : ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * FiniteRankModel.size2 (z.step (R - i)) ≤ 0 := by
    have hrefl := Finset.sum_range_reflect
      (fun i : ℕ => (2 * (R - i : ℝ) - 1) * FiniteRankModel.size2 (z.step (R - i))) (2 * R)
    have h2 : 2 * ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * FiniteRankModel.size2 (z.step (R - i)) =
        ∑ i ∈ Finset.range (2 * R), ((2 * (R - i : ℝ) - 1) * FiniteRankModel.size2 (z.step (R - i)) +
          (2 * (R - ((2 * R - 1 - i : ℕ) : ℝ)) - 1) * FiniteRankModel.size2 (z.step (R - ((2 * R - 1 - i : ℕ) : ℝ)))) := by
      rw [Finset.sum_add_distrib, hrefl]; ring
    have hRangeBound : ∀ i ∈ Finset.range (2 * R), ((2 * (R - i : ℝ) - 1) * FiniteRankModel.size2 (z.step (R - i)) +
          (2 * (R - ((2 * R - 1 - i : ℕ) : ℝ)) - 1) * FiniteRankModel.size2 (z.step (R - ((2 * R - 1 - i : ℕ) : ℝ)))) ≤ 0 := by
      intro i hi
      have hi' : i < 2 * R := Finset.mem_range.1 hi
      have hc : (((2 * R - 1 - i : ℕ)) : ℝ) = 2 * R - 1 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc]
      have key : ∀ a b : ℝ, (a - b) * (g a - g b) ≤ 0 := by
        intro a b
        rcases le_total a b with hab | hab
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hanti a b hab])
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hanti b a hab])
      have := key (R - i) (R - (2 * R - 1 - i))
      simp only [hg] at this
      nlinarith [this]
    linarith [Finset.sum_nonpos hRangeBound]
  rw [hM, mul_one] at hsq
  have h0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  nlinarith [normOf_nonneg z, sq_nonneg (norm2 z - R), sq_nonneg (norm2 z + R)]

theorem norm_centered_le_of_integer_step {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} (hM : M.mass2 = 1) {z : M.F} {R : ℕ}
    (h : IsIntegerStep z R) : norm2 z.center2 ≤ R :=
  (Filtration2.norm_truncation_le (by rw [FiniteRankModel.lattice_unitDim_eq]; exact hM) z).trans (norm_from_zero_le_of_radius_bound hM h)

end ZeroEstimates.Field
