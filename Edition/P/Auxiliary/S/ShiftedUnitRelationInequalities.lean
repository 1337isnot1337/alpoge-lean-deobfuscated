/- Reading edition
Derives triangle and join bounds for relative values and uses saturation and rank
identities to control shifted intersections and scaled rank differences.
-/

module

public import P.Auxiliary.S.SaturationGrowthAndFiltrationVolume
public import P.Auxiliary.S.ShiftOverlapAsymptoticsAndRank

@[expose] public section

open scoped ENNReal

noncomputable section

namespace AuxiliaryTheory.LocalRelations
open Closed2 LatticeGrowth

variable {T : Closed2} {ι : Type} [Fintype ι] {S S' B : T.Sub ι} {φ : ℝ}

theorem rel_shifted_unit_ne_top (ho : S ≤ T.o.pow ι) (hφ : 0 ≤ φ) (X : T.Sub ι) : T.rel S (T.joinShiftedUnit φ X) ≠ ∞ :=
  ne_top_of_le_ne_top (rel_tensor_pow_ne_top ho hφ) (T.rel_anti_right S le_sup_right)

theorem rel_shifted_unit_triangle (φ : ℝ) (X Y Z : T.Sub ι) :
    T.rel X (T.joinShiftedUnit φ Z) ≤ T.rel X (T.joinShiftedUnit φ Y) + T.rel Y (T.joinShiftedUnit φ Z) := by
  refine (T.rel_triangle X (T.joinShiftedUnit φ Y) _).trans_eq (congrArg _ ?_)
  rw [joinShiftedUnit, sup_comm]
  exact T.rel_sup_eq_right_of_le le_sup_right Y

theorem rel_le_add_add_rel_sup (B S S' X : T.Sub ι) : T.rel B X ≤ T.rel S X + T.rel S' X + T.rel B (S ⊔ S') := by
  rw [add_comm]
  exact (T.rel_triangle B (S ⊔ S') X).trans
    (add_le_add le_rfl (le_self_add.trans (T.rel_submodular S S' X)))

private theorem rel_inf_right_le2 (X Y Y' : T.Sub ι) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.rel_triangle X (X ⊓ Y') _).trans ?_
  rw [T.rel_refl, add_comm]
  exact add_le_add (T.rel_inf_le X Y Y') le_rfl

private theorem rel_tensor_origin_eq_mul_growth_rate (h : T.isIntegralSaturated S) (hφ : 0 ≤ φ) :
    T.rel S (T.scale2 φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.growthRate S) := by
  rw [← ofReal_shiftOverlap h.2.1 hφ, (saturated_iff_growth_eq_mul h.1 h.2.1).1 h φ hφ]

private theorem rank_nonneg (S : T.Sub ι) : 0 ≤ T.growthRate S := ENNReal.toReal_nonneg

private theorem rel_scaled_unit_add_eq_of_rank_eq (h : T.isIntegralSaturated S) (h' : T.isIntegralSaturated S') (hB : T.isIntegralSaturated B)
    (rk : T.growthRate B + T.growthRate (S ⊓ S') = T.growthRate S + T.growthRate S') (hφ : 0 ≤ φ) :
    T.rel B (T.scale2 φ (T.o.pow ι)) + T.rel (S ⊓ S') (T.scale2 φ (T.o.pow ι)) =
      T.rel S (T.scale2 φ (T.o.pow ι)) + T.rel S' (T.scale2 φ (T.o.pow ι)) := by
  have nonneg := fun X : T.Sub ι => mul_nonneg hφ (rank_nonneg X)
  rw [rel_tensor_origin_eq_mul_growth_rate h hφ, rel_tensor_origin_eq_mul_growth_rate h' hφ, rel_tensor_origin_eq_mul_growth_rate hB hφ, rel_tensor_origin_eq_mul_growth_rate (h.inf2 h') hφ,
    ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, rk, mul_add]

private theorem rel_inf_shifted_le_rel_sup (h : T.isIntegralSaturated S) (h' : T.isIntegralSaturated S') (hB : T.isIntegralSaturated B)
    (rk : T.growthRate B + T.growthRate (S ⊓ S') = T.growthRate S + T.growthRate S') (hφ : 0 ≤ φ) :
    T.rel (T.joinShiftedUnit φ S ⊓ T.joinShiftedUnit φ S') (T.joinShiftedUnit φ (S ⊓ S')) ≤ T.rel B (S ⊔ S') := by
  have split := rel_shift_unit_split (S := T.joinShiftedUnit φ S ⊓ T.joinShiftedUnit φ S') (inf_le_inf le_sup_left le_sup_left) φ
  have hJoinMono := T.rel_add_rel_eq_rel_sup_add_rel_inf (A := T.joinShiftedUnit φ S) (B := T.joinShiftedUnit φ S') le_sup_right le_sup_right
  rw [sup_idem, inf_idem, split, joinShiftedUnit, joinShiftedUnit, T.rel_sup_left, T.rel_sup_left, ← sup_sup_distrib_right, T.rel_sup_left,
    ← rel_scaled_unit_add_eq_of_rank_eq h h' hB rk hφ, ← add_assoc,
    ENNReal.add_left_inj (rel_tensor_pow_ne_top (h.inf2 h').2.1 hφ)] at hJoinMono
  have triangle := T.rel_triangle B (S ⊔ S') (T.scale2 φ (T.o.pow ι))
  rw [hJoinMono, add_comm] at triangle
  exact (ENNReal.add_le_add_iff_right (rel_tensor_pow_ne_top (sup_le h.2.1 h'.2.1) hφ)).1 triangle

theorem rel_shifted_inf_le_add_add (h : T.isIntegralSaturated S) (h' : T.isIntegralSaturated S') (hB : T.isIntegralSaturated B)
    (rk : T.growthRate B + T.growthRate (S ⊓ S') = T.growthRate S + T.growthRate S') (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel X (T.joinShiftedUnit φ (S ⊓ S')) ≤ T.rel X (T.joinShiftedUnit φ S) + T.rel X (T.joinShiftedUnit φ S') + T.rel B (S ⊔ S') :=
  (T.rel_triangle X (T.joinShiftedUnit φ S ⊓ T.joinShiftedUnit φ S') _).trans
    (add_le_add (rel_inf_right_le2 X _ _) (rel_inf_shifted_le_rel_sup h h' hB rk hφ))

theorem mul_rank_sub_le_rel_add_rel_sup (h' : T.isIntegralSaturated S') (hB : T.isIntegralSaturated B) (le : S' ≤ B) (hφ : 0 ≤ φ) (S : T.Sub ι) :
    ENNReal.ofReal (φ * (T.growthRate B - T.growthRate S')) ≤ T.rel S (T.joinShiftedUnit φ S') + T.rel B (S ⊔ S') := by
  have split := rel_shift_unit_split le φ
  rw [rel_tensor_origin_eq_mul_growth_rate hB hφ, rel_tensor_origin_eq_mul_growth_rate h' hφ] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (rank_nonneg S')), split,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (T.joinShiftedUnit φ S') = 0 := T.rel_eq_zero_of_le le_sup_left
  simpa only [zero, add_zero] using rel_le_add_add_rel_sup B S S' (T.joinShiftedUnit φ S')

end AuxiliaryTheory.LocalRelations
