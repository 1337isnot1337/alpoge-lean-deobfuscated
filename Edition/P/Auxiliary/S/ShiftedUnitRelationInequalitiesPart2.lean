/- Reading edition
Proves triangle and splitting inequalities for relations between subspaces and their
shifted units, including meet estimates under a rank identity for integrally saturated
subspaces and a lower bound by growth rate differences.
-/

module

public import P.Auxiliary.S.SaturatedSubmoduleGrowthRates
public import P.Auxiliary.L.LatticeGrowthRateViaShifts

@[expose] public section

open scoped ENNReal

noncomputable section

namespace AuxiliaryTheory.LocalRelations
open Closed2 RelShift

variable {T : Closed2} {ι : Type} [Fintype ι] {S S' B : T.Sub ι} {φ : ℝ}

theorem rel_shifted_unit_ne_top (ho : S ≤ T.o.pow ι) (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel S (T.joinShiftedUnit φ X) ≠ ∞ :=
  ne_top_of_le_ne_top (rel_tensor_pow_ne_top ho hφ) (T.rel_anti_right S le_sup_right)

theorem rel_shifted_unit_triangle (φ : ℝ) (X Y Z : T.Sub ι) :
    T.rel X (T.joinShiftedUnit φ Z) ≤ T.rel X (T.joinShiftedUnit φ Y) + T.rel Y (T.joinShiftedUnit φ Z) :=
  (T.rel_triangle X (T.joinShiftedUnit φ Y) _).trans_eq <| by
    rw [show T.joinShiftedUnit φ Y = _ ⊔ Y from sup_comm Y _, T.rel_sup_eq_right_of_le (C := T.joinShiftedUnit φ Z) le_sup_right]

theorem rel_le_add_add_rel_sup (B S S' X : T.Sub ι) :
    T.rel B X ≤ T.rel S X + T.rel S' X + T.rel B (S ⊔ S') :=
  ((T.rel_triangle B (S ⊔ S') X).trans (add_le_add le_rfl
    (le_self_add.trans (T.rel_submodular S S' X)))).trans_eq (add_comm _ _)

private theorem rel_inf_le_add3 (X Y Y' : T.Sub ι) :
    T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' :=
  (T.rel_triangle X (X ⊓ Y) _).trans
    (add_le_add (T.rel_refl X Y).le (inf_comm Y Y' ▸ T.rel_inf_le X Y' Y))

private theorem rel_tensorPow (h : T.isIntegralSaturated S) (hφ : 0 ≤ φ) :
    T.rel S (T.scale2 φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.growthRate S) :=
  (rel_shift_unit_eq_self_of_saturated h hφ).trans (rel_self_shift_eq_mul_growthRate h hφ)

private theorem mul_growthRate_nonneg (hφ : 0 ≤ φ) (S : T.Sub ι) : 0 ≤ φ * T.growthRate S :=
  mul_nonneg hφ ENNReal.toReal_nonneg

private theorem rel_inf_shifted_le_rel_sup (h : T.isIntegralSaturated S) (h' : T.isIntegralSaturated S') (hB : T.isIntegralSaturated B)
    (rk : T.growthRate B + T.growthRate (S ⊓ S') = T.growthRate S + T.growthRate S') (hφ : 0 ≤ φ) :
    T.rel (T.joinShiftedUnit φ S ⊓ T.joinShiftedUnit φ S') (T.joinShiftedUnit φ (S ⊓ S')) ≤ T.rel B (S ⊔ S') := by
  unfold Closed2.joinShiftedUnit
  have hW := T.rel_add (le_sup_right : T.scale2 φ (T.o.pow ι) ≤ S ⊓ S' ⊔ _)
    (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _))
  have hm := T.rel_add_rel_eq_rel_sup_add_rel_inf (le_sup_right : T.scale2 φ (T.o.pow ι) ≤ S ⊔ _)
    (le_sup_right : T.scale2 φ (T.o.pow ι) ≤ S' ⊔ _)
  rw [T.rel_sup_left, T.rel_sup_left, sup_idem, inf_idem, ← sup_sup_distrib_right,
    T.rel_sup_left, hW, T.rel_sup_left] at hm
  refine (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2
    ⟨rel_tensor_pow_ne_top (sup_le h.2.1 h'.2.1) hφ, rel_tensor_pow_ne_top (h.inf2 h').2.1 hφ⟩)).1 ?_
  rw [add_left_comm, ← hm, rel_tensorPow h hφ, rel_tensorPow h' hφ,
    ← ENNReal.ofReal_add (mul_growthRate_nonneg hφ _) (mul_growthRate_nonneg hφ _), ← mul_add, ← rk, mul_add,
    ENNReal.ofReal_add (mul_growthRate_nonneg hφ _) (mul_growthRate_nonneg hφ _), ← rel_tensorPow hB hφ,
    ← rel_tensorPow (h.inf2 h') hφ]
  exact (add_le_add (T.rel_triangle B (S ⊔ S') _) le_rfl).trans_eq (add_assoc _ _ _)

theorem rel_shifted_inf_le_add_add (h : T.isIntegralSaturated S) (h' : T.isIntegralSaturated S') (hB : T.isIntegralSaturated B)
    (rk : T.growthRate B + T.growthRate (S ⊓ S') = T.growthRate S + T.growthRate S') (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel X (T.joinShiftedUnit φ (S ⊓ S')) ≤
      T.rel X (T.joinShiftedUnit φ S) + T.rel X (T.joinShiftedUnit φ S') + T.rel B (S ⊔ S') :=
  (T.rel_triangle X (T.joinShiftedUnit φ S ⊓ T.joinShiftedUnit φ S') _).trans
    (add_le_add (rel_inf_le_add3 _ _ _) (rel_inf_shifted_le_rel_sup h h' hB rk hφ))

theorem mul_rank_sub_le_rel_add_rel_sup (h' : T.isIntegralSaturated S') (hB : T.isIntegralSaturated B) (le : S' ≤ B) (hφ : 0 ≤ φ) (S : T.Sub ι) :
    ENNReal.ofReal (φ * (T.growthRate B - T.growthRate S')) ≤ T.rel S (T.joinShiftedUnit φ S') + T.rel B (S ⊔ S') := by
  have e := rel_shift_unit_split le φ
  rw [rel_tensorPow hB hφ, rel_tensorPow h' hφ] at e
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_growthRate_nonneg hφ _), tsub_le_iff_right, e]
  refine add_le_add ((T.rel_triangle B (S ⊔ S') _).trans_eq ?_) le_rfl
  rw [sup_comm S S', T.rel_sup_eq_right_of_le (C := T.joinShiftedUnit φ S') le_sup_left, add_comm]

end AuxiliaryTheory.LocalRelations
