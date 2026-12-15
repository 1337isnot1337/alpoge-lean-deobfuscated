/- Reading edition
Constructs a nonsingular Weierstrass model over ℚ(j) when j differs from 0 and 1728, and
proves its invariant generates that field.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open ArithmeticResults StatementData NumberField Module Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [CharZero F]

abbrev jField (W : WeierstrassCurve F) : IntermediateField ℚ F :=
  IntermediateField.adjoin ℚ {jInv2 W}

noncomputable def jFieldModel (W : WeierstrassCurve F) : WeierstrassCurve (jField W) :=
  WeierstrassCurve.ofJNe0Or1728 ⟨jInv2 W, IntermediateField.mem_adjoin_simple_self ℚ (jInv2 W)⟩

private noncomputable abbrev jInField (W : WeierstrassCurve F) : jField W :=
  ⟨jInv2 W, IntermediateField.mem_adjoin_simple_self ℚ (jInv2 W)⟩

private lemma j_in_field_ne_zero {W : WeierstrassCurve F} (hMaxPoint2 : jInv2 W ≠ 0) : jInField W ≠ 0 := by
  intro h
  exact hMaxPoint2 (congrArg Subtype.val h)

private lemma j_in_field_sub_1728_ne_zero {W : WeierstrassCurve F} (hj₁ : jInv2 W ≠ 1728) :
    jInField W - 1728 ≠ 0 := by
  intro h
  apply hj₁
  have h' := congrArg (algebraMap (jField W) F) h
  rwa [map_sub, map_ofNat, map_zero, sub_eq_zero] at h'

private lemma j_inv_j_field_model {W : WeierstrassCurve F} (hMaxPoint2 : jInv2 W ≠ 0) (hj₁ : jInv2 W ≠ 1728) :
    jInv2 (jFieldModel W) = jInField W := by
  have h₀ := j_in_field_ne_zero hMaxPoint2
  have h₁ := j_in_field_sub_1728_ne_zero hj₁
  rw [jInv2, jFieldModel, WeierstrassCurve.ofJNe0Or1728_c₄, WeierstrassCurve.ofJNe0Or1728_Δ]
  field_simp

theorem j_field_model_disc_ne_zero {W : WeierstrassCurve F} (hMaxPoint2 : jInv2 W ≠ 0) (hj₁ : jInv2 W ≠ 1728) :
    (jFieldModel W).Δ ≠ 0 := by
  rw [jFieldModel, WeierstrassCurve.ofJNe0Or1728_Δ]
  exact mul_ne_zero (pow_ne_zero _ (j_in_field_ne_zero hMaxPoint2)) (pow_ne_zero _ (j_in_field_sub_1728_ne_zero hj₁))

theorem algebra_map_j_inv_j_field_model {W : WeierstrassCurve F} (hMaxPoint2 : jInv2 W ≠ 0) (hj₁ : jInv2 W ≠ 1728) :
    algebraMap (jField W) F (jInv2 (jFieldModel W)) = jInv2 W := by
  rw [j_inv_j_field_model hMaxPoint2 hj₁]
  rfl

theorem adjoin_j_inv_j_field_model_eq_top {W : WeierstrassCurve F} (hMaxPoint2 : jInv2 W ≠ 0) (hj₁ : jInv2 W ≠ 1728) :
    IntermediateField.adjoin ℚ {jInv2 (jFieldModel W)} = (⊤ : IntermediateField ℚ (jField W)) := by
  apply IntermediateField.map_injective (jField W).val
  rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  have h : (jField W).val (jInv2 (jFieldModel W)) = jInv2 W := algebra_map_j_inv_j_field_model hMaxPoint2 hj₁
  rw [h]

theorem j_field_finrank_le [NumberField F] (W : WeierstrassCurve F) :
    finrank ℚ (jField W) ≤ finrank ℚ F :=
  Submodule.finrank_le (jField W).toSubalgebra.toSubmodule

end ArithmeticResults.DegreeTheory
