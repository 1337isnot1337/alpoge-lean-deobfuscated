/- Reading edition
Bounds local relation quantities attached to primes, proving finiteness, summability of
logarithmically weighted join defects, a triangle inequality, and estimates for joins and
meets of generated subspaces involving the join defect.
-/

module
public import P.Auxiliary.L.LocalMapDefectsAndReduction
import P.Auxiliary.L.LocalHeightsUnderMatrixOperations
import P.Auxiliary.S.ShiftedUnitRelationInequalitiesPart2

@[expose] public section

open scoped ENNReal

noncomputable section

namespace AuxiliaryTheory.LocalRelations
open ValuedLattice Closed2 RelShift

variable {A : ArithmeticModel} {ι : Type} [Fintype ι] (ℓ : Nat.Primes) {U U' : A.M.Sub ι} {φ : ℝ}

abbrev localShiftedRel (φ : ℝ) (U U' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.placeImage ℓ U) ((A.pl ℓ).T.joinShiftedUnit φ (A.placeImage ℓ U'))).toReal

variable {ℓ} in
private theorem rel_frobenius_lift_join_shifted_unit_ne_top (hφ : 0 ≤ φ) :
    (A.pl ℓ).T.rel (A.placeImage ℓ U) ((A.pl ℓ).T.joinShiftedUnit φ (A.placeImage ℓ U')) ≠ ∞ :=
  rel_shifted_unit_ne_top (A.pure2 ℓ U).1.2.1 hφ _

private theorem local_join_defect_ne_top (d : DegreeTheory A) (h : A.Generated U) (h' : A.Generated U') :
    (A.pl ℓ).T.rel (A.placeImage ℓ (U ⊔ U')) (A.placeImage ℓ U ⊔ A.placeImage ℓ U') ≠ ∞ := by
  classical
  rw [← ArithmeticModel.localTau_add_eq_rel_lift_sup]
  exact ArithmeticModel.extendedLocalDefect_ne_top ℓ (d.summable _ _ (ArithmeticModel.generated_direct_sum h h'))

theorem summable_log_mul_join_defect (d : DegreeTheory A) (h : A.Generated U) (h' : A.Generated U') :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.localJoinDefect ℓ U U' := by
  classical
  simp only [ArithmeticModel.joinDefect_eq_localDefect]
  exact ArithmeticModel.summable_log_mul_localDefect (d.summable _ _ (ArithmeticModel.generated_direct_sum h h'))

theorem localShiftedRel_le_mul_rel (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) : localShiftedRel ℓ φ U U' ≤ φ * rel U U' := by
  have nn : ∀ V : A.M.Sub ι, 0 ≤ φ * FiniteRankModel.size2 V := fun V => mul_nonneg hφ (CompleteValuedLattice.val_nonneg V)
  have e := congrArg ENNReal.toReal
    (rel_shift_unit_split ((A.placeImage ℓ).mono (inf_le_left (a := U) (b := U'))) φ)
  simp only [rel_shift_unit_eq_self_of_saturated (A.pure2 ℓ _).1 hφ, rel_self_shift_eq_mul_growthRate (A.pure2 ℓ _).1 hφ,
    (A.pure2 ℓ _).2, ENNReal.toReal_ofReal (nn _),
    ENNReal.toReal_add (rel_frobenius_lift_join_shifted_unit_ne_top (U' := U ⊓ U') hφ) ENNReal.ofReal_ne_top] at e
  have le : localShiftedRel ℓ φ U U' ≤ localShiftedRel ℓ φ U (U ⊓ U') := ENNReal.toReal_mono (rel_frobenius_lift_join_shifted_unit_ne_top hφ)
    ((A.pl ℓ).T.rel_anti_right _ (sup_le_sup_right ((A.placeImage ℓ).mono inf_le_right) _))
  show _ ≤ φ * (FiniteRankModel.size2 U - FiniteRankModel.size2 (U ⊓ U'))
  linarith

theorem localShiftedRel_triangle (hφ : 0 ≤ φ) (U U' targetSteps : A.M.Sub ι) :
    localShiftedRel ℓ φ U targetSteps ≤ localShiftedRel ℓ φ U U' + localShiftedRel ℓ φ U' targetSteps :=
  ENNReal.toReal_le_add (rel_shifted_unit_triangle φ _ _ _) (rel_frobenius_lift_join_shifted_unit_ne_top hφ) (rel_frobenius_lift_join_shifted_unit_ne_top hφ)

private theorem toReal_le_add_add {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞)
    (he : e ≠ ∞) : a.toReal ≤ b.toReal + c.toReal + e.toReal :=
  (ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he).trans_eq
    (by rw [ENNReal.toReal_add hb hc])

theorem localShiftedRel_sup_le (d : DegreeTheory A) (hφ : 0 ≤ φ) (h : A.Generated U) (h' : A.Generated U') (V : A.M.Sub ι) :
    localShiftedRel ℓ φ (U ⊔ U') V ≤ localShiftedRel ℓ φ U V + localShiftedRel ℓ φ U' V + A.localJoinDefect ℓ U U' :=
  toReal_le_add_add (rel_le_add_add_rel_sup _ _ _ _) (rel_frobenius_lift_join_shifted_unit_ne_top hφ) (rel_frobenius_lift_join_shifted_unit_ne_top hφ)
    (local_join_defect_ne_top ℓ d h h')

theorem localShiftedRel_inf_right_le (d : DegreeTheory A) (hφ : 0 ≤ φ) (h : A.Generated U) (h' : A.Generated U') (V : A.M.Sub ι) :
    localShiftedRel ℓ φ V (U ⊓ U') ≤ localShiftedRel ℓ φ V U + localShiftedRel ℓ φ V U' + A.localJoinDefect ℓ U U' := by
  have key := rel_shifted_inf_le_add_add (A.pure2 ℓ U).1 (A.pure2 ℓ U').1 (A.pure2 ℓ (U ⊔ U')).1
    (by simp only [← ArithmeticModel.lift_inf2, (A.pure2 ℓ _).2, FiniteRankModel.dim_sup_add_dim_inf]) hφ (A.placeImage ℓ V)
  rw [← ArithmeticModel.lift_inf2] at key
  exact toReal_le_add_add key (rel_frobenius_lift_join_shifted_unit_ne_top hφ) (rel_frobenius_lift_join_shifted_unit_ne_top hφ) (local_join_defect_ne_top ℓ d h h')

theorem mul_rel_le_localShiftedRel_add_defect (d : DegreeTheory A) (hφ : 0 ≤ φ) (h : A.Generated U) (h' : A.Generated U') :
    φ * rel U U' ≤ localShiftedRel ℓ φ U U' + A.localJoinDefect ℓ U U' := by
  have key := mul_rank_sub_le_rel_add_rel_sup (A.pure2 ℓ U').1 (A.pure2 ℓ (U ⊔ U')).1 ((A.placeImage ℓ).mono le_sup_right)
    hφ (A.placeImage ℓ U)
  simp only [(A.pure2 ℓ _).2, ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.add_ne_top.2 ⟨rel_frobenius_lift_join_shifted_unit_ne_top hφ, local_join_defect_ne_top ℓ d h h'⟩)] at key
  show φ * (FiniteRankModel.size2 U - FiniteRankModel.size2 (U ⊓ U')) ≤ _
  exact (le_of_eq (by linear_combination -φ * FiniteRankModel.dim_sup_add_dim_inf U U')).trans
    (key.trans ENNReal.toReal_add_le)

end AuxiliaryTheory.LocalRelations
