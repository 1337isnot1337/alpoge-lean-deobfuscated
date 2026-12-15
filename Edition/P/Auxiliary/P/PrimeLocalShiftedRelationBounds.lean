/- Reading edition
Bounds the shifted local relation above and below by the scaled global relation and
controls join and meet errors by summable logarithmically weighted prime defects.
-/

module

public import P.Auxiliary.F.FrobeniusLiftsAndPrimeDefects
import P.Auxiliary.L.LocalHeightsAndReductionOfBoxSums
import P.Auxiliary.S.ShiftedUnitRelationInequalities

@[expose] public section

open scoped ENNReal

noncomputable section

namespace AuxiliaryTheory.LocalRelations
open ValuedLattice

variable {A : ArithmeticModel} {ι : Type} [Fintype ι] (ℓ : Nat.Primes) {U U' : A.M.Sub ι} {φ : ℝ}

abbrev localShiftedRel (φ : ℝ) (U U' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.transferMap ℓ U) ((A.pl ℓ).T.joinShiftedUnit φ (A.transferMap ℓ U'))).toReal

private theorem isIntegralSaturated_frobeniusLift (U : A.M.Sub ι) : (A.pl ℓ).T.isIntegralSaturated (A.transferMap ℓ U) := (A.pure2 ℓ U).1

private theorem local_shifted_rel_ne_top (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) :
    (A.pl ℓ).T.rel (A.transferMap ℓ U) ((A.pl ℓ).T.joinShiftedUnit φ (A.transferMap ℓ U')) ≠ ∞ :=
  rel_shifted_unit_ne_top (isIntegralSaturated_frobeniusLift ℓ U).2.1 hφ _

private theorem local_join_defect_ne_top (d : DegreeTheory A) (h : A.Generated U) (h' : A.Generated U') :
    (A.pl ℓ).T.rel (A.transferMap ℓ (U ⊔ U')) (A.transferMap ℓ U ⊔ A.transferMap ℓ U') ≠ ∞ := by
  classical
  rw [← ArithmeticModel.localTau_add_eq_rel_lift_sup]
  exact ArithmeticModel.extendedLocalDefect_ne_top ℓ (d.summable _ _ (ArithmeticModel.generated_direct_sum h h'))

theorem summable_log_mul_join_defect (d : DegreeTheory A) (h : A.Generated U) (h' : A.Generated U') :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.localJoinDefect ℓ U U' := by
  classical
  simp only [ArithmeticModel.joinDefect_eq_localDefect]
  exact ArithmeticModel.summable_log_mul_localDefect (d.summable _ _ (ArithmeticModel.generated_direct_sum h h'))

theorem localShiftedRel_le_mul_rel (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) : localShiftedRel ℓ φ U U' ≤ φ * rel U U' := by
  have le := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (FiniteRankModel.rel_ne_top U U'))
    ((A.placeEmbedding ℓ).rel_le_mul_growth_rate_sub_inf U U' hφ)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hφ, FiniteRankModel.rel_toReal] at le

theorem localShiftedRel_triangle (hφ : 0 ≤ φ) (U U' uDoublePrime : A.M.Sub ι) :
    localShiftedRel ℓ φ U uDoublePrime ≤ localShiftedRel ℓ φ U U' + localShiftedRel ℓ φ U' uDoublePrime :=
  ENNReal.toReal_le_add (rel_shifted_unit_triangle φ _ _ _) (local_shifted_rel_ne_top ℓ hφ U U') (local_shifted_rel_ne_top ℓ hφ U' uDoublePrime)

private theorem toReal_le_add_add {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem localShiftedRel_sup_le (d : DegreeTheory A) (hφ : 0 ≤ φ) (h : A.Generated U) (h' : A.Generated U') (V : A.M.Sub ι) :
    localShiftedRel ℓ φ (U ⊔ U') V ≤ localShiftedRel ℓ φ U V + localShiftedRel ℓ φ U' V + A.localJoinDefect ℓ U U' :=
  toReal_le_add_add (rel_le_add_add_rel_sup _ _ _ _) (local_shifted_rel_ne_top ℓ hφ U V) (local_shifted_rel_ne_top ℓ hφ U' V) (local_join_defect_ne_top ℓ d h h')

theorem localShiftedRel_inf_right_le (d : DegreeTheory A) (hφ : 0 ≤ φ) (h : A.Generated U) (h' : A.Generated U') (V : A.M.Sub ι) :
    localShiftedRel ℓ φ V (U ⊓ U') ≤ localShiftedRel ℓ φ V U + localShiftedRel ℓ φ V U' + A.localJoinDefect ℓ U U' := by
  refine toReal_le_add_add ?_ (local_shifted_rel_ne_top ℓ hφ V U) (local_shifted_rel_ne_top ℓ hφ V U') (local_join_defect_ne_top ℓ d h h')
  rw [ArithmeticModel.lift_inf2]
  refine rel_shifted_inf_le_add_add (isIntegralSaturated_frobeniusLift ℓ U) (isIntegralSaturated_frobeniusLift ℓ U') (isIntegralSaturated_frobeniusLift ℓ _) ?_ hφ _
  simp only [← ArithmeticModel.lift_inf2, (A.pure2 ℓ _).2, FiniteRankModel.dim_sup_add_dim_inf]

theorem mul_rel_le_localShiftedRel_add_defect (d : DegreeTheory A) (hφ : 0 ≤ φ) (h : A.Generated U) (h' : A.Generated U') :
    φ * rel U U' ≤ localShiftedRel ℓ φ U U' + A.localJoinDefect ℓ U U' := by
  have le := ENNReal.toReal_le_add (mul_rank_sub_le_rel_add_rel_sup (isIntegralSaturated_frobeniusLift ℓ U') (isIntegralSaturated_frobeniusLift ℓ (U ⊔ U')) ((A.transferMap ℓ).mono le_sup_right) hφ _)
    (local_shifted_rel_ne_top ℓ hφ U U') (local_join_defect_ne_top ℓ d h h')
  rwa [(A.pure2 ℓ _).2, (A.pure2 ℓ _).2, ← FiniteRankModel.val_eq_dim, ← FiniteRankModel.val_eq_dim, ← rel_eq_val_sup_sub,
    ENNReal.toReal_ofReal (mul_nonneg hφ (rel_nonneg U U'))] at le

end AuxiliaryTheory.LocalRelations
