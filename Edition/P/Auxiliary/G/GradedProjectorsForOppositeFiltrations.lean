/- Reading edition
Constructs complementary step projectors for bounded opposite filtrations, decomposes the
identity into orthogonal graded projectors, and characterizes cell splitting by projector
invariance.
-/

module

public import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds
public import P.Auxiliary.E.EndomorphismImagesAndDimensionBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.OppositeSplitting
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {z z' : M.F} {R : ℕ}

theorem step_eq_top_of_le_neg_radius (hz : IsIntegerStep z R) {m : ℤ} (hm : m ≤ -R) : z.step m = ⊤ :=
  top_le_iff.1 (hz.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem step_eq_bot_of_radius_lt (hz : IsIntegerStep z R) {m : ℤ} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans hz.2.2.le)

theorem iSup_step_gt_neg_eq_step_ceil (hz : IsIntegerStep z R) (a : ℝ) : ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    refine z.anti (Int.cast_le.2 ?_)
    have : -⌈a⌉ < ⌈b⌉ := Int.lt_ceil.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])
    omega
  · rw [Set.mem_Ioi]
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem half_integer_mass_zero_and_step_eq (hz : IsIntegerStep z R) (m : ℤ) : z.extendedGroupLaw {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have ceil : ⌈(m : ℝ) - 1 / 2⌉ = m := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  have step : z.step (m - 1 / 2) = z.step m := by rw [hz.1, ceil]
  refine ⟨measure_mono_null (t := Set.Ici ((m : ℝ) - 1 / 2) \ Set.Ici m) ?_ ?_, step⟩
  · rintro _ rfl
    exact ⟨le_rfl, by simp⟩
  · rw [← measureReal_eq_zero_iff, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      Filtration2.distribution_Ici, Filtration2.distribution_Ici, step, sub_self]

variable (h : Filtration2.IsOpposite z z') (hz : IsIntegerStep z R)
include h hz

theorem isCompl_step_one_sub_ceil (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) :=
  iSup_step_gt_neg_eq_step_ceil hz a ▸ h.symm.isCompl_step_iSup_gt a

theorem boundedBy_opposite : IsIntegerStep z' R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have h₁ := FiniteRankModel.dim_add_eq_mass_of_isCompl (isCompl_step_one_sub_ceil h hz a)
    have h₂ := FiniteRankModel.dim_add_eq_mass_of_isCompl (isCompl_step_one_sub_ceil h hz (⌈a⌉ : ℤ))
    rw [Int.ceil_intCast] at h₂
    exact (ValuedLattice.eq_of_le_of_val_le (z'.anti (Int.le_ceil a)) (by rw [FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim]; linarith)).symm
  · have := isCompl_step_one_sub_ceil h hz (-R : ℤ)
    rw [Int.ceil_intCast, step_eq_bot_of_radius_lt hz (by omega)] at this
    simpa using eq_top_of_isCompl_bot this
  · have := isCompl_step_one_sub_ceil h hz (R + 1 : ℤ)
    rw [Int.ceil_intCast, step_eq_top_of_le_neg_radius hz (by omega)] at this
    simpa using eq_bot_of_isCompl_top this

theorem isCompl_step_one_sub (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := isCompl_step_one_sub_ceil h hz (1 - m : ℤ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

omit h hz in
structure SplitData (z z' : M.F) (R : ℕ) (e : ℤ → M.toSubmoduleModel.endomorphismAlgebra) : Prop where
  of_equiv2 : Filtration2.IsOpposite z z'
  int : IsIntegerStep z R
  idem : ∀ m, e m * e m = e m
  commutant_bound_of_pow_sub : ∀ m : ℤ, mapEnd (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, mapEnd (1 - e m) ⊤ = z'.step (1 - m : ℤ)

theorem exists_stepProjectors : ∃ e, SplitData z z' R e := by
  choose e idem commutant_bound_of_pow_sub ker using fun m => exists_projector_of_isCompl (isCompl_step_one_sub h hz m)
  exact ⟨e, h, hz, idem, commutant_bound_of_pow_sub, ker⟩

omit h hz
def leadingCoefficientSpace (e : ℤ → M.toSubmoduleModel.endomorphismAlgebra) (m : ℤ) : M.toSubmoduleModel.endomorphismAlgebra := e m - e (m + 1)

namespace SplitData
variable {e : ℤ → M.toSubmoduleModel.endomorphismAlgebra} (c : SplitData z z' R e)
include c

theorem one_sub_projector_idempotent (m : ℤ) : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem range_one_sub_projector_succ (m : ℤ) : mapEnd (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem projector_mul_of_le {l m : ℤ} (hl : l ≤ m) : e l * e m = e m :=
  (endoMap_top_le_iff_mul_eq (c.idem l)).1 (by rw [c.commutant_bound_of_pow_sub, c.commutant_bound_of_pow_sub]; exact z.anti (Int.cast_le.2 hl))

theorem projector_mul_of_ge {l m : ℤ} (hl : l ≤ m) : e m * e l = e m := by
  have := (endoMap_top_le_iff_mul_eq (f := 1 - e l) (c.one_sub_projector_idempotent m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
  exact this.symm

theorem projector_eq_zero_of_radius_lt {m : ℤ} (hm : (R : ℤ) < m) : e m = 0 :=
  endoMap_top_eq_bot_iff.1 ((c.commutant_bound_of_pow_sub m).trans (step_eq_bot_of_radius_lt c.int hm))

theorem projector_eq_one_of_le_neg_radius {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (endoMap_top_eq_bot_iff.1 ((c.ker m).trans (step_eq_bot_of_radius_lt (boundedBy_opposite c.of_equiv2 c.int) (by omega))))).symm

theorem projector_mul_graded_of_le {l m : ℤ} (hl : l ≤ m) : e l * leadingCoefficientSpace e m = leadingCoefficientSpace e m := by
  rw [leadingCoefficientSpace, mul_sub, c.projector_mul_of_le hl, c.projector_mul_of_le (by omega)]

theorem projector_mul_graded_of_gt {l m : ℤ} (hl : m < l) : e l * leadingCoefficientSpace e m = 0 := by
  rw [leadingCoefficientSpace, mul_sub, c.projector_mul_of_ge hl.le, c.projector_mul_of_ge (by omega), sub_self]

theorem graded_mul_projector_of_ge {l m : ℤ} (hl : l ≤ m) : leadingCoefficientSpace e m * e l = leadingCoefficientSpace e m := by
  rw [leadingCoefficientSpace, sub_mul, c.projector_mul_of_ge hl, c.projector_mul_of_ge (by omega)]

theorem graded_mul_projector_of_lt {l m : ℤ} (hl : m < l) : leadingCoefficientSpace e m * e l = 0 := by
  rw [leadingCoefficientSpace, sub_mul, c.projector_mul_of_le hl.le, c.projector_mul_of_le (by omega), sub_self]

theorem gradedProjector_idempotent (m : ℤ) : leadingCoefficientSpace e m * leadingCoefficientSpace e m = leadingCoefficientSpace e m := by
  rw [leadingCoefficientSpace.eq_1 e m, sub_mul, ← leadingCoefficientSpace, c.projector_mul_graded_of_le le_rfl, c.projector_mul_graded_of_gt (by omega), sub_zero]

theorem gradedProjector_mul_eq_zero {l m : ℤ} (hl : l ≠ m) : leadingCoefficientSpace e l * leadingCoefficientSpace e m = 0 := by
  rw [leadingCoefficientSpace.eq_1 e l, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.projector_mul_graded_of_le hl.le, c.projector_mul_graded_of_le (by omega), sub_self]
  · rw [c.projector_mul_graded_of_gt hl, c.projector_mul_graded_of_gt (by omega), sub_self]

theorem sum_gradedProjector_eq_one : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, leadingCoefficientSpace e m = 1 := by
  have hPartialSumEq : ∀ n : ℤ, -(R : ℤ) - 1 ≤ n → ∑ m ∈ Finset.Icc (-(R : ℤ)) n, leadingCoefficientSpace e m = 1 - e (n + 1) := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, c.projector_eq_one_of_le_neg_radius (by omega), sub_self]
    | succ n hn ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), ih, leadingCoefficientSpace]
      abel
  rw [hPartialSumEq R (by omega), c.projector_eq_zero_of_radius_lt (by omega), sub_zero]

theorem range_gradedProjector (m : ℤ) : mapEnd (leadingCoefficientSpace e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have aux_space_eval : e m * (1 - e (m + 1)) = leadingCoefficientSpace e m := by rw [mul_sub, mul_one, c.projector_mul_of_le (by omega), leadingCoefficientSpace]
  rw [← c.commutant_bound_of_pow_sub, ← c.range_one_sub_projector_succ, inf_endoMap_top_eq_mul (c.idem m) (c.one_sub_projector_idempotent _), aux_space_eval]
  rw [aux_space_eval, sub_mul, one_mul, c.projector_mul_of_ge (by omega), leadingCoefficientSpace]

theorem range_le_iSup_graded_of_vanishing {f : M.toSubmoduleModel.endomorphismAlgebra} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → leadingCoefficientSpace e i * f = 0) :
    mapEnd f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (mapEnd (leadingCoefficientSpace e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.sum_gradedProjector_eq_one, Finset.sum_mul]
  refine endoMap_sum_le fun i _ => ?_
  by_cases hi : p i
  · exact (endoMap_mul_top_le _ _).trans (le_iSup₂_of_le i hi le_rfl)
  · rw [hf i hi, mapEnd_zero]
    exact bot_le

theorem step_eq_iSup_graded_ge (m : ℤ) : z.step m = ⨆ i ≥ m, (mapEnd (leadingCoefficientSpace e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.commutant_bound_of_pow_sub]
    exact c.range_le_iSup_graded_of_vanishing fun i hi => c.graded_mul_projector_of_lt (not_le.1 hi)
  · rw [c.range_gradedProjector]
    exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem opposite_step_eq_iSup_graded_le (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (mapEnd (leadingCoefficientSpace e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.range_one_sub_projector_succ]
    exact c.range_le_iSup_graded_of_vanishing fun i hi => by rw [mul_sub, mul_one, c.graded_mul_projector_of_ge (by omega), sub_self]
  · rw [c.range_gradedProjector]
    exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem isCellSplit_iff_projector_invariant (S : M.Sub Unit) : Filtration2.IsCellSplit z z' S ↔ ∀ m, S.mapEnd (e m) ≤ S := by
  simp only [c.of_equiv2.isCellSplit_iff, mapEnd_le_iff_split (c.idem _), c.commutant_bound_of_pow_sub, c.ker]
  refine ⟨fun hS m => ?_, fun hS a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · have := hS _ (half_integer_mass_zero_and_step_eq c.int m).1
    have hReflectedStepEq := (half_integer_mass_zero_and_step_eq (boundedBy_opposite c.of_equiv2 c.int) (1 - m)).2
    rwa [(half_integer_mass_zero_and_step_eq c.int m).2, show -((m : ℝ) - 1 / 2) = (1 - m : ℤ) - 1 / 2 by push_cast; ring, hReflectedStepEq] at this
  · refine (hS ⌈a⌉).le.trans (sup_le_sup (c.int.1 a ▸ le_rfl) (inf_le_inf_left S (z'.anti ?_)))
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem isCellSplit_iff (S : M.Sub Unit) : Filtration2.IsCellSplit z z' S ↔ ∀ m, S.mapEnd (leadingCoefficientSpace e m) ≤ S := by
  rw [c.isCellSplit_iff_projector_invariant]
  refine ⟨fun hS m => (endoMap_sub_le_sup _ _ S).trans (sup_le (hS _) (hS _)), fun hS m => ?_⟩
  rw [← mul_one (e m), ← c.sum_gradedProjector_eq_one, Finset.mul_sum]
  refine endoMap_sum_le fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.projector_mul_graded_of_le hi]
    exact hS i
  · rw [c.projector_mul_graded_of_gt hi, mapEnd_zero]
    exact bot_le
end SplitData

end LocalModels.OppositeSplitting
end AuxiliaryTheory
