/- Reading edition
For an integral filtration opposite to another, constructs idempotent endomorphisms with
steps as ranges and opposite steps as kernels, derives orthogonal graded projectors
summing to one, and characterizes cell splits.
-/

module
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.Auxiliary.E.EndomorphismImagesOfSubobjects

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.JointFiltration
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {z z' : M.F} {R : ℕ}

theorem step_eq_top_of_le_neg_radius (hz : IsIntegerStep z R) {m : ℤ} (hm : m ≤ -R) : z.step m = ⊤ :=
  top_unique (by rw [← hz.2.1]; exact z.anti (by exact_mod_cast hm))

theorem step_eq_bot_of_radius_lt (hz : IsIntegerStep z R) {m : ℤ} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  eq_bot_iff.2 (by rw [← hz.2.2]; exact z.anti (by exact_mod_cast Int.add_one_le_iff.2 hm))

theorem iSup_step_gt_neg_eq_step_ceil (hz : IsIntegerStep z R) (a : ℝ) : ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    exact z.anti (Int.cast_le.2 (Int.le_ceil_iff.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])))
  · exact Set.mem_Ioi.2 (by push_cast; linarith [Int.ceil_lt_add_one a])

theorem half_integer_mass_zero_and_step_eq (hz : IsIntegerStep z R) (m : ℤ) : z.extendedGroupLaw {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have hs : z.step (m - 1 / 2) = z.step m := by
    rw [hz.1]; congr 2; exact Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  refine ⟨?_, hs⟩
  have h0 : z.extendedGroupLaw.real (Set.Ico ((m : ℝ) - 1 / 2) m) = 0 := by
    rw [← Set.Ici_sdiff_Ici, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      Filtration2.distribution_Ici, Filtration2.distribution_Ici, hs, sub_self]
  rw [measureReal_eq_zero_iff] at h0
  exact measure_mono_null (Set.singleton_subset_iff.2
    (show (m : ℝ) - 1 / 2 ∈ Set.Ico ((m : ℝ) - 1 / 2) m from ⟨le_rfl, by linarith⟩)) h0

private theorem eq_of_le_of_isCompl_same {x y c : M.Sub Unit} (hxy : x ≤ y) (hx : IsCompl x c) (hy : IsCompl y c) : x = y := by
  have v := ValuedLattice.val_sup_add_val_inf2 x c
  have w := ValuedLattice.val_sup_add_val_inf2 y c
  rw [hx.sup_eq_top, hx.inf_eq_bot] at v
  rw [hy.sup_eq_top, hy.inf_eq_bot] at w
  exact hxy.eq_of_not_lt fun hlt => (ValuedLattice.strict hlt).ne (by linarith)

variable (h : Filtration2.IsOpposite z z') (hz : IsIntegerStep z R)
include h hz

theorem isCompl_step_one_sub_ceil (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) := by
  rw [← iSup_step_gt_neg_eq_step_ceil hz a]; exact h.symm.isCompl_step_iSup_gt a

theorem isCompl_step_one_sub (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := isCompl_step_one_sub_ceil h hz ((1 - m : ℤ) : ℝ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

theorem boundedBy_opposite : IsIntegerStep z' R := by
  refine ⟨fun a => (eq_of_le_of_isCompl_same (z'.anti (Int.le_ceil a))
    (by simpa using isCompl_step_one_sub_ceil h hz (⌈a⌉ : ℤ)) (isCompl_step_one_sub_ceil h hz a)).symm, ?_, ?_⟩
  · simpa [hz.2.2] using (isCompl_step_one_sub h hz (R + 1)).sup_eq_top
  · simpa [hz.2.1, add_comm] using (isCompl_step_one_sub h hz (-R)).inf_eq_bot

omit h hz in
structure SplitData (z z' : M.F) (R : ℕ) (e : ℤ → M.toSubmoduleModel.endomorphismAlgebra) : Prop where
  of_equiv2 : Filtration2.IsOpposite z z'
  int : IsIntegerStep z R
  idem : ∀ m, e m * e m = e m
  commutant_bound_of_pow_sub : ∀ m : ℤ, mapEnd (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, mapEnd (1 - e m) ⊤ = z'.step (1 - m : ℤ)

theorem exists_stepProjectors : ∃ e, SplitData z z' R e := by
  choose e he using fun m : ℤ => SubmoduleModel.exists_projector_of_isCompl (isCompl_step_one_sub h hz m)
  exact ⟨e, h, hz, fun m => (he m).1, fun m => (he m).2.1, fun m => (he m).2.2⟩

omit h hz
def leadingCoefficientSpace (e : ℤ → M.toSubmoduleModel.endomorphismAlgebra) (m : ℤ) : M.toSubmoduleModel.endomorphismAlgebra := e m - e (m + 1)

private theorem sum_Icc_gradedProjector_telescope (e : ℤ → M.toSubmoduleModel.endomorphismAlgebra) (a : ℤ) :
    ∀ n : ℕ, ∑ m ∈ Finset.Icc a (a + n), leadingCoefficientSpace e m = e a - e (a + n + 1)
  | 0 => by simp [leadingCoefficientSpace]
  | n + 1 => by
    rw [Nat.cast_succ, ← add_assoc, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
      Finset.sum_insert (by simp), sum_Icc_gradedProjector_telescope e a n, leadingCoefficientSpace]
    abel

namespace SplitData
variable {e : ℤ → M.toSubmoduleModel.endomorphismAlgebra} (c : SplitData z z' R e)
include c

theorem one_sub_projector_idempotent (m : ℤ) : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem range_one_sub_projector_succ (m : ℤ) : mapEnd (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem projector_mul_of_le {l m : ℤ} (hl : l ≤ m) : e l * e m = e m :=
  (SubmoduleModel.Sub.endoMap_top_le_iff_mul_eq (c.idem l)).1 (by rw [c.commutant_bound_of_pow_sub, c.commutant_bound_of_pow_sub]; exact z.anti (Int.cast_le.2 hl))

theorem projector_mul_of_ge {l m : ℤ} (hl : l ≤ m) : e m * e l = e m := by
  have H := (SubmoduleModel.Sub.endoMap_top_le_iff_mul_eq (f := 1 - e l) (c.one_sub_projector_idempotent m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  calc _ = (1 - e m) * (1 - e l) - (1 - e m - e l) := by noncomm_ring
    _ = e m := by rw [H]; abel

theorem projector_eq_zero_of_radius_lt {m : ℤ} (hm : (R : ℤ) < m) : e m = 0 :=
  SubmoduleModel.Sub.endoMap_top_eq_bot_iff.1 (by rw [c.commutant_bound_of_pow_sub]; exact step_eq_bot_of_radius_lt c.int hm)

theorem projector_eq_one_of_le_neg_radius {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (SubmoduleModel.Sub.endoMap_top_eq_bot_iff.1
    (by rw [c.ker]; exact step_eq_bot_of_radius_lt (boundedBy_opposite c.of_equiv2 c.int) (by omega)))).symm

theorem projector_mul_graded_of_le {l m : ℤ} (hl : l ≤ m) : e l * leadingCoefficientSpace e m = leadingCoefficientSpace e m := by
  rw [leadingCoefficientSpace, mul_sub, c.projector_mul_of_le hl, c.projector_mul_of_le (by omega : l ≤ m + 1)]

theorem projector_mul_graded_of_gt {l m : ℤ} (hl : m < l) : e l * leadingCoefficientSpace e m = 0 := by
  rw [leadingCoefficientSpace, mul_sub, c.projector_mul_of_ge hl.le, c.projector_mul_of_ge (by omega : m + 1 ≤ l), sub_self]

theorem graded_mul_projector_of_ge {l m : ℤ} (hl : l ≤ m) : leadingCoefficientSpace e m * e l = leadingCoefficientSpace e m := by
  rw [leadingCoefficientSpace, sub_mul, c.projector_mul_of_ge hl, c.projector_mul_of_ge (by omega : l ≤ m + 1)]

theorem graded_mul_projector_of_lt {l m : ℤ} (hl : m < l) : leadingCoefficientSpace e m * e l = 0 := by
  rw [leadingCoefficientSpace, sub_mul, c.projector_mul_of_le hl.le, c.projector_mul_of_le (by omega : m + 1 ≤ l), sub_self]

theorem gradedProjector_idempotent (m : ℤ) : leadingCoefficientSpace e m * leadingCoefficientSpace e m = leadingCoefficientSpace e m := by
  nth_rw 1 [leadingCoefficientSpace]
  rw [sub_mul, c.projector_mul_graded_of_le le_rfl, c.projector_mul_graded_of_gt (lt_add_one m), sub_zero]

theorem gradedProjector_mul_eq_zero {l m : ℤ} (hl : l ≠ m) : leadingCoefficientSpace e l * leadingCoefficientSpace e m = 0 := by
  rw [leadingCoefficientSpace, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.projector_mul_graded_of_le hl.le, c.projector_mul_graded_of_le (by omega), sub_self]
  · rw [c.projector_mul_graded_of_gt hl, c.projector_mul_graded_of_gt (by omega), sub_zero]

theorem sum_gradedProjector_eq_one : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, leadingCoefficientSpace e m = 1 := by
  have := sum_Icc_gradedProjector_telescope e (-R) (2 * R)
  rw [show -(R : ℤ) + ((2 * R : ℕ) : ℤ) = R by push_cast; ring] at this
  rw [this, c.projector_eq_one_of_le_neg_radius le_rfl, c.projector_eq_zero_of_radius_lt (by omega), sub_zero]

theorem range_gradedProjector (m : ℤ) : mapEnd (leadingCoefficientSpace e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have h1 : leadingCoefficientSpace e m = e m * (1 - e (m + 1)) := by
    rw [leadingCoefficientSpace, mul_sub, mul_one, c.projector_mul_of_le (by omega)]
  rw [← c.commutant_bound_of_pow_sub m, ← c.range_one_sub_projector_succ m, SubmoduleModel.Sub.inf_endoMap_top_eq_mul (c.idem m) (c.one_sub_projector_idempotent (m + 1)) ?_, ← h1]
  rw [mul_sub, sub_mul, mul_one, one_mul, c.projector_mul_of_le (by omega : m ≤ m + 1), c.projector_mul_of_ge (by omega : m ≤ m + 1)]

theorem range_le_iSup_graded_of_vanishing {f : M.toSubmoduleModel.endomorphismAlgebra} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → leadingCoefficientSpace e i * f = 0) :
    mapEnd f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (mapEnd (leadingCoefficientSpace e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.sum_gradedProjector_eq_one, Finset.sum_mul]
  refine SubmoduleModel.Sub.endoMap_sum_le fun i _ => ?_
  by_cases hp : p i
  · exact le_iSup₂_of_le i hp (SubmoduleModel.Sub.endoMap_mul_top_le _ _)
  · rw [hf i hp, SubmoduleModel.Sub.mapEnd_zero]; exact bot_le

theorem step_eq_iSup_graded_ge (m : ℤ) : z.step m = ⨆ i ≥ m, (mapEnd (leadingCoefficientSpace e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.commutant_bound_of_pow_sub m]; exact c.range_le_iSup_graded_of_vanishing fun i hi => c.graded_mul_projector_of_lt (not_le.1 hi)
  · rw [c.range_gradedProjector]; exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem opposite_step_eq_iSup_graded_le (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (mapEnd (leadingCoefficientSpace e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.range_one_sub_projector_succ m]
    exact c.range_le_iSup_graded_of_vanishing fun i hi => by rw [mul_sub, mul_one, c.graded_mul_projector_of_ge (by omega), sub_self]
  · rw [c.range_gradedProjector]; exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem isCellSplit_iff_projector_invariant (S : M.Sub Unit) : Filtration2.IsCellSplit z z' S ↔ ∀ m, S.mapEnd (e m) ≤ S := by
  have h' := boundedBy_opposite c.of_equiv2 c.int
  have key : ∀ m : ℤ, S.mapEnd (e m) ≤ S ↔ S = S ⊓ z.step m ⊔ S ⊓ z'.step (1 - m : ℤ) := fun m => by
    rw [SubmoduleModel.mapEnd_le_iff_split (c.idem m), c.commutant_bound_of_pow_sub, c.ker]
  simp only [key, c.of_equiv2.isCellSplit_iff]
  refine ⟨fun H m => ?_, fun H a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · obtain ⟨h0, hs⟩ := half_integer_mass_zero_and_step_eq c.int m
    have := H _ h0
    rwa [hs, h'.1, show ⌈-((m : ℝ) - 1 / 2)⌉ = 1 - m from
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩] at this
  · have := (H (1 - ⌈-a⌉)).le
    rw [sub_sub_cancel, ← h'.1] at this
    exact this.trans (sup_le_sup_right (inf_le_inf_left _
      (z.anti (by push_cast; linarith [Int.ceil_lt_add_one (-a)]))) _)

theorem isCellSplit_iff (S : M.Sub Unit) : Filtration2.IsCellSplit z z' S ↔ ∀ m, S.mapEnd (leadingCoefficientSpace e m) ≤ S := by
  rw [c.isCellSplit_iff_projector_invariant]
  refine ⟨fun H m => (SubmoduleModel.Sub.endoMap_sub_le_sup (e m) (e (m + 1)) S).trans (sup_le (H m) (H (m + 1))), fun H m => ?_⟩
  rw [← mul_one (e m), ← c.sum_gradedProjector_eq_one, Finset.mul_sum]
  refine SubmoduleModel.Sub.endoMap_sum_le fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.projector_mul_graded_of_le hi]; exact H i
  · rw [c.projector_mul_graded_of_gt hi, SubmoduleModel.Sub.mapEnd_zero]; exact bot_le
end SplitData

end LocalModels.JointFiltration
end AuxiliaryTheory
