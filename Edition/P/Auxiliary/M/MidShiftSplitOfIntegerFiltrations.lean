/- Reading edition
Splits y into centeredMid and shiftedOuter via an integer shift so their box sum
is y. For mass2 L = 1 it bounds shift, support, and indicator distance, and under
IsIntegerStep proves integer radii, degree additivity, and a step-degree bound.
-/

module

public import P.Auxiliary.W.WindowSplittingOfStepFiltrations
public import P.Auxiliary.C.ComparableStepsAndDegreeSupermodularity
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels.UnitIntervalModel
open MetricCone Filtration2

section Shift
variable {L : Type*} [CompleteValuedLattice L] (a : ℝ) (k : ℝ≥0) (y : Filtration2 L)

def shift : ℤ := ⌊(mid a k y).firstMoment⌋

def centeredMid : Filtration2 L := (mid a k y).translate2 (-shift a k y : ℤ)

def shiftedOuter : Filtration2 L := (outerFold a k y).translate2 (shift a k y)

theorem outer_box_centered_eq : shiftedOuter a k y ⊞₂ centeredMid a k y = y := by
  rw [shiftedOuter, centeredMid, box_translate_left, box_comm, box_translate_left, box_comm, outer_add_mid, translate2_translate2]
  simp

theorem outer_centered_comparable : StepsComparable (shiftedOuter a k y) (centeredMid a k y) :=
  (steps_from_outer.translate2 _).comparable_of_steps_from (steps_from_mid.translate2 _)

variable (hm : AuxiliaryTheory.mass2 L = 1)
include hm

theorem abs_firstMoment_centeredMid_le_one : |(centeredMid a k y).firstMoment| ≤ 1 := by
  rw [centeredMid, firstMoment_translate, hm, shift, abs_le]
  push_cast
  constructor <;> linarith [Int.floor_le (mid a k y).firstMoment, Int.lt_floor_add_one (mid a k y).firstMoment]

theorem abs_shift_le : |(shift a k y : ℝ)| ≤ k + 1 := by
  have mean := abs_le.1 (FiltrationApproximation.abs_first_moment_le_of_bounded hm (mid_bounded (a := a) (k := k) (y := y)) k.coe_nonneg)
  rw [shift, abs_le]
  constructor <;> linarith [Int.floor_le (mid a k y).firstMoment, Int.lt_floor_add_one (mid a k y).firstMoment]

theorem centeredMid_bounded : (centeredMid a k y).SupportedIn (2 * k + 1) :=
  (translate_bounded mid_bounded (by simpa only [Int.cast_neg, abs_neg] using abs_shift_le a k y hm)).mono
    (by linarith)

theorem exists_bounded_near_shiftedOuter {v : Filtration2 L} {r : ℝ} (h : v.SupportedIn r) :
    ∃ w : Filtration2 L, w.SupportedIn (r + (2 * k + 1)) ∧ dist (shiftedOuter a k y) w ≤ dist y v :=
  ⟨(outerFold a k v).translate2 (shift a k y), (translate_bounded (outer_bounded h) (abs_shift_le a k y hm)).mono (by linarith),
    (dist_translate_translate _ _ _).trans_le (dist_outer_le y v)⟩

theorem dist_centeredMid_indicator_le {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (centeredMid a k y).centerByFirstMoment (t • indicator2 (y.step j)).centerByFirstMoment ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have hMidDist : dist (mid a k y) (k • indicator2 (y.step j)) ≤ k * √(val (y.step a) - val (y.step (a + k))) := by
    have root := Real.le_sqrt_of_sq_le (dist_mid_indicator_sq_le (y := y) h₀ h₁)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg] at root
  have one : MetricCone.norm2 (indicator2 (y.step j)) ≤ 1 :=
    (sq_le_one_iff₀ (normOf_nonneg _)).1 ((norm_indicator_sq _).trans_le ((val_le_total _).trans_eq hm))
  have hSmulDist : dist (k • indicator2 (y.step j)) (t • indicator2 (y.step j)) ≤ |(k : ℝ) - t| :=
    (dist_scale k t _).trans_le (mul_le_of_le_one_right (abs_nonneg _) one)
  rw [centeredMid, centerByFirstMoment_translate hm]
  exact (dist_centerByFirstMoment_le hm _ _).trans ((dist_triangle _ _ _).trans (add_le_add hMidDist hSmulDist))
end Shift

section AdmissibleFamily
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

private theorem ceil_cast_le_iff (c : ℝ) (n : ℤ) : ((⌈c⌉ : ℤ) : ℝ) ≤ n ↔ c ≤ n := by exact_mod_cast Int.ceil_le

theorem isIntegerStep_mid (h : LocalModels.IsIntegerStep y ρ) : LocalModels.IsIntegerStep (mid a k y) k := by
  refine .of_bounded (fun c => ?_) mid_bounded
  have low := ceil_cast_le_iff c 0
  have high := ceil_cast_le_iff c k
  push_cast at low high
  simp only [step_mid, NNReal.coe_natCast, low, high]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]

theorem isIntegerStep_outerFold (h : LocalModels.IsIntegerStep y ρ) : LocalModels.IsIntegerStep (outerFold a k y) (ρ + k) := by
  refine .of_bounded (fun c => ?_) ((outer_bounded h.bounded2).mono (by simp))
  simp only [step_outer, NNReal.coe_natCast, ceil_cast_le_iff, ← h.1 c]
  rw [h.1 (c + k), Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]

private theorem shift_natAbs_le (hm : AuxiliaryTheory.mass2 (M.Sub Unit) = 1) (y : M.F) : (shift a k y).natAbs ≤ k + 1 := by
  have := abs_shift_le a k y hm
  rw [← Int.cast_abs, ← Nat.cast_natAbs, NNReal.coe_natCast] at this
  exact_mod_cast this

theorem isIntegerStep_centeredMid (hm : AuxiliaryTheory.mass2 (M.Sub Unit) = 1) (h : LocalModels.IsIntegerStep y ρ) : LocalModels.IsIntegerStep (centeredMid a k y) (2 * k + 1) :=
  ((isIntegerStep_mid a k h).translate2 _).of_le2 (by have := shift_natAbs_le a k hm y; omega)

theorem isIntegerStep_shiftedOuter (hm : AuxiliaryTheory.mass2 (M.Sub Unit) = 1) (h : LocalModels.IsIntegerStep y ρ) :
    LocalModels.IsIntegerStep (shiftedOuter a k y) (ρ + (2 * k + 1)) :=
  ((isIntegerStep_outerFold a k h).translate2 _).of_le2 (by have := shift_natAbs_le a k hm y; omega)
end AdmissibleFamily

section FiniteBasicPieces
variable {R : GrowthScale} {S : AdmissibleModelData R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem isFiniteBasic_centeredMid (h : S.A.isFiniteBasic y) : S.A.isFiniteBasic (centeredMid a k y) := h.of_step_range_subset (steps_from_mid.translate2 _)

theorem isFiniteBasic_shiftedOuter (h : S.A.isFiniteBasic y) : S.A.isFiniteBasic (shiftedOuter a k y) := h.of_step_range_subset (steps_from_outer.translate2 _)

theorem degree_split_additive (h : LocalModels.IsIntegerStep y ρ) : S.d.D (shiftedOuter a k y) + S.d.D (centeredMid a k y) = S.d.D y := by
  have hOuterStep := isIntegerStep_shiftedOuter a k (FiltrationApproximation.mass_eq_one S.A) h
  have hMidStep := isIntegerStep_centeredMid a k (FiltrationApproximation.mass_eq_one S.A) h
  obtain ⟨hBoxStep, sum⟩ := AdmissibleModelData.box_steps_and_sum_of_comparable hOuterStep hMidStep (outer_centered_comparable _ _ y) S.d.deg
  rw [← hBoxStep.integral_eq_sum _ S.d.deg_bot S.d.deg_top, ← hOuterStep.integral_eq_sum _ S.d.deg_bot S.d.deg_top,
    ← hMidStep.integral_eq_sum _ S.d.deg_bot S.d.deg_top, outer_box_centered_eq] at sum
  simp only [DegreeTheory.D, sum, neg_add]

theorem exists_step_degree_le_centered (fin : S.A.isFiniteBasic y) (h : LocalModels.IsIntegerStep y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (centeredMid a k y) := by
  obtain ⟨j, hj, hMaxDeg⟩ := (Finset.Ioc a (a + k)).exists_max_image (fun j : ℤ => S.d.deg (y.step j))
    ⟨a + k, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
  refine ⟨j, (Finset.mem_Ioc.1 hj).1, (Finset.mem_Ioc.1 hj).2, ?_⟩
  have flat : S.d.D ((k : ℝ≥0) • indicator2 (y.step j)) = k * -S.d.deg (y.step j) := by
    rw [← S.d.D_boolIndicator, ← NNReal.coe_natCast, ← S.d.D_smul_translate _ 0, Filtration2.translate_zero]
  rw [← flat, centeredMid, FiltrationApproximation.defect_translate]
  refine neg_le_neg (integral_mono (S.d.integrable_deg_step (fin.of_step_range_subset steps_from_mid))
    (S.d.integrable_deg_step ((ArithmeticModel.isFiniteBasic.indicator2 (fin.2 _)).smul _)) fun c => ?_)
  simp only [step_mid, step_smul_indicator, NNReal.coe_natCast]
  split_ifs with c₀ c₁
  · exact le_rfl
  · rw [h.1 (a + c), Int.ceil_intCast_add]
    refine hMaxDeg _ (Finset.mem_Ioc.2 ⟨?_, ?_⟩)
    · linarith [Int.ceil_pos.2 (not_le.1 c₀)]
    · linarith [Int.ceil_le.2 (show c ≤ (k : ℤ) by exact_mod_cast c₁)]
  · exact le_rfl
end FiniteBasicPieces

end AuxiliaryTheory.GrowthScaleModels.UnitIntervalModel
