/- Reading edition
Recentres the middle piece by an integer shift and translates the outer piece back,
proving they recombine to the original, remain comparable, stay bounded and split heights
additively.
-/

module

public import P.Auxiliary.C.ClampAndFoldDecompositionOfFiltrations
public import P.Auxiliary.H.HeightPairingAdditivityDefects
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.UnitIntervalModel
open MetricCone Filtration2

section Shift
variable {L : Type*} [CompleteValuedLattice L] (a : ℝ) (k : ℝ≥0) (y : Filtration2 L)

def shift : ℤ := ⌊(mid a k y).mean2⌋

def centeredMid : Filtration2 L := (mid a k y).translate2 (-shift a k y : ℤ)

def shiftedOuter : Filtration2 L := (combined_hypotheses a k y).translate2 (shift a k y)

theorem outer_box_centered_eq : shiftedOuter a k y ⊞₂ centeredMid a k y = y := by
  rw [shiftedOuter, centeredMid, box_translate_left, box_comm (combined_hypotheses a k y), box_translate_left, translate2_translate2,
    box_comm, outer_add_mid]
  simp

theorem outer_centered_comparable : StepsComparable (shiftedOuter a k y) (centeredMid a k y) :=
  (steps_from_outer.translate2 _).comparable_of_steps_from (steps_from_mid.translate2 _)

variable (hm : AuxiliaryTheory.mass2 L = 1)
include hm

theorem abs_firstMoment_centeredMid_le_one : |(centeredMid a k y).mean2| ≤ 1 := by
  have h₀ := Int.floor_le (mid a k y).mean2
  have h₁ := Int.lt_floor_add_one (mid a k y).mean2
  rw [centeredMid, degree_translate, hm, abs_le, shift]
  push_cast
  constructor <;> linarith

theorem abs_shift_le : |(shift a k y : ℝ)| ≤ k + 1 := by
  have hw := abs_le.1 (FiltrationApproximation.abs_first_moment_le_of_bounded hm
    (mid_bounded (a := a) (k := k) (y := y)) k.coe_nonneg)
  have h₀ := Int.floor_le (mid a k y).mean2
  have h₁ := Int.lt_floor_add_one (mid a k y).mean2
  rw [abs_le, shift]
  constructor <;> linarith [hw.1, hw.2]

theorem centeredMid_bounded : (centeredMid a k y).SupportedIn (2 * k + 1) := by
  have := translate_bounded (mid_bounded (a := a) (k := k) (y := y)) (s := k + 1)
    (c := ((-shift a k y : ℤ) : ℝ)) (by simpa using abs_shift_le a k y hm)
  exact two_mul (k : ℝ) ▸ add_assoc (k : ℝ) k 1 ▸ this

theorem exists_bounded_near_shiftedOuter {v : Filtration2 L} {r : ℝ} (h : v.SupportedIn r) :
    ∃ w : Filtration2 L, w.SupportedIn (r + (2 * k + 1)) ∧ dist (shiftedOuter a k y) w ≤ dist y v := by
  refine ⟨(combined_hypotheses a k v).translate2 (shift a k y), ?_, ?_⟩
  · have := translate_bounded (outer_bounded (a := a) (k := k) h) (abs_shift_le a k y hm)
    convert this using 1
    ring
  · rw [shiftedOuter, dist_translate_translate]
    exact dist_outer_le y v

theorem dist_centeredMid_indicator_le {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (centeredMid a k y).center2 (t • indicator2 (y.step j)).center2 ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have unit : MetricCone.norm2 (indicator2 (y.step j)).center2 ≤ 1 := (norm_truncation_le hm _).trans <| by
    nlinarith [norm_indicator_sq (y.step j), (ValuedLattice.val_mono3 (le_top (a := y.step j))).trans_eq hm,
      (dist_nonneg : 0 ≤ MetricCone.norm2 (indicator2 (y.step j)))]
  have hAbsLe := Real.abs_le_sqrt (dist_mid_indicator_sq_le (y := y) h₀ h₁)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg, abs_of_nonneg dist_nonneg] at hAbsLe
  rw [centeredMid, truncation_translate hm]
  refine (dist_triangle _ ((k : ℝ≥0) • indicator2 (y.step j)).center2 _).trans
    (add_le_add ((dist_truncation_le hm _ _).trans hAbsLe) ?_)
  rw [truncation_smul, truncation_smul, MetricCone.dist_scale]
  exact mul_le_of_le_one_right (abs_nonneg _) unit

end Shift

section AdmissibleFamily
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem isIntegerStep_mid (h : LocalModels.IsIntegerStep y ρ) : LocalModels.IsIntegerStep (mid a k y) k := by
  refine LocalModels.IsIntegerStep.of_bounded (fun c => ?_) (by simpa using mid_bounded (a := a) (k := k) (y := y))
  have e : ((⌈c⌉ : ℤ) : ℝ) ≤ k ↔ c ≤ k := by exact_mod_cast Int.ceil_le
  simp only [step_mid, NNReal.coe_natCast, e, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]

theorem isIntegerStep_combined (h : LocalModels.IsIntegerStep y ρ) : LocalModels.IsIntegerStep (combined_hypotheses a k y) (ρ + k) := by
  refine LocalModels.IsIntegerStep.of_bounded (fun c => ?_) (by simpa using outer_bounded (a := a) (k := k) h.bounded2)
  have e : ((⌈c⌉ : ℤ) : ℝ) ≤ a ↔ c ≤ a := by exact_mod_cast Int.ceil_le (z := a)
  simp only [step_outer, NNReal.coe_natCast, e]
  split_ifs
  · exact h.1 c
  · rw [h.1, Int.ceil_add_natCast, Int.cast_add, Int.cast_natCast]

theorem isIntegerStep_centeredMid (hm : AuxiliaryTheory.mass2 (M.Sub Unit) = 1) (h : LocalModels.IsIntegerStep y ρ) :
    LocalModels.IsIntegerStep (centeredMid a k y) (2 * k + 1) :=
  .of_bounded ((isIntegerStep_mid a k h).translate2 _).1 (by simpa using centeredMid_bounded (a : ℝ) (k : ℝ≥0) y hm)

theorem isIntegerStep_shiftedOuter (hm : AuxiliaryTheory.mass2 (M.Sub Unit) = 1) (h : LocalModels.IsIntegerStep y ρ) :
    LocalModels.IsIntegerStep (shiftedOuter a k y) (ρ + (2 * k + 1)) := by
  refine .of_bounded ((isIntegerStep_combined a k h).translate2 _).1 ?_
  rw [shiftedOuter]
  convert translate_bounded (outer_bounded (a := a) (k := k) h.bounded2)
    (abs_shift_le (a : ℝ) (k : ℝ≥0) y hm) using 1
  push_cast
  ring

end AdmissibleFamily

section EffectiveMixedShimuraModelForm
variable {R : GrowthScale} {S : FinitePlace2 R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)

theorem isFiniteBasic_centeredMid (h : S.A.isFiniteBasic y) : S.A.isFiniteBasic (centeredMid a k y) :=
  (h.of_step_range_subset steps_from_mid).translate2 _

theorem isFiniteBasic_shiftedOuter (h : S.A.isFiniteBasic y) : S.A.isFiniteBasic (shiftedOuter a k y) :=
  (h.of_step_range_subset steps_from_outer).translate2 _

theorem degree_split_additive (h : LocalModels.IsIntegerStep y ρ) :
    S.d.D (shiftedOuter a k y) + S.d.D (centeredMid a k y) = S.d.D y := by
  have hr := isIntegerStep_combined a k h
  have hw := isIntegerStep_mid a k h
  obtain ⟨hb, hs⟩ := FinitePlace2.box_steps_and_sum_of_comparable hr hw (steps_from_outer.comparable_of_steps_from steps_from_mid) S.d.deg
  rw [shiftedOuter, centeredMid, FiltrationApproximation.defect_translate, FiltrationApproximation.defect_translate]
  unfold DegreeTheory.D
  conv_rhs => rw [← outer_add_mid (a : ℝ) (k : ℝ≥0) y]
  rw [hr.integral_eq_sum _ S.d.deg_bot S.d.deg_top, hw.integral_eq_sum _ S.d.deg_bot S.d.deg_top,
    hb.integral_eq_sum _ S.d.deg_bot S.d.deg_top, hs]
  ring

theorem exists_step_degree_le_centered (fin : S.A.isFiniteBasic y) (h : LocalModels.IsIntegerStep y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (centeredMid a k y) := by
  let g (i : ℤ) := -S.d.deg ((mid (a : ℝ) (k : ℝ≥0) y).step i)
  obtain ⟨i, hi, hiMin⟩ := Finset.exists_min_image (Finset.Ioc 0 (k : ℤ)) g ⟨1, by simp; omega⟩
  simp only [Finset.mem_Ioc] at hi
  refine ⟨a + i, by omega, by omega, ?_⟩
  rw [centeredMid, FiltrationApproximation.defect_translate, DegreeTheory.D, (isIntegerStep_mid a k h).integral_eq_sum _ S.d.deg_bot
    S.d.deg_top, ← Finset.sum_neg_distrib]
  have top : (i : ℝ) ≤ k := by exact_mod_cast hi.2
  calc _ = ∑ _x ∈ Finset.Ioc 0 (k : ℤ), g i := by simp [g, step_mid, hi.1.not_ge, top]
    _ ≤ _ := Finset.sum_le_sum hiMin
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_left (by omega))
      fun x hx hx' => by simp at hx hx'; simp [g, step_mid, show x ≤ 0 by omega, S.d.deg_top]

end EffectiveMixedShimuraModelForm

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.UnitIntervalModel
