/- Reading edition
Defines truncated digit weights and low points, computes their Gram pairings as min j j′
times a log-measure overlap, and relates window endpoints, splitting, and imported
orderings for level families.
-/

module
public import P.AuxiliaryBounds.W.WindowWeightsLogMeasure
public import P.AuxiliaryBounds.C.CoordinateTailsAndTaggedSlots
import P.AuxiliaryBounds.N.NestedWindowLevelComparison
import P.AuxiliaryBounds.L.LevelReductionAndLifting
import all P.AuxiliaryBounds.R.RowInterpolationOfLevelFunctions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.WindowConstruction
open _root_.AuxiliaryTheory
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def prefixWeight3 (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : WeightedSupportData W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : DigitFamily W n := digitWeightedSum D n (prefixWeight3 γ j)

theorem prefix_weight_admissible {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (j i : ℕ) : isAdmissibleWeight p (prefixWeight3 γ j i) := by
  unfold prefixWeight3
  split_ifs
  exacts [h, ExpansionData2.admissible_zero]

omit [Fact p.Prime] in
private theorem initial_digit_weights_mul (γ γ' : ℝ → ℝ≥0) (j j' i : ℕ) (μ : ℝ) :
    (prefixWeight3 γ j i μ * prefixWeight3 γ' j' i μ : ℝ) = if i < min j j' then (γ μ * γ' μ : ℝ) else 0 := by
  simp only [prefixWeight3, lt_min_iff]
  split_ifs <;> simp_all

variable {D : WeightedSupportData W} [W.IsDense] {E : SampleDomain → ZMod (p ^ n)}

theorem gram_image_translated_image (hp : 7 ≤ p) (hE : Uniform2 E) {γ γ' : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ')
    (hj : j ≤ n) :
    pairing2 (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * weightInner p γ γ' := by
  have hm : min j j' ≤ n := (min_le_left j j').trans hj
  have z : ∑ i ∈ Finset.Ico (min j j') n, ∫ μ, (prefixWeight3 γ j i μ * prefixWeight3 γ' j' i μ : ℝ) ∂logMeasure p = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [initial_digit_weights_mul, (Finset.mem_Ico.1 hi).1.not_gt, ↓reduceIte, integral_zero]
  rw [low, low, (weighted_digit_sum_add_smul_gram (prefix_weight_admissible h j) (prefix_weight_admissible h' j') 1 hE).2.2, D.measure_eq_log_measure (by omega),
    ← Finset.sum_range_add_sum_Ico _ hm, z, add_zero,
    Finset.sum_congr rfl (g := fun _ => weightInner p γ γ') fun i hi => by
      simp only [initial_digit_weights_mul, Finset.mem_range.1 hi, ↓reduceIte, weightInner],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem exists_opposite_orthogonal_on (D : WeightedSupportData W) (hE : Uniform2 E) :
    ∃ targetElement, Filtration2.IsOpposite (prefixPartitionSum W n E) targetElement ∧ ∀ y ∈ ExpansionData2.weightedDigitCone D E, Filtration2.CancelsOnSteps (prefixPartitionSum W n E) targetElement y := by
  obtain ⟨B, hB⟩ := hE.exists_signed_digit_expansion2
  obtain ⟨of_equiv2, -, -, eval_pairing_cancels, -⟩ := prefix_sum_opposite_and_cancellation (D := D) hE hB
  exact ⟨_, of_equiv2, fun _ ⟨γ, hγ, e⟩ => e ▸ eval_pairing_cancels γ hγ⟩

omit [W.IsDense] in
theorem low_mem_digit_sum_set {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (j : ℕ) : low D n γ j E ∈ ExpansionData2.weightedDigitCone D E :=
  ⟨prefixWeight3 γ j, prefix_weight_admissible h j, rfl⟩

section One
variable (h : PrimeCoordinates.WindowBounds p η l) (L : OrderedLevels D η l)
include h
theorem controlled_approx_level_up_low (hj : j ≤ n) (hE : Uniform2 E) :
    ControlledApprox (prefixPartitionSum W n E) ((L.G j).up n E) (low D n (windowWeight η l) j E) :=
  ((L.good j).up_properties_of_le h hj).2.2.2.2.2 E hE

theorem norm_from_zero_sq_eq_mul (hj : j ≤ n) (hE : Uniform2 E) : norm2 ((L.G j).up n E) ^ 2 = j * logWindowWidth η :=
  (L.good j).norm_sq_eq_weighted_step_sum h (FiniteBound.nondegenerate_reduce_of_le hj hE)

theorem gram_level_nonneg_of_fixed_by_stabilizer (hj : j ≤ n) (hE : Uniform2 E) {u : W.M.F} (hu : Invariant2 E u) :
    0 ≤ pairing2 ((L.G j).up n E) u :=
  gram_nonneg_of_le_self ((L.good j).up_properties_of_le h hj).1 ((L.good j).up_properties_of_le h hj).2.1 hE (hu.fixed_by_finite_coord_stabilizer hE.1)

theorem mul_dyadic_scale_le_gram_of_le (hj : j ≤ n) (hE : Uniform2 E) {y : DigitFamily W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * logWindowWidth η ≤ pairing2 ((L.G j).up n E) (y E) := by
  obtain ⟨hGoodPart, -, hGood, -⟩ := (L.good j).up_properties_of_le h hj
  simpa only [Function.id_comp, zero_mul, sub_zero, norm_from_zero_sq_eq_mul h L hj hE] using
    gram_lower_of_approx_shift (δ := 0) hGoodPart (ϱ := 1) (by simpa only [one_smul] using hGood) hE.1
      (f := id) hE (hy.perm_apply_eq_of_fixes_torsion hE) ((approx_le_iff_shift_invariant.1 (app_le_app_iff.1 le)) E hE)

theorem tagged_slot_index_pow_of_level_le_add (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    ExpansionData2.IsShiftCompatible ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (ExpansionData2.shift_compatible_one_iff_le.2 (OrderedLevels.up_le_up h L hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    refine fun E E' hEERel => ?_
    simpa using FiniteBound.lift_up_prime_shift_invariant h (L.good j') hj hG' hEERel

end One

section Two
variable (h : PrimeCoordinates.WindowBounds p η l) (h' : PrimeCoordinates.WindowBounds p η' l') (L : OrderedLevels D η l)
  (L' : OrderedLevels D η' l')
include h h'
theorem gram_levels_le_min_mul_log_inner (hj : j ≤ n) (hj' : j' ≤ n) (hE : Uniform2 E) :
    pairing2 ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * weightInner p (windowWeight η l) (windowWeight η' l') := by
  obtain ⟨targetElement, of_equiv2, eval_pairing_cancels⟩ := exists_opposite_orthogonal_on D hE
  rw [← gram_image_translated_image (D := D) h.hSevenLeP4 hE (is_admissible_weight_window_weight η l) (is_admissible_weight_window_weight η' l') hj]
  exact (gram_le_and_approx_box_of_approx of_equiv2 (eval_pairing_cancels _ (low_mem_digit_sum_set (is_admissible_weight_window_weight η l) j))
    (eval_pairing_cancels _ (low_mem_digit_sum_set (is_admissible_weight_window_weight η' l') j')) (controlled_approx_level_up_low h L hj hE) (controlled_approx_level_up_low h' L' hj' hE)).1

theorem mul_dyadic_scale_le_gram_of_window_subset (sub : joinShiftedUnit η' l' ⊆ joinShiftedUnit η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : Uniform2 E) :
    j * logWindowWidth η' ≤ pairing2 ((L'.G j).up n E) ((L.G j').up n E) := by
  have r := (L.good j').up_properties_of_le h hj'
  refine mul_dyadic_scale_le_gram_of_le h' L' (hj.trans hj') hE r.1.eqv
    (Le.trans ?_ ((L'.good j').up_properties_of_le h' hj').1 r.1.eqv
    (OrderedLevels.up_le_up h' L' hj hj') (FiniteBound.up_le_up hj' (AuxiliaryTheory.CoordinateModels.orderedLevels_le_of_subset h h' sub L L' j')))
  exact ((L'.good j).up_properties_of_le h' (hj.trans hj')).1.eqv

end Two

omit [Fact p.Prime] in
theorem lo_pos (h : PrimeCoordinates.WindowBounds p η l) : 0 < lo η l := by
  rw [lo]; nlinarith [h.hComponent9, h.one_le_l]

omit [Fact p.Prime] in
theorem lo_lt_hi3 (h : PrimeCoordinates.WindowBounds p η l) : lo η l < hi2 η l := by
  rw [lo, hi2]; nlinarith [h.hEtaPos, h.one_le_l]

omit [Fact p.Prime] in
theorem five_mul_hi_lt_six_mul_lo (h : PrimeCoordinates.WindowBounds p η l) : 5 * hi2 η l < 6 * lo η l := by
  rw [lo, hi2]; nlinarith [h.hComponent9, h.one_le_l]

omit [Fact p.Prime] in
theorem dyadic_scale_eq_log_hi_sub_log_lo (h : PrimeCoordinates.WindowBounds p η l) : logWindowWidth η = Real.log (hi2 η l) - Real.log (lo η l) := by
  rw [← Real.log_div (lo_pos h |>.trans (lo_lt_hi3 h)).ne' (lo_pos h).ne', logWindowWidth, hi2, lo,
    mul_div_mul_left _ _ (by linarith [h.one_le_l] : (0 : ℝ) < l).ne']

omit [Fact p.Prime] in
theorem window_indicator_mul_eq_indicator_inter (η l η' l' μ : ℝ) : (windowWeight η l μ * windowWeight η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (hi2 η l) (hi2 η' l'))).indicator 1 μ := by
  simp only [windowWeight, joinShiftedUnit, Set.indicator_apply, Set.mem_Ioo, max_lt_iff, lt_min_iff]
  split_ifs <;> simp_all

theorem log_inner_window_indicators_eq_zero (h : min (hi2 η l) (hi2 η' l') ≤ max (lo η l) (lo η' l')) :
    weightInner p (windowWeight η l) (windowWeight η' l') = 0 := by
  simp only [weightInner, window_indicator_mul_eq_indicator_inter, Set.Ioo_eq_empty_of_le h, Set.indicator_empty, integral_zero]

theorem log_inner_window_indicators_of_intersection (h : PrimeCoordinates.WindowBounds p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : hi2 η'' l'' = min (hi2 η l) (hi2 η' l')) : weightInner p (windowWeight η l) (windowWeight η' l') = logWindowWidth η'' := by
  rw [weightInner, ← h.integral_window_indicator.1]
  congr 1
  funext μ
  rw [window_indicator_mul_eq_indicator_inter, ← a, ← b]
  simp only [windowWeight, joinShiftedUnit, Set.indicator_apply]
  split_ifs <;> simp

theorem level_up_eq_box_of_window_split (h : PrimeCoordinates.WindowBounds p η l) (h' : PrimeCoordinates.WindowBounds p η' l')
    (h'' : PrimeCoordinates.WindowBounds p η'' l'') (L : OrderedLevels D η l) (L' : OrderedLevels D η' l')
    (L'' : OrderedLevels D η'' l'') (a : lo η' l' = lo η l) (b : hi2 η' l' = lo η'' l'')
    (c : hi2 η'' l'' = hi2 η l) (hj : j ≤ n) (hE : Uniform2 E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have s' :=
    mul_dyadic_scale_le_gram_of_window_subset h h' L L' (Set.Ioo_subset_Ioo a.ge (by linarith [lo_lt_hi3 h''])) le_rfl hj hE
  have s'' :=
    mul_dyadic_scale_le_gram_of_window_subset h h'' L L'' (Set.Ioo_subset_Ioo (by linarith [lo_lt_hi3 h']) c.le) le_rfl hj hE
  have x := gram_levels_le_min_mul_log_inner h' h'' L' L'' hj hj hE
  rw [log_inner_window_indicators_eq_zero (by rw [b]; exact (min_le_left _ _).trans (le_max_right _ _)), mul_zero] at x
  have w : (j : ℝ) * logWindowWidth η = j * logWindowWidth η' + j * logWindowWidth η'' := by
    rw [dyadic_scale_eq_log_hi_sub_log_lo h, dyadic_scale_eq_log_hi_sub_log_lo h', dyadic_scale_eq_log_hi_sub_log_lo h'', a, b, c]; ring
  have d := dist_sq_eq_norm_sq_sub_inner ((L.G j).up n E) ((L'.G j).up n E ⊞₂ (L''.G j).up n E)
  rw [normOf_box_sq, norm_from_zero_sq_eq_mul h L hj hE, norm_from_zero_sq_eq_mul h' L' hj hE, norm_from_zero_sq_eq_mul h'' L'' hj hE] at d
  have hInnerBox := inner_box_left_of_compatible ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  rw [inner_comm _ ((L'.G j).up n E), inner_comm _ ((L''.G j).up n E)] at hInnerBox
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))))
  linarith

variable (D) in
theorem exists_ordered_levels_on_subinterval (h : PrimeCoordinates.WindowBounds p η l) (hI : joinShiftedUnit η l ⊆ admissibleInterval p) {a b : ℝ} (ha : lo η l ≤ a)
    (hab : a < b) (hb : b ≤ hi2 η l) :
    ∃ η' l', PrimeCoordinates.WindowBounds p η' l' ∧ lo η' l' = a ∧ hi2 η' l' = b ∧ Nonempty (OrderedLevels D η' l') := by
  obtain ⟨h2, hp⟩ := (Set.Ioo_subset_Ioo_iff (lo_lt_hi3 h)).1 hI
  obtain ⟨η', l', h', e, e'⟩ :=
    exists_levels_of_short h.hSevenLeP4 (by linarith) hab (by linarith) (by linarith [five_mul_hi_lt_six_mul_lo h])
  exact ⟨η', l', h', e, e', exists_lp_isometry_of_opposite_pairs h'⟩

def ImportedBelow (L' : OrderedLevels D η' l') (L : OrderedLevels D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : SampleDomain → ZMod (p ^ n)⦄, Uniform2 E → ∀ ⦃u : W.M.F⦄, Invariant2 E u →
    pairing2 u ((L'.G j).up n E) ≤ pairing2 u ((L.G j).up n E)

theorem imported_below_of_window_split (h : PrimeCoordinates.WindowBounds p η l) (h' : PrimeCoordinates.WindowBounds p η' l')
    (h'' : PrimeCoordinates.WindowBounds p η'' l'') (L : OrderedLevels D η l) (L' : OrderedLevels D η' l')
    (L'' : OrderedLevels D η'' l'') (a : lo η' l' = lo η l) (b : hi2 η' l' = lo η'' l'')
    (c : hi2 η'' l'' = hi2 η l) : ImportedBelow L' L ∧ ImportedBelow L'' L := by
  refine ⟨fun n j hj E hE u hu => ?_, fun n j hj E hE u hu => ?_⟩ <;>
    rw [level_up_eq_box_of_window_split h h' h'' L L' L'' a b c hj hE] <;>
    linarith [inner_box_left_of_compatible u ((L'.G j).up n E) ((L''.G j).up n E), gram_level_nonneg_of_fixed_by_stabilizer h'' L'' hj hE hu,
      gram_level_nonneg_of_fixed_by_stabilizer h' L' hj hE hu, inner_comm u ((L''.G j).up n E), inner_comm u ((L'.G j).up n E)]

theorem exists_compatible_refinement (h : PrimeCoordinates.WindowBounds p η l) (hI : joinShiftedUnit η l ⊆ admissibleInterval p) (L : OrderedLevels D η l) {a : ℝ}
    (ha : lo η l ≤ a) (hb : a < hi2 η l) :
    ∃ η' l', PrimeCoordinates.WindowBounds p η' l' ∧ lo η' l' = a ∧ hi2 η' l' = hi2 η l ∧
      ∃ L' : OrderedLevels D η' l', ImportedBelow L' L := by
  rcases ha.eq_or_lt with rfl | ha
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := exists_ordered_levels_on_subinterval D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := exists_ordered_levels_on_subinterval D h hI ha.le hb le_rfl
  exact ⟨η₂, l₂, h₂, e₂, f₂, L₂, (imported_below_of_window_split h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).2⟩

theorem exists_imported_below_with_hi (h : PrimeCoordinates.WindowBounds p η l) (hI : joinShiftedUnit η l ⊆ admissibleInterval p) (L : OrderedLevels D η l) {b : ℝ}
    (ha : lo η l < b) (hb : b ≤ hi2 η l) :
    ∃ η' l', PrimeCoordinates.WindowBounds p η' l' ∧ lo η' l' = lo η l ∧ hi2 η' l' = b ∧
      ∃ L' : OrderedLevels D η' l', ImportedBelow L' L := by
  rcases hb.eq_or_lt with rfl | hb
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := exists_ordered_levels_on_subinterval D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := exists_ordered_levels_on_subinterval D h hI ha.le hb le_rfl
  exact ⟨η₁, l₁, h₁, e₁, f₁, L₁, (imported_below_of_window_split h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).1⟩

theorem mul_log_inner_le_gram_levels (h : PrimeCoordinates.WindowBounds p η l) (h' : PrimeCoordinates.WindowBounds p η' l') (hI : joinShiftedUnit η l ⊆ admissibleInterval p)
    (L : OrderedLevels D η l) (L' : OrderedLevels D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : Uniform2 E) :
    j * weightInner p (windowWeight η l) (windowWeight η' l') ≤ pairing2 ((L.G j).up n E) ((L'.G j').up n E) := by
  have hu := ((L'.good j').up_properties_of_le h' hj').1.eqv.perm_apply_eq_of_fixes_torsion hE
  by_cases hd : min (hi2 η l) (hi2 η' l') ≤ max (lo η l) (lo η' l')
  · rw [log_inner_window_indicators_eq_zero hd, mul_zero]
    exact gram_level_nonneg_of_fixed_by_stabilizer h L (hj.trans hj') hE hu
  push Not at hd
  obtain ⟨η₁, l₁, h₁, e₁, f₁, L₁, b₁⟩ :=
    exists_compatible_refinement h hI L (le_max_left _ _) (hd.trans_le (min_le_left _ _))
  have s₁ : joinShiftedUnit η₁ l₁ ⊆ joinShiftedUnit η l := Set.Ioo_subset_Ioo (e₁ ▸ le_max_left _ _) f₁.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, L₂, b₂⟩ :=
    exists_imported_below_with_hi h₁ (s₁.trans hI) L₁ (e₁ ▸ hd) (f₁ ▸ min_le_left _ _)
  have s := mul_dyadic_scale_le_gram_of_window_subset h' h₂ L' L₂
    (Set.Ioo_subset_Ioo (e₂.trans e₁ ▸ le_max_right _ _) (f₂ ▸ min_le_right _ _)) hj hj' hE
  rw [log_inner_window_indicators_of_intersection h₂ (e₂.trans e₁) f₂, inner_comm]
  exact (s.trans_eq (inner_comm _ _)).trans ((b₂ (hj.trans hj') hE hu).trans (b₁ (hj.trans hj') hE hu))

omit [W.IsDense] in
theorem log_inner_comm (γ γ' : ℝ → ℝ≥0) : weightInner p γ γ' = weightInner p γ' γ := by
  simp only [weightInner, mul_comm]

theorem gram_levels_eq_min_mul_overlap (h : PrimeCoordinates.WindowBounds p η l) (h' : PrimeCoordinates.WindowBounds p η' l') (hI : joinShiftedUnit η l ⊆ admissibleInterval p)
    (hI' : joinShiftedUnit η' l' ⊆ admissibleInterval p) (L : OrderedLevels D η l) (L' : OrderedLevels D η' l') (hj : j ≤ n) (hj' : j' ≤ n)
    (hE : Uniform2 E) :
    pairing2 ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * weightInner p (windowWeight η l) (windowWeight η' l') := by
  refine le_antisymm (gram_levels_le_min_mul_log_inner h h' L L' hj hj' hE) ?_
  rcases le_total j j' with hJLe | hJLe
  · rw [min_eq_left hJLe]
    exact mul_log_inner_le_gram_levels h h' hI L L' hJLe hj' hE
  · rw [min_eq_right hJLe, inner_comm, log_inner_comm]
    exact mul_log_inner_le_gram_levels h' h hI' L' L hJLe hj hE

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.WindowConstruction
