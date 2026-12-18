/- Reading edition
Builds level vectors from window indicators and truncated digit weights, then shows their
Gram pairings equal min(j,j′) times a logarithmic overlap integral, with splitting and
monotonicity under subintervals.
-/

module
public import P.CoordinateModels.L.LogarithmicWindowApproximation
public import P.PrimeCoordinates.C.CoordinateTailsAndTaggedSlotsPart2
import P.CoordinateModels.W.WindowFiltrationMonotonicityPart2
import P.PrimeCoordinates.M.ModularReductionLevelLiftPart2
import all P.PrimeCoordinates.M.MixedLevelFunctionInterpolationPart2

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WindowConstruction
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def initialDigitWeights (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : WeightedSupportSystem W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : LevelFunction W n := weighted_digit_sum_mem D n (initialDigitWeights γ j)

theorem initial_digit_weights_admissible {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (j i : ℕ) : isAdmissibleWeight p (initialDigitWeights γ j i) := by
  unfold initialDigitWeights
  split_ifs
  exacts [h, DigitCombination.zero_weight_admissible]

omit [Fact p.Prime] in
private theorem initial_digit_weights_mul (γ γ' : ℝ → ℝ≥0) (j j' i : ℕ) (μ : ℝ) :
    (initialDigitWeights γ j i μ * initialDigitWeights γ' j' i μ : ℝ) = if i < min j j' then (γ μ * γ' μ : ℝ) else 0 := by
  simp only [initialDigitWeights, lt_min_iff]
  split_ifs <;> simp_all

variable {D : WeightedSupportSystem W} [W.IsDense] {E : SampleDomain → ZMod (p ^ n)}

theorem gram_image_translated_image (hp : 7 ≤ p) (hE : Uniform2 E) {γ γ' : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ')
    (hj : j ≤ n) :
    pairing2 (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * logInner p γ γ' := by
  have hm : min j j' ≤ n := (min_le_left j j').trans hj
  have z : ∑ i ∈ Finset.Ico (min j j') n, ∫ μ, (initialDigitWeights γ j i μ * initialDigitWeights γ' j' i μ : ℝ) ∂logMeasure p = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [initial_digit_weights_mul, (Finset.mem_Ico.1 hi).1.not_gt, ↓reduceIte, integral_zero]
  rw [low, low, (weighted_digit_sum_linear_and_gram (initial_digit_weights_admissible h j) (initial_digit_weights_admissible h' j') 1 hE).2.2, D.measure_eq_canonical (by omega),
    ← Finset.sum_range_add_sum_Ico _ hm, z, add_zero,
    Finset.sum_congr rfl (g := fun _ => logInner p γ γ') fun i hi => by
      simp only [initial_digit_weights_mul, Finset.mem_range.1 hi, ↓reduceIte, logInner],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem exists_opposite_orthogonal_on (D : WeightedSupportSystem W) (hE : Uniform2 E) :
    ∃ targetElement, Filtration2.IsOpposite (prefixPartitionSum W n E) targetElement ∧ ∀ y ∈ DigitCombination.digitSumSet D E, Filtration2.CancelsOnSteps (prefixPartitionSum W n E) targetElement y := by
  obtain ⟨B, hB⟩ := hE.exists_signed_digit_expansion2
  obtain ⟨of_equiv2, -, -, eval_pairing_cancels, -⟩ := digit_sums_opposite_and_cancel (D := D) hE hB
  exact ⟨_, of_equiv2, fun _ ⟨γ, hγ, e⟩ => e ▸ eval_pairing_cancels γ hγ⟩

omit [W.IsDense] in
theorem low_mem2 {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (j : ℕ) : low D n γ j E ∈ DigitCombination.digitSumSet D E :=
  ⟨initialDigitWeights γ j, initial_digit_weights_admissible h j, rfl⟩

section One
variable (h : PrimeCoordinates.WindowParameterBounds p η l) (L : OrderedLevels D η l)
include h
theorem controlled_approx_window_low (hj : j ≤ n) (hE : Uniform2 E) :
    ControlledApprox (prefixPartitionSum W n E) ((L.G j).up n E) (low D n (windowIndicator η l) j E) :=
  ((L.good j).up_properties h hj).2.2.2.2.2 E hE

theorem norm_from_zero_sq_eq_mul (hj : j ≤ n) (hE : Uniform2 E) : norm2 ((L.G j).up n E) ^ 2 = j * dyadicScale η :=
  (L.good j).norm_sq_eq_weighted_step_sum h (RowInterpolation.nondegenerate_reduce hj hE)

theorem gram_generator_nonneg (hj : j ≤ n) (hE : Uniform2 E) {u : W.M.F} (hu : Invariant2 E u) :
    0 ≤ pairing2 ((L.G j).up n E) u :=
  gram_nonneg_of_le_self ((L.good j).up_properties h hj).1 ((L.good j).up_properties h hj).2.1 hE (hu.fixed_by_finite_coord_stabilizer hE.1)

theorem level_variance_le_gram_of_le (hj : j ≤ n) (hE : Uniform2 E) {y : LevelFunction W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * dyadicScale η ≤ pairing2 ((L.G j).up n E) (y E) := by
  obtain ⟨hGoodPart, -, hGood, -⟩ := (L.good j).up_properties h hj
  simpa only [Function.id_comp, zero_mul, sub_zero, norm_from_zero_sq_eq_mul h L hj hE] using
    gram_lower_of_approx_shift (δ := 0) hGoodPart (ϱ := 1) (by simpa only [one_smul] using hGood) hE.1
      (f := id) hE (hy.perm_apply_eq_of_fixes_torsion hE) ((approx_le_iff_shift_invariant.1 (app_le_app_iff.1 le)) E hE)

theorem window_generator_shift (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    DigitCombination.TaggedSlotIndex ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (DigitCombination.taggedSlot_one_iff_le.2 (OrderedLevels.le_up_of_le h L hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    refine fun E E' hEERel => ?_
    simpa using RowInterpolation.lift_up_shift_add h (L.good j') hj hG' hEERel

end One

section Two
variable (h : PrimeCoordinates.WindowParameterBounds p η l) (h' : PrimeCoordinates.WindowParameterBounds p η' l') (L : OrderedLevels D η l)
  (L' : OrderedLevels D η' l')
include h h'
theorem gram_window_generators_le (hj : j ≤ n) (hj' : j' ≤ n) (hE : Uniform2 E) :
    pairing2 ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * logInner p (windowIndicator η l) (windowIndicator η' l') := by
  obtain ⟨targetElement, of_equiv2, eval_pairing_cancels⟩ := exists_opposite_orthogonal_on D hE
  rw [← gram_image_translated_image (D := D) h.hScaledBound8 hE (window_indicator_admissible η l) (window_indicator_admissible η' l') hj]
  exact (gram_le_and_approx_box_of_approx of_equiv2 (eval_pairing_cancels _ (low_mem2 (window_indicator_admissible η l) j))
    (eval_pairing_cancels _ (low_mem2 (window_indicator_admissible η' l') j')) (controlled_approx_window_low h L hj hE) (controlled_approx_window_low h' L' hj' hE)).1

theorem gram_lower_bound_of_window_subset (sub : joinShiftedUnit η' l' ⊆ joinShiftedUnit η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : Uniform2 E) :
    j * dyadicScale η' ≤ pairing2 ((L'.G j).up n E) ((L.G j').up n E) := by
  have r := (L.good j').up_properties h hj'
  refine level_variance_le_gram_of_le h' L' (hj.trans hj') hE r.1.eqv
    (Le.trans ?_ ((L'.good j').up_properties h' hj').1 r.1.eqv
    (OrderedLevels.le_up_of_le h' L' hj hj') (RowInterpolation.le_up_of_le hj' (AuxiliaryTheory.CoordinateModels.level_le_of_window_subset h h' sub L L' j')))
  exact ((L'.good j).up_properties h' (hj.trans hj')).1.eqv

end Two

omit [Fact p.Prime] in
theorem lo_pos (h : PrimeCoordinates.WindowParameterBounds p η l) : 0 < lo η l := by
  rw [lo]; nlinarith [h.eta_lt_quarter, h.routing_lower_bound]

omit [Fact p.Prime] in
theorem lo_lt_hi2 (h : PrimeCoordinates.WindowParameterBounds p η l) : lo η l < upperWindow η l := by
  rw [lo, upperWindow]; nlinarith [h.hEtaNonneg3, h.routing_lower_bound]

omit [Fact p.Prime] in
theorem five_upper_lt_six_lower (h : PrimeCoordinates.WindowParameterBounds p η l) : 5 * upperWindow η l < 6 * lo η l := by
  rw [lo, upperWindow]; nlinarith [h.eta_lt_quarter, h.routing_lower_bound]

omit [Fact p.Prime] in
theorem variance_eq_log_upper_sub_log_lower (h : PrimeCoordinates.WindowParameterBounds p η l) : dyadicScale η = Real.log (upperWindow η l) - Real.log (lo η l) := by
  rw [← Real.log_div (lo_pos h |>.trans (lo_lt_hi2 h)).ne' (lo_pos h).ne', dyadicScale, upperWindow, lo,
    mul_div_mul_left _ _ (by linarith [h.routing_lower_bound] : (0 : ℝ) < l).ne']

omit [Fact p.Prime] in
theorem window_indicator_mul_eq_intersection (η l η' l' μ : ℝ) : (windowIndicator η l μ * windowIndicator η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (upperWindow η l) (upperWindow η' l'))).indicator 1 μ := by
  simp only [windowIndicator, joinShiftedUnit, Set.indicator_apply, Set.mem_Ioo, max_lt_iff, lt_min_iff]
  split_ifs <;> simp_all

theorem window_pairing_eq_zero_of_disjoint (h : min (upperWindow η l) (upperWindow η' l') ≤ max (lo η l) (lo η' l')) :
    logInner p (windowIndicator η l) (windowIndicator η' l') = 0 := by
  simp only [logInner, window_indicator_mul_eq_intersection, Set.Ioo_eq_empty_of_le h, Set.indicator_empty, integral_zero]

theorem window_pairing_eq_overlap_variance (h : PrimeCoordinates.WindowParameterBounds p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : upperWindow η'' l'' = min (upperWindow η l) (upperWindow η' l')) : logInner p (windowIndicator η l) (windowIndicator η' l') = dyadicScale η'' := by
  rw [logInner, ← h.window_indicator_moments.1]
  congr 1
  funext μ
  rw [window_indicator_mul_eq_intersection, ← a, ← b]
  simp only [windowIndicator, joinShiftedUnit, Set.indicator_apply]
  split_ifs <;> simp

theorem window_generator_eq_box_of_split (h : PrimeCoordinates.WindowParameterBounds p η l) (h' : PrimeCoordinates.WindowParameterBounds p η' l')
    (h'' : PrimeCoordinates.WindowParameterBounds p η'' l'') (L : OrderedLevels D η l) (L' : OrderedLevels D η' l')
    (L'' : OrderedLevels D η'' l'') (a : lo η' l' = lo η l) (b : upperWindow η' l' = lo η'' l'')
    (c : upperWindow η'' l'' = upperWindow η l) (hj : j ≤ n) (hE : Uniform2 E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have s' :=
    gram_lower_bound_of_window_subset h h' L L' (Set.Ioo_subset_Ioo a.ge (by linarith [lo_lt_hi2 h''])) le_rfl hj hE
  have s'' :=
    gram_lower_bound_of_window_subset h h'' L L'' (Set.Ioo_subset_Ioo (by linarith [lo_lt_hi2 h']) c.le) le_rfl hj hE
  have x := gram_window_generators_le h' h'' L' L'' hj hj hE
  rw [window_pairing_eq_zero_of_disjoint (by rw [b]; exact (min_le_left _ _).trans (le_max_right _ _)), mul_zero] at x
  have w : (j : ℝ) * dyadicScale η = j * dyadicScale η' + j * dyadicScale η'' := by
    rw [variance_eq_log_upper_sub_log_lower h, variance_eq_log_upper_sub_log_lower h', variance_eq_log_upper_sub_log_lower h'', a, b, c]; ring
  have d := dist_sq_eq_norm_sq_sub_inner ((L.G j).up n E) ((L'.G j).up n E ⊞₂ (L''.G j).up n E)
  rw [normOf_box_sq, norm_from_zero_sq_eq_mul h L hj hE, norm_from_zero_sq_eq_mul h' L' hj hE, norm_from_zero_sq_eq_mul h'' L'' hj hE] at d
  have hInnerBox := inner_box_left_of_compatible ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  rw [inner_comm _ ((L'.G j).up n E), inner_comm _ ((L''.G j).up n E)] at hInnerBox
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))))
  linarith

variable (D) in
theorem exists_family_for_subinterval (h : PrimeCoordinates.WindowParameterBounds p η l) (hI : joinShiftedUnit η l ⊆ admissibleWindow p) {a b : ℝ} (ha : lo η l ≤ a)
    (hab : a < b) (hb : b ≤ upperWindow η l) :
    ∃ η' l', PrimeCoordinates.WindowParameterBounds p η' l' ∧ lo η' l' = a ∧ upperWindow η' l' = b ∧ Nonempty (OrderedLevels D η' l') := by
  obtain ⟨h2, hp⟩ := (Set.Ioo_subset_Ioo_iff (lo_lt_hi2 h)).1 hI
  obtain ⟨η', l', h', e, e'⟩ :=
    exists_orthogonal_window h.hScaledBound8 (by linarith) hab (by linarith) (by linarith [five_upper_lt_six_lower h])
  exact ⟨η', l', h', e, e', exists_lp_isometry_of_opposite_pairs h'⟩

def ImportedBelow (L' : OrderedLevels D η' l') (L : OrderedLevels D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : SampleDomain → ZMod (p ^ n)⦄, Uniform2 E → ∀ ⦃u : W.M.F⦄, Invariant2 E u →
    pairing2 u ((L'.G j).up n E) ≤ pairing2 u ((L.G j).up n E)

theorem split_families_below (h : PrimeCoordinates.WindowParameterBounds p η l) (h' : PrimeCoordinates.WindowParameterBounds p η' l')
    (h'' : PrimeCoordinates.WindowParameterBounds p η'' l'') (L : OrderedLevels D η l) (L' : OrderedLevels D η' l')
    (L'' : OrderedLevels D η'' l'') (a : lo η' l' = lo η l) (b : upperWindow η' l' = lo η'' l'')
    (c : upperWindow η'' l'' = upperWindow η l) : ImportedBelow L' L ∧ ImportedBelow L'' L := by
  refine ⟨fun n j hj E hE u hu => ?_, fun n j hj E hE u hu => ?_⟩ <;>
    rw [window_generator_eq_box_of_split h h' h'' L L' L'' a b c hj hE] <;>
    linarith [inner_box_left_of_compatible u ((L'.G j).up n E) ((L''.G j).up n E), gram_generator_nonneg h'' L'' hj hE hu,
      gram_generator_nonneg h' L' hj hE hu, inner_comm u ((L''.G j).up n E), inner_comm u ((L'.G j).up n E)]

theorem exists_compatible_refinement (h : PrimeCoordinates.WindowParameterBounds p η l) (hI : joinShiftedUnit η l ⊆ admissibleWindow p) (L : OrderedLevels D η l) {a : ℝ}
    (ha : lo η l ≤ a) (hb : a < upperWindow η l) :
    ∃ η' l', PrimeCoordinates.WindowParameterBounds p η' l' ∧ lo η' l' = a ∧ upperWindow η' l' = upperWindow η l ∧
      ∃ L' : OrderedLevels D η' l', ImportedBelow L' L := by
  rcases ha.eq_or_lt with rfl | ha
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := exists_family_for_subinterval D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := exists_family_for_subinterval D h hI ha.le hb le_rfl
  exact ⟨η₂, l₂, h₂, e₂, f₂, L₂, (split_families_below h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).2⟩

theorem exists_left_subwindow_below (h : PrimeCoordinates.WindowParameterBounds p η l) (hI : joinShiftedUnit η l ⊆ admissibleWindow p) (L : OrderedLevels D η l) {b : ℝ}
    (ha : lo η l < b) (hb : b ≤ upperWindow η l) :
    ∃ η' l', PrimeCoordinates.WindowParameterBounds p η' l' ∧ lo η' l' = lo η l ∧ upperWindow η' l' = b ∧
      ∃ L' : OrderedLevels D η' l', ImportedBelow L' L := by
  rcases hb.eq_or_lt with rfl | hb
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := exists_family_for_subinterval D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := exists_family_for_subinterval D h hI ha.le hb le_rfl
  exact ⟨η₁, l₁, h₁, e₁, f₁, L₁, (split_families_below h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).1⟩

theorem overlap_mul_level_le_gram (h : PrimeCoordinates.WindowParameterBounds p η l) (h' : PrimeCoordinates.WindowParameterBounds p η' l') (hI : joinShiftedUnit η l ⊆ admissibleWindow p)
    (L : OrderedLevels D η l) (L' : OrderedLevels D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : Uniform2 E) :
    j * logInner p (windowIndicator η l) (windowIndicator η' l') ≤ pairing2 ((L.G j).up n E) ((L'.G j').up n E) := by
  have hu := ((L'.good j').up_properties h' hj').1.eqv.perm_apply_eq_of_fixes_torsion hE
  by_cases hd : min (upperWindow η l) (upperWindow η' l') ≤ max (lo η l) (lo η' l')
  · rw [window_pairing_eq_zero_of_disjoint hd, mul_zero]
    exact gram_generator_nonneg h L (hj.trans hj') hE hu
  push Not at hd
  obtain ⟨η₁, l₁, h₁, e₁, f₁, L₁, b₁⟩ :=
    exists_compatible_refinement h hI L (le_max_left _ _) (hd.trans_le (min_le_left _ _))
  have s₁ : joinShiftedUnit η₁ l₁ ⊆ joinShiftedUnit η l := Set.Ioo_subset_Ioo (e₁ ▸ le_max_left _ _) f₁.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, L₂, b₂⟩ :=
    exists_left_subwindow_below h₁ (s₁.trans hI) L₁ (e₁ ▸ hd) (f₁ ▸ min_le_left _ _)
  have s := gram_lower_bound_of_window_subset h' h₂ L' L₂
    (Set.Ioo_subset_Ioo (e₂.trans e₁ ▸ le_max_right _ _) (f₂ ▸ min_le_right _ _)) hj hj' hE
  rw [window_pairing_eq_overlap_variance h₂ (e₂.trans e₁) f₂, inner_comm]
  exact (s.trans_eq (inner_comm _ _)).trans ((b₂ (hj.trans hj') hE hu).trans (b₁ (hj.trans hj') hE hu))

omit [W.IsDense] in
theorem weightPairing_comm (γ γ' : ℝ → ℝ≥0) : logInner p γ γ' = logInner p γ' γ := by
  simp only [logInner, mul_comm]

theorem gram_generators_eq (h : PrimeCoordinates.WindowParameterBounds p η l) (h' : PrimeCoordinates.WindowParameterBounds p η' l') (hI : joinShiftedUnit η l ⊆ admissibleWindow p)
    (hI' : joinShiftedUnit η' l' ⊆ admissibleWindow p) (L : OrderedLevels D η l) (L' : OrderedLevels D η' l') (hj : j ≤ n) (hj' : j' ≤ n)
    (hE : Uniform2 E) :
    pairing2 ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * logInner p (windowIndicator η l) (windowIndicator η' l') := by
  refine le_antisymm (gram_window_generators_le h h' L L' hj hj' hE) ?_
  rcases le_total j j' with hJLe | hJLe
  · rw [min_eq_left hJLe]
    exact overlap_mul_level_le_gram h h' hI L L' hJLe hj' hE
  · rw [min_eq_right hJLe, inner_comm, weightPairing_comm]
    exact overlap_mul_level_le_gram h' h hI' L' L hJLe hj hE

end AuxiliaryTheory.CoordinateModels.WindowConstruction
