/- Reading edition
Defines the symmetric two-point measure at ±c and centered indicators of lattice elements,
computes their mean, norm one half and pairings, and shows disjoint half-dimension
elements give opposite indicators.
-/

module
public import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
public import P.Auxiliary.F.FlatRepresentationsOfFiltrations
public import P.Auxiliary.F.FiltrationOrderLimitsAndTruncationBounds

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.BinaryValuation
open MetricCone Filtration2
variable {L : Type*} [CompleteValuedLattice L]

def symmetricTwoPointMeasure (c : ℝ) : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac c + Measure.dirac (-c))

theorem symmetricLaw_apply (c : ℝ) (s : Set ℝ) : symmetricTwoPointMeasure c s = (s.indicator 1 c + s.indicator 1 (-c)) / 2 := by
  rw [symmetricTwoPointMeasure, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply, Measure.dirac_apply, smul_eq_mul,
    one_div, ENNReal.div_eq_inv_mul]

instance (c : ℝ) : IsProbabilityMeasure (symmetricTwoPointMeasure c) :=
  ⟨by simp only [symmetricLaw_apply, indicator_univ, Pi.one_apply]
      rw [one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]⟩

theorem symmetricLaw_real_Ici (c a : ℝ) :
    (symmetricTwoPointMeasure c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  simp only [measureReal_def, symmetricLaw_apply, indicator_apply, mem_Ici, Pi.one_apply]
  split_ifs <;> norm_num [ENNReal.toReal_div]

def cellsFromWires (S : L) : Filtration2 L := (indicator2 S).translate2 (-(1 / 2))

theorem step_centeredIndicator (S : L) (a : ℝ) : (cellsFromWires S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [cellsFromWires, step_translate, step_indicator]
  split_ifs <;> first | rfl | (exfalso; linarith)

theorem half_bound (S : L) : SupportedIn (cellsFromWires S) (1 / 2) :=
  ⟨fun a ha => by rw [step_centeredIndicator, ite_eq_left ha],
    fun a ha => by rw [step_centeredIndicator, ite_eq_right (not_le.2 (by linarith)), ite_eq_right (not_le.2 ha)]⟩

theorem gram_centeredIndicator_right (z : Filtration2 L) (S : L) : pairing2 z (cellsFromWires S) = pairing2 z (indicator2 S) - z.mean2 / 2 := by
  rw [cellsFromWires, inner_translate_right]; ring

theorem cellSplit_of_half_intersections {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    IsCellSplit (cellsFromWires S) (cellsFromWires T) U := by
  show pairing2 (indicator2 U) (cellsFromWires S) + pairing2 (indicator2 U) (cellsFromWires T) = 0
  rw [gram_centeredIndicator_right, gram_centeredIndicator_right, inner_indicator_indicator, inner_indicator_indicator, degree_indicator, hS, hT]; ring

variable (hm : mass2 L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

theorem firstMoment_centeredIndicator : (cellsFromWires S).mean2 = 0 := by
  rw [cellsFromWires, degree_translate, degree_indicator, hS, hm]; norm_num

theorem gram_centeredIndicators (hT : val T = 1 / 2) : pairing2 (cellsFromWires S) (cellsFromWires T) = val (S ⊓ T) - 1 / 4 := by
  rw [gram_centeredIndicator_right, firstMoment_centeredIndicator hm hS, cellsFromWires, inner_translate_left, inner_indicator_indicator, degree_indicator, hT]; ring

theorem norm_centeredIndicator : norm2 (cellsFromWires S) = 1 / 2 := by
  have h := gram_centeredIndicators hm hS hS
  have h0 : 0 ≤ norm2 (cellsFromWires S) := dist_nonneg
  rw [inner_self, inf_idem, hS] at h
  rw [← Real.sqrt_sq h0, h,
    show (1 / 2 - 1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem opposite_centeredIndicators (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : IsOpposite (cellsFromWires S) (cellsFromWires T) := by
  show cellsFromWires S ⊞₂ cellsFromWires T = 0
  refine box_eq_zero_of_norm_eq_inner_le (by rw [norm_centeredIndicator hm hT, norm_centeredIndicator hm hS]) ?_
  rw [gram_centeredIndicators hm hS hT, h, CompleteValuedLattice.val_bot, norm_centeredIndicator hm hS]; norm_num

theorem half_integer_mass_zero_and_step_eq : (cellsFromWires S).extendedGroupLaw = symmetricTwoPointMeasure (1 / 2) := by
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, distribution_Ici, symmetricLaw_real_Ici, step_centeredIndicator]
  have htop : val (⊤ : L) = 1 := hm
  split_ifs <;> first | (exfalso; linarith) | norm_num [htop, hS, CompleteValuedLattice.val_bot]

omit hm hS

theorem law_smul_of_symmetricLaw {x : Filtration2 L} {r : ℝ} (hx : x.extendedGroupLaw = symmetricTwoPointMeasure r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).extendedGroupLaw = symmetricTwoPointMeasure (c * r) := by
  rw [law_smul, hx, symmetricTwoPointMeasure, symmetricTwoPointMeasure, Measure.map_smul, Measure.map_add, Measure.map_dirac, Measure.map_dirac]
  · simp only [mul_neg]
  all_goals fun_prop

theorem SupportedIn.box {x y : Filtration2 L} {R R' : ℝ} (hx : SupportedIn x R) (hy : SupportedIn y R') : SupportedIn (x ⊞₂ y) (R + R') := by
  rw [bounded_iff_const_le] at hx hy ⊢
  have key (s t : ℝ) : (const s : Filtration2 L) ⊞₂ const t = const (s + t) := by
    rw [box_const]; ext a; simp only [step_translate, step_const, sub_le_iff_le_add]
  have lo : const (-R) ⊞₂ const (-R') ≤ x ⊞₂ y := box_mono hx.1 hy.1
  have hi : x ⊞₂ y ≤ const R ⊞₂ const R' := box_mono hx.2 hy.2
  rw [key, ← neg_add] at lo; rw [key] at hi
  exact ⟨lo, hi⟩

theorem SupportedIn.map2 {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness) (ht) {x : Filtration2 L} {R : ℝ} (hx : SupportedIn x R) :
    SupportedIn (map2 f hWitness ht x) R :=
  ⟨fun a ha => by rw [step_map, hx.low a ha, ht],
    fun a ha => by rw [step_map, hx.high a ha, map_bot_of_val_eq f hWitness]⟩

theorem law_real_Ico_eq_step_sub (x : Filtration2 L) {a b : ℝ} (h : a ≤ b) : x.extendedGroupLaw.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, distribution_Ici, distribution_Ici]
end AuxiliaryTheory.PrimeCoordinates.BinaryValuation
