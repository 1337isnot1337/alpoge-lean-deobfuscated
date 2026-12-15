/- Reading edition
Computes the steps, Gram products, norms, and symmetric two-point laws of centered
half-valued indicators and proves opposition when their underlying elements meet at
bottom.
-/

module

public import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments
public import P.Auxiliary.F.FiltrationFlatAndJointMoments
public import P.Auxiliary.F.FiltrationMapsAndTruncation

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveTripleExtensions
open MetricCone Filtration2
variable {L : Type*} [CompleteValuedLattice L]

def symmetricTwoPointMeasure (c : ℝ) : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac c + Measure.dirac (-c))

theorem symmetricLaw_apply (c : ℝ) (s : Set ℝ) : symmetricTwoPointMeasure c s = (s.indicator 1 c + s.indicator 1 (-c)) / 2 := by
  simp [symmetricTwoPointMeasure, ENNReal.div_eq_inv_mul, mul_add]

instance (c : ℝ) : IsProbabilityMeasure (symmetricTwoPointMeasure c) :=
  ⟨by rw [symmetricLaw_apply, indicator_univ, Pi.one_apply, Pi.one_apply, one_add_one_eq_two,
    ENNReal.div_self (by simp) (by simp)]⟩

theorem symmetricLaw_real_Ici (c a : ℝ) :
    (symmetricTwoPointMeasure c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  rw [Measure.real, symmetricLaw_apply]
  by_cases h : a ≤ c <;> by_cases h' : a ≤ -c <;> simp [h, h', one_add_one_eq_two, ENNReal.div_self]

def cellsFromWires (S : L) : Filtration2 L := (indicator2 S).translate2 (-(1 / 2))

theorem step_centeredIndicator (S : L) (a : ℝ) : (cellsFromWires S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [cellsFromWires, step_translate, step_indicator]
  congr 1
  · exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  · congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩

theorem bounded_centeredIndicator (S : L) : SupportedIn (cellsFromWires S) (1 / 2) where
  low a ha := by rw [step_centeredIndicator, ite_eq_left ha]
  high a ha := by rw [step_centeredIndicator, ite_eq_right (by linarith), ite_eq_right ha.not_ge]

theorem gram_centeredIndicator_right (z : Filtration2 L) (S : L) : pairing2 z (cellsFromWires S) = pairing2 z (indicator2 S) - z.mean2 / 2 := by
  rw [cellsFromWires, inner_translate_right]; ring

theorem cellSplit_of_half_intersections {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    IsCellSplit (cellsFromWires S) (cellsFromWires T) U := by
  rw [IsCellSplit, gram_centeredIndicator_right, gram_centeredIndicator_right, inner_indicator_indicator, inner_indicator_indicator, degree_indicator, hS, hT]; ring

variable (hm : mass2 L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

theorem firstMoment_centeredIndicator : (cellsFromWires S).mean2 = 0 := by rw [cellsFromWires, degree_translate, degree_indicator, hm, hS]; ring

theorem gram_centeredIndicators (hT : val T = 1 / 2) : pairing2 (cellsFromWires S) (cellsFromWires T) = val (S ⊓ T) - 1 / 4 := by
  rw [gram_centeredIndicator_right, firstMoment_centeredIndicator hm hS, inner_comm, gram_centeredIndicator_right, inner_indicator_indicator, degree_indicator, hT, inf_comm]; ring

theorem norm_centeredIndicator : norm2 (cellsFromWires S) = 1 / 2 := by
  refine (sq_eq_sq₀ (normOf_nonneg _) (by norm_num)).1 ?_
  rw [← inner_self, gram_centeredIndicators hm hS hS, inf_idem, hS]; norm_num

theorem opposite_centeredIndicators (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : IsOpposite (cellsFromWires S) (cellsFromWires T) :=
  box_eq_zero_of_norm_eq_inner_le (by rw [norm_centeredIndicator hm hS, norm_centeredIndicator hm hT])
    (by rw [gram_centeredIndicators hm hS hT, h, CompleteValuedLattice.val_bot, norm_centeredIndicator hm hS]; norm_num)

theorem half_integer_mass_zero_and_step_eq : (cellsFromWires S).extendedGroupLaw = symmetricTwoPointMeasure (1 / 2) :=
  extendedGroupLaw_eq_of_tail _ fun a => by
    rw [symmetricLaw_real_Ici, step_centeredIndicator]
    by_cases h : a ≤ -(1 / 2)
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by linarith), ← mass2, hm]; norm_num
    · by_cases h' : a ≤ 1 / 2 <;> simp only [h, h', ite_true, ite_false, hS, CompleteValuedLattice.val_bot] <;> norm_num

omit hm hS

theorem law_smul_of_symmetricLaw {x : Filtration2 L} {r : ℝ} (hx : x.extendedGroupLaw = symmetricTwoPointMeasure r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).extendedGroupLaw = symmetricTwoPointMeasure (c * r) :=
  extendedGroupLaw_eq_of_tail _ fun a => by
    have pos : (0 : ℝ) < c := by positivity
    simp only [smul_step_of_ne_zero hc, ← distribution_Ici, hx, symmetricLaw_real_Ici, div_le_iff₀' pos, mul_neg]

theorem SupportedIn.box {x y : Filtration2 L} {R R' : ℝ} (hx : SupportedIn x R) (hy : SupportedIn y R') : SupportedIn (x ⊞₂ y) (R + R') where
  low a ha := top_unique <| by
    refine le_trans ?_ ((x ⊞₂ y).anti (ha.trans_eq (neg_add R R')))
    simpa [hx.low _ le_rfl, hy.low _ le_rfl] using inf_step_le_box_step_add x y (-R) (-R')
  high a ha := bot_unique <| by
    refine (sum_step_le (z := const (R + R')) (fun b c => ?_) a).trans (step_const_of_lt ha).le
    by_cases hb : R < b
    · simp [hx.high b hb]
    by_cases hc : R' < c
    · simp [hy.high c hc]
    rw [step_const_of_le (by linarith)]
    exact le_top

theorem SupportedIn.map2 {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hWitness) (ht) {x : Filtration2 L} {R : ℝ} (hx : SupportedIn x R) :
    SupportedIn (map2 f hWitness ht x) R where
  low a ha := by rw [step_map, hx.low a ha, ht]
  high a ha := by rw [step_map, hx.high a ha, map_bot_of_val_eq f hWitness]

theorem law_real_Ico_eq_step_sub (x : Filtration2 L) {a b : ℝ} (h : a ≤ b) : x.extendedGroupLaw.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, distribution_Ici, distribution_Ici]
end AuxiliaryTheory.PrimeCoordinates.ProjectiveTripleExtensions
