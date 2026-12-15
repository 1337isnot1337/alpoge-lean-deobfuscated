import RationalAbc.LocalEstimate.FiltrationApproximation

/-!
# A symmetric two-point perturbation

Subtract 1/2 from an indicator. On (−1/2,1/2] its step is S.
If total mass is one and val S = 1/2, both levels ±1/2 have equal
mass. Two such subspaces with zero intersection give opposite
filtrations. Cancellation on a test U only requires that each
intersection with U has half the value of U.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MeasureTheory Set RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration
open scoped NNReal ENNReal
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval
variable {L : Type*} [CompleteValuedLattice L]

-- Project 11 · P.M96664 · lines 16–28
def twoPoint (c : ℝ) : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac c + Measure.dirac (-c))

theorem twoPoint_apply (c : ℝ) (s : Set ℝ) : twoPoint c s = (s.indicator 1 c + s.indicator 1 (-c)) / 2 := by
  simp [twoPoint, ENNReal.div_eq_inv_mul, mul_add]

instance (c : ℝ) : IsProbabilityMeasure (twoPoint c) :=
  ⟨by rw [twoPoint_apply, indicator_univ, Pi.one_apply, Pi.one_apply, one_add_one_eq_two,
    ENNReal.div_self (by simp) (by simp)]⟩

theorem twoPoint_Ici (c a : ℝ) :
    (twoPoint c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  rw [Measure.real, twoPoint_apply]
  by_cases h : a ≤ c <;> by_cases h' : a ≤ -c <;> simp [h, h', one_add_one_eq_two, ENNReal.div_self]

-- Project 11 · P.M96664 · lines 30–48
def halfIndicator (S : L) : LatticeFiltration L := (indicatorFiltration S).translate (-(1 / 2))

theorem step_halfIndicator (S : L) (a : ℝ) : (halfIndicator S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [halfIndicator, step_translate, step_indicator]
  congr 1
  · exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  · congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩

theorem bounded_halfIndicator (S : L) : BoundedLevels (halfIndicator S) (1 / 2) where
  low a ha := by rw [step_halfIndicator, ite_eq_left ha]
  high a ha := by rw [step_halfIndicator, ite_eq_right (by linarith), ite_eq_right ha.not_ge]

theorem inner_halfIndicator (z : LatticeFiltration L) (S : L) : coneInner z (halfIndicator S) = coneInner z (indicatorFiltration S) - z.firstMoment / 2 := by
  rw [halfIndicator, coneInner_translate_right]; ring

theorem cancels_halfIndicator {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    CancelsOnIndicator (halfIndicator S) (halfIndicator T) U := by
  rw [CancelsOnIndicator, inner_halfIndicator, inner_halfIndicator, coneInner_indicator_indicator, coneInner_indicator_indicator, firstMoment_indicator, hS, hT]; ring

-- Project 11 · P.M96664 · lines 50–72
variable (hm : totalValue L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

theorem firstMoment_halfIndicator : (halfIndicator S).firstMoment = 0 := by rw [halfIndicator, firstMoment_translate, firstMoment_indicator, hm, hS]; ring

theorem pair_halfIndicator (hT : val T = 1 / 2) : coneInner (halfIndicator S) (halfIndicator T) = val (S ⊓ T) - 1 / 4 := by
  rw [inner_halfIndicator, firstMoment_halfIndicator hm hS, coneInner_comm, inner_halfIndicator, coneInner_indicator_indicator, firstMoment_indicator, hT, inf_comm]; ring

theorem norm_halfIndicator : coneNorm (halfIndicator S) = 1 / 2 := by
  refine (sq_eq_sq₀ (coneNorm_nonneg _) (by norm_num)).1 ?_
  rw [← coneInner_self, pair_halfIndicator hm hS hS, inf_idem, hS]; norm_num

theorem opposite_halfIndicator (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : IsOpposite (halfIndicator S) (halfIndicator T) :=
  opposite_of_inner_le (by rw [norm_halfIndicator hm hS, norm_halfIndicator hm hT])
    (by rw [pair_halfIndicator hm hS hT, h, CompleteValuedLattice.val_bot, norm_halfIndicator hm hS]; norm_num)

theorem distribution_halfIndicator : (halfIndicator S).distribution = twoPoint (1 / 2) :=
  distribution_eq_of_tail _ fun a => by
    rw [twoPoint_Ici, step_halfIndicator]
    by_cases h : a ≤ -(1 / 2)
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by linarith), ← totalValue, hm]; norm_num
    · by_cases h' : a ≤ 1 / 2 <;> simp only [h, h', ite_true, ite_false, hS, CompleteValuedLattice.val_bot] <;> norm_num


-- Project 11 · P.M96664 · lines 73–79
omit hm hS

theorem distribution_smul_twoPoint {x : LatticeFiltration L} {r : ℝ} (hx : x.distribution = twoPoint r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).distribution = twoPoint (c * r) :=
  distribution_eq_of_tail _ fun a => by
    have pos : (0 : ℝ) < c := by positivity
    simp only [step_smul_of_ne_zero hc, ← distribution_Ici, hx, twoPoint_Ici, div_le_iff₀' pos, mul_neg]

-- Project 11 · P.M96664 · lines 81–100
theorem bounded_box {x y : LatticeFiltration L} {R R' : ℝ} (hx : BoundedLevels x R) (hy : BoundedLevels y R') : BoundedLevels (x ⊞₂ y) (R + R') where
  low a ha := top_unique <| by
    refine le_trans ?_ ((x ⊞₂ y).anti (ha.trans_eq (neg_add R R')))
    simpa [hx.low _ le_rfl, hy.low _ le_rfl] using inf_le_step_box x y (-R) (-R')
  high a ha := bot_unique <| by
    refine (step_box_le (z := const (R + R')) (fun b c => ?_) a).trans (step_const_of_lt ha).le
    by_cases hb : R < b
    · simp [hx.high b hb]
    by_cases hc : R' < c
    · simp [hy.high c hc]
    rw [step_const_of_le (by linarith)]
    exact le_top

theorem bounded_mapPreserving {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hv) (ht) {x : LatticeFiltration L} {R : ℝ} (hx : BoundedLevels x R) :
    BoundedLevels (mapPreserving f hv ht x) R where
  low a ha := by rw [step_map, hx.low a ha, ht]
  high a ha := by rw [step_map, hx.high a ha, map_bot_of_val_eq f hv]

theorem distribution_Ico (x : LatticeFiltration L) {a b : ℝ} (h : a ≤ b) : x.distribution.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, distribution_Ici, distribution_Ici]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval
