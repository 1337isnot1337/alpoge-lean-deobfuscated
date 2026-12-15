import RationalAbc.LocalEstimate.FiltrationCuts
import RationalAbc.LocalEstimate.FiltrationBounds

/-!
# Opposite filtrations, level bounds and preservation of pairings

Archive P.M58294. An opposite pair has disjoint steps when the
thresholds sum to a positive number. Conversely, that disjointness
and a nonnegative sum of first moments force opposition. This makes
the effect of translating the two filtrations by c and −c explicit.

For filtrations bounded by R, a uniform lattice-distance bound η
between corresponding steps implies a distance bound 2R√η. First
integrate the levelwise distance on (−R,R], then use the second
moment of the joint measure. Truncating gives the general estimate
with one additional tail term for each filtration.

A one-sided bound on the mapped pairing gives equality for a
filtration whose steps are trivial or drawn from the first one.
The initial symmetry of cancellation is proved in SpectralTransport.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
namespace LatticeFiltration
open MetricCone ValuedLattice
variable {L : Type*} [CompleteValuedLattice L] {x x' n n' y : LatticeFiltration L} {S T : L}

theorem IsOpposite.cancelsOnIndicator_sup_inf (h : IsOpposite x x') (hS : CancelsOnIndicator x x' S) (hT : CancelsOnIndicator x x' T) :
    CancelsOnIndicator x x' (S ⊔ T) ∧ CancelsOnIndicator x x' (S ⊓ T) := by
  unfold CancelsOnIndicator at *
  constructor <;> linarith [h.coneInner_sum_nonpos (indicatorFiltration (S ⊔ T)), h.coneInner_sum_nonpos (indicatorFiltration (S ⊓ T)), coneInner_indicator_supermodular x S T,
    coneInner_indicator_supermodular x' S T]

theorem cancelsOnIndicator_bot (x x' : LatticeFiltration L) : CancelsOnIndicator x x' ⊥ := by simp [CancelsOnIndicator, indicator_bot]

theorem IsOpposite.firstMoment_add_eq_zero (h : IsOpposite x x') : x.firstMoment + x'.firstMoment = 0 := by rw [← firstMoment_box, h, firstMoment_zero]

theorem IsOpposite.cancelsOnIndicator_top (h : IsOpposite x x') : CancelsOnIndicator x x' ⊤ := by
  simpa [CancelsOnIndicator, indicator_top, coneInner_const] using h.firstMoment_add_eq_zero

theorem IsOpposite.cancelsOnIndicator_finset_sup (h : IsOpposite x x') {J : Type*} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, CancelsOnIndicator x x' (A j)) : CancelsOnIndicator x x' (s.sup A) :=
  Finset.sup_induction (cancelsOnIndicator_bot x x') (fun _ a _ b => (h.cancelsOnIndicator_sup_inf a b).1) hA

theorem CancelsOnIndicator.smul (h : CancelsOnIndicator x x' S) (c : ℝ≥0) : CancelsOnIndicator (c • x) (c • x') S := by
  rw [CancelsOnIndicator, coneInner_smul_right, coneInner_smul_right, ← mul_add, h, mul_zero]

theorem IsOpposite.eq_of_cancelsOnSteps (h : IsOpposite x x') (h' : IsOpposite x y) (hy : CancelsOnSteps x x' y) : y = x' :=
  h.box_right_injective hy h.cancels_right (Eq.trans h'.symm (Eq.symm h.symm))

theorem IsOpposite.step_inf_eq_bot_of_pos (h : IsOpposite x x') {a b : ℝ} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  have := inf_le_step_box x x' a b
  rwa [h, zero_eq_const, step_const_of_lt hab, le_bot_iff] at this

theorem isOpposite_of_step_inf_eq_bot (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥) (hm : 0 ≤ x.firstMoment + x'.firstMoment) : IsOpposite x x' := by
  refine box_eq_of_steps_and_firstMoment (fun a b => ?_) (by rwa [firstMoment_zero])
  rcases le_or_gt (a + b) 0 with hab | hab
  · rw [zero_eq_const, step_const_of_le hab]; exact le_top
  · rw [h a b hab]; exact bot_le

theorem IsOpposite.translate (h : IsOpposite x x') (c : ℝ) : IsOpposite (x.translate c) (x'.translate (-c)) :=
  isOpposite_of_step_inf_eq_bot (fun a b hab => h.step_inf_eq_bot_of_pos (by linarith))
    (by rw [firstMoment_translate, firstMoment_translate]; linarith [h.firstMoment_add_eq_zero])

theorem IsOpposite.dist_of_opposites (hx : IsOpposite x x') (hn : IsOpposite n n') (h : CancelsOnSteps n n' x') (h' : CancelsOnSteps x x' n) :
    dist x' n' = dist x n := by
  rw [hn.cancelsOnSteps_iff] at h
  rw [hx.cancelsOnSteps_iff, coneInner_comm n, coneInner_comm n] at h'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq, (opposite_formulas hx).1, (opposite_formulas hn).1]
  linarith

theorem truncate_smul {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ≥0) (x : LatticeFiltration L) : (c • x).truncate (c * A) = c • x.truncate A := by
  have hc' : (0 : ℝ) < c := by positivity
  ext a
  rw [step_truncate, step_smul_of_ne_zero hc, step_smul_of_ne_zero hc, step_truncate]
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl) <;> rw [div_le_iff₀' hc', NNReal.coe_mul]
  rw [mul_neg]

theorem dist_le_of_bounded_steps {R η : ℝ} (hR : 0 ≤ R) (hx : BoundedLevels x R) (hy : BoundedLevels y R)
    (h : ∀ a, latticeDistance (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη : 0 ≤ η := (valDist_nonneg _ _).trans (h 0)
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (jointMeasure x y) := (integrable_fst x y).sub (integrable_snd x y)
  have hReflectedIntegrable : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (jointMeasure x y) := (integrable_snd x y).sub (integrable_fst x y)
  have integrable_steps (x y : LatticeFiltration L) :
      Integrable fun a => rel (x.step a) (y.step a) := by
    simpa only [sub_zero] using integrable_rel x y 0 le_rfl
  have swap : ∫ p, max (p.2 - p.1) 0 ∂jointMeasure x y = ∫ a, rel (y.step a) (x.step a) := by
    rw [← integral_posPart_sub_eq_integral_rel, jointMeasure_swap x y, integral_map measurable_swap.aemeasurable (by fun_prop)]
    rfl
  have abs : ∫ p, |p.1 - p.2| ∂jointMeasure x y = ∫ a, latticeDistance (x.step a) (y.step a) := by
    simp only [distance_eq_sum]
    rw [integral_add (integrable_steps x y) (integrable_steps y x), ← swap, ← integral_posPart_sub_eq_integral_rel,
      ← integral_add int.pos_part hReflectedIntegrable.pos_part]
    congr 1
    ext p
    rw [← neg_sub p.1 p.2, max_zero_add_max_neg_zero_eq_abs_self]
  have bound : ∫ a, latticeDistance (x.step a) (y.step a) ≤ 2 * R * η := by
    have e : ∫ a, (Ioc (-R) R).indicator (fun _ => η) a = 2 * R * η := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
        smul_eq_mul]
      ring
    rw [← e]
    refine integral_mono_of_nonneg (ae_of_all _ fun a => valDist_nonneg _ _)
      ((integrable_indicator_iff measurableSet_Ioc).2 (by simp)) (ae_of_all _ fun a => ?_)
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a
    · simp only [indicator_of_notMem ha]
      rcases not_and_or.1 ha with l | l
      · rw [hx.low a (not_lt.1 l), hy.low a (not_lt.1 l), valDist_self]
      · rw [hx.high a (not_le.1 l), hy.high a (not_le.1 l), valDist_self]
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ((sq_bounds_of_boundedLevels hx hy).1.trans ?_)
  rw [abs, mul_pow, Real.sq_sqrt hη, sq, mul_assoc (2 * R)]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

theorem dist_le_of_steps {η : ℝ} (h : ∀ a, latticeDistance (x.step a) (y.step a) ≤ η) (A : ℝ≥0) :
    dist x y ≤ dist x (x.truncate A) + dist y (y.truncate A) + 2 * A * √η := by
  have hClose : dist (x.truncate A) (y.truncate A) ≤ 2 * A * √η :=
    dist_le_of_bounded_steps A.2 (boundedLevels_truncate x A) (boundedLevels_truncate y A) fun a => by
      rw [step_truncate, step_truncate]
      split_ifs
      exacts [(valDist_self _).trans_le ((valDist_nonneg _ _).trans (h a)), h a,
        (valDist_self _).trans_le ((valDist_nonneg _ _).trans (h a))]
  linarith [dist_triangle4 x (x.truncate A) (y.truncate A) y, dist_comm y (y.truncate A)]

theorem dist_truncate_eq_of_distribution {L' : Type*} [CompleteValuedLattice L'] {y : LatticeFiltration L'} (h : x.distribution = y.distribution) (A : ℝ≥0) :
    dist x (x.truncate A) = dist y (y.truncate A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_truncate_sq, dist_truncate_sq, h]

section Map
variable {L' : Type*} [CompleteValuedLattice L'] (f : L →o L') (hVal : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem map_indicator_inner_eq {V : LatticeFiltration L} (h : coneInner (mapPreserving f hVal ht V) (mapPreserving f hVal ht y) ≤ coneInner V y) (a : ℝ) :
    coneInner (indicatorFiltration (f (V.step a))) (mapPreserving f hVal ht y) = coneInner (indicatorFiltration (V.step a)) y := by
  rw [← step_map f hVal ht, coneInner_indicator_step, coneInner_indicator_step, jointMeasure_map_of_coneInner_le f hVal ht h]

theorem map_coneInner_eq_of_step_range {V : LatticeFiltration L} (h : coneInner (mapPreserving f hVal ht V) (mapPreserving f hVal ht y) ≤ coneInner V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    coneInner (mapPreserving f hVal ht x) (mapPreserving f hVal ht y) = coneInner x y := by
  rw [coneInner_eq_integral_steps, coneInner_eq_integral_steps x y, firstMoment_mapPreserving]
  congr 1
  ext a
  congr 1
  rcases hx a with e | e | ⟨b, e⟩ <;> rw [step_map, e]
  · rw [ht, indicator_top, indicator_top, coneInner_const, coneInner_const, firstMoment_mapPreserving]
  · rw [map_bot_of_val_eq f hVal, indicator_bot, indicator_bot, coneInner_zero_left, coneInner_zero_left]
  · exact map_indicator_inner_eq f hVal ht h b
end Map

end LatticeFiltration
end LinearSystems
end RationalAbcReading.LocalGeometry
end
