import RationalAbc.LocalEstimate.FiltrationPairing
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Completing the metric on filtrations

P.M60512 identifies the shifted relative integral with the integral
of the positive part of p₁ − p₂ − r for the joint measure. Integrating
over positive shifts in both directions gives the square of the
filtration distance as the integral of (p₁ − p₂)².

P.M95757 splits a shift between two successive comparisons. Optimizing
the split yields the triangle inequality. A bound on the integral of
the pointwise lattice distance recovers equality from zero distance.

P.M11502 constructs finite-range approximations by rounding down on a
mesh and clipping to a bounded interval. In P.M02727 a sequence with
geometrically decreasing tail bounds converges at almost every level.
An antitone left-continuous representative has the required integrable
tails by the uniform second moment bound. This gives convergence in the
filtration distance. P.M53332 packages the metric, density of finite
filtrations and completeness.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry

-- Project 11 · P.M60512
section
open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace LinearSystems.FiltrationMeasures
open ValuedLattice LatticeFiltration
variable {L : Type*} [CompleteValuedLattice L]

theorem jointMeasure_Ici_prod_Iio (x y : LatticeFiltration L) (a b : ℝ) :
    jointMeasure x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have h := measureReal_union (μ := jointMeasure x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, jointMeasure_Ici_prod_univ, jointMeasure_Ici_prod_Ici] at h
  rw [rel, h, add_sub_cancel_right, ofReal_measureReal]

theorem measurable_shifted_step_rel (x y : LatticeFiltration L) (r : ℝ) : Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => ValuedLattice.val_mono (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step (a - r)) := fun a b h =>
    ValuedLattice.val_mono (inf_le_inf (x.anti h) (y.anti (sub_le_sub_right h r)))
  exact m₁.measurable.sub m₂.measurable

theorem lintegral_shifted_step_rel (x y : LatticeFiltration L) (r : ℝ) : ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointMeasure x y := by
  have hs : MeasurableSet {q : ℝ × ℝ × ℝ | q.1 ≤ q.2.1 ∧ q.2.2 < q.1 - r} := by measurability
  have swap := (Measure.prod_apply (μ := volume) (ν := jointMeasure x y) hs).symm.trans (Measure.prod_apply_symm hs)
  simp only [← jointMeasure_Ici_prod_Iio]
  refine swap.trans (lintegral_congr fun p => ?_)
  rw [show p.1 - p.2 - r = p.1 - (p.2 + r) by ring, ← Real.volume_Ioc]
  congr 1
  ext a
  simp [and_comm, lt_sub_iff_add_lt]

theorem memLp_joint_sub (x y : LatticeFiltration L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (jointMeasure x y) :=
  (memLp_fst_jointMeasure x y).sub (memLp_snd_jointMeasure x y)

theorem integrable_shifted_pos_part (x y : LatticeFiltration L) (r : ℝ) : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (jointMeasure x y) :=
  (((memLp_joint_sub x y).integrable one_le_two).sub (integrable_const r)).pos_part

theorem ofReal_integral_shifted_posPart (x y : LatticeFiltration L) (r : ℝ) : ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂jointMeasure x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂jointMeasure x y := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_shifted_pos_part x y r) (.of_forall fun p => le_max_right _ _)]
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_left]

theorem integrable_rel (x y : LatticeFiltration L) (r : ℝ) : Integrable fun a => rel (x.step a) (y.step (a - r)) := by
  refine ⟨(measurable_shifted_step_rel x y r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun a => rel_nonneg _ _), lintegral_shifted_step_rel, ← ofReal_integral_shifted_posPart]
  exact ENNReal.ofReal_lt_top

theorem shiftedRelativeIntegral_nonneg (x y : LatticeFiltration L) (r : ℝ) : 0 ≤ shiftedRelativeIntegral x y r := integral_nonneg fun _ => rel_nonneg _ _

theorem ofReal_shiftedRelativeIntegral (x y : LatticeFiltration L) (r : ℝ) :
    ENNReal.ofReal (shiftedRelativeIntegral x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_rel x y r) (.of_forall fun _ => rel_nonneg _ _)

theorem shiftedRelativeIntegral_eq_integral_posPart (x y : LatticeFiltration L) (r : ℝ) : shiftedRelativeIntegral x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂jointMeasure x y := by
  refine (ENNReal.ofReal_eq_ofReal_iff (shiftedRelativeIntegral_nonneg x y r) (integral_nonneg fun p => le_max_right _ _)).1 ?_
  rw [ofReal_shiftedRelativeIntegral, lintegral_shifted_step_rel]
  exact (ofReal_integral_shifted_posPart x y r).symm

theorem shiftedRelativeIntegral_antitone (x y : LatticeFiltration L) : Antitone (shiftedRelativeIntegral x y) := fun r r' h =>
  integral_mono (integrable_rel x y r') (integrable_rel x y r) fun a =>
    rel_anti_right _ (y.anti (sub_le_sub_left h a))

theorem lintegral_posPart_sub_Ioi (u : ℝ) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  have cut : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ∫⁻ r in Ioc (0:ℝ) (max u 0), ENNReal.ofReal (u - r) := by
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_right u 0), lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      setLIntegral_eq_zero measurableSet_Ioi, add_zero]
    exact fun r hr => ENNReal.ofReal_of_nonpos (sub_nonpos.2 ((le_max_left u 0).trans (le_of_lt hr)))
  rcases le_total u 0 with h | h
  · simp [cut, h]
  · rw [cut, max_eq_left h, ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
      ← intervalIntegral.integral_of_le h]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    ring

theorem integrable_posPart_sq_div_two (x y : LatticeFiltration L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (jointMeasure x y) :=
  (memLp_joint_sub x y).pos_part.integrable_sq.div_const 2

theorem lintegral_shiftedRelativeIntegral_Ioi (x y : LatticeFiltration L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (shiftedRelativeIntegral x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointMeasure x y) := by
  simp only [ofReal_shiftedRelativeIntegral, lintegral_shifted_step_rel]
  rw [lintegral_lintegral_swap (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal (integrable_posPart_sq_div_two x y) (.of_forall fun p => by positivity)]
  simp only [lintegral_posPart_sub_Ioi]

theorem integrableOn_shiftedRelativeIntegral (x y : LatticeFiltration L) : IntegrableOn (shiftedRelativeIntegral x y) (Ioi 0) := by
  refine ⟨(shiftedRelativeIntegral_antitone x y).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (shiftedRelativeIntegral_nonneg x y)), lintegral_shiftedRelativeIntegral_Ioi]
  exact ENNReal.ofReal_lt_top

theorem integral_shiftedRelativeIntegral_Ioi (x y : LatticeFiltration L) :
    ∫ r in Ioi (0:ℝ), shiftedRelativeIntegral x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂jointMeasure x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (shiftedRelativeIntegral_nonneg x y)) (integral_nonneg fun p => by positivity),
    ← lintegral_shiftedRelativeIntegral_Ioi, ofReal_integral_eq_lintegral_ofReal (integrableOn_shiftedRelativeIntegral x y) (.of_forall (shiftedRelativeIntegral_nonneg x y))]

theorem filtrationDist_sq_eq_sum_integrals (x y : LatticeFiltration L) :
    filtrationDist x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), shiftedRelativeIntegral x y r) + ∫ r in Ioi (0:ℝ), shiftedRelativeIntegral y x r) := by
  rw [filtrationDist, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (shiftedRelativeIntegral_nonneg _ _ _) (shiftedRelativeIntegral_nonneg _ _ _))),
    integral_add (integrableOn_shiftedRelativeIntegral x y) (integrableOn_shiftedRelativeIntegral y x)]

theorem filtrationDist_sq_eq_integral (x y : LatticeFiltration L) : filtrationDist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointMeasure x y := by
  have int := integrable_posPart_sq_div_two y x
  rw [jointMeasure_swap x y] at int
  have hSwappedIntegrable : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (jointMeasure x y) := int.comp_measurable measurable_swap
  rw [filtrationDist_sq_eq_sum_integrals, integral_shiftedRelativeIntegral_Ioi, integral_shiftedRelativeIntegral_Ioi, jointMeasure_swap x y, integral_map (by fun_prop) (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (integrable_posPart_sq_div_two x y) hSwappedIntegrable, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  rcases le_total p.1 p.2 with h | h
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring

end LinearSystems.FiltrationMeasures
end

-- Project 11 · P.M11502
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
namespace LinearSystems.FiltrationMeasures
open ValuedLattice LatticeFiltration
variable {L : Type*} [CompleteValuedLattice L]

theorem jointMeasure_eq_map_graph {x y : LatticeFiltration L} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (h : ∀ b, ((∀ s, b ≤ φ s) ∧ y.step b = ⊤) ∨ ((∀ s, φ s < b) ∧ y.step b = ⊥) ∨
      ∃ c, (∀ s, b ≤ φ s ↔ c ≤ s) ∧ y.step b = x.step c) : jointMeasure x y = x.distribution.map fun s => (s, φ s) := by
  refine jointMeasure_unique x y fun a b => ?_
  rw [map_measureReal_apply (measurable_id'.prodMk hφ) (measurableSet_Ici.prod measurableSet_Ici)]
  rcases h b with ⟨hs, e⟩ | ⟨hs, e⟩ | ⟨c, hs, e⟩
  · rw [e, inf_top_eq, ← distribution_Ici]
    congr 1
    ext s
    simp [hs]
  · rw [e, inf_bot_eq, CompleteValuedLattice.val_bot, ← measureReal_empty (μ := x.distribution)]
    congr 1
    ext s
    simp [hs]
  · rw [e, ← x.anti.map_sup, ← distribution_Ici]
    congr 1
    ext s
    simp [hs]

def clippedFloor (A δ s : ℝ) : ℝ := max (-A) (min A (δ * ⌊s / δ⌋))

theorem measurable_clippedFloor (A δ : ℝ) : Measurable (clippedFloor A δ) := by unfold clippedFloor; fun_prop

theorem jointMeasure_discretize_truncate (x : LatticeFiltration L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    jointMeasure x ((x.discretize δ 0 hδ).truncate A) = x.distribution.map fun s => (s, clippedFloor A δ s) := by
  refine jointMeasure_eq_map_graph (measurable_clippedFloor A δ) fun b => ?_
  rw [step_truncate]
  split_ifs with h₁ h₂
  · exact .inl ⟨fun s => h₁.trans (le_max_left _ _), rfl⟩
  · refine .inr (.inr ⟨_, fun s => ?_, rfl⟩)
    rw [clippedFloor, le_max_iff, or_iff_right h₁, le_min_iff, and_iff_right h₂, zero_add, sub_zero, ← div_le_iff₀' hδ,
      ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ]
  · exact .inr (.inl ⟨fun s => max_lt (not_le.1 h₁) (min_lt_of_left_lt (not_le.1 h₂)), rfl⟩)

theorem abs_sub_clippedFloor_le {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (s : ℝ) : |s - clippedFloor A δ s| ≤ δ + max (|s| - A) 0 := by
  have h₁ : δ * ⌊s / δ⌋ ≤ s := (le_div_iff₀' hδ).1 (Int.floor_le _)
  have h₂ : s < δ * (⌊s / δ⌋ + 1) := (div_lt_iff₀' hδ).1 (Int.lt_floor_add_one _)
  have h₃ := le_max_left (|s| - A) 0
  have h₄ := le_max_right (|s| - A) 0
  have h₅ := le_abs_self s
  have h₆ := neg_le_abs s
  generalize max (|s| - A) 0 = m at *
  rw [clippedFloor, abs_le, max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem tendsto_clippedFloor_sq_error {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : MemLp (fun s : ℝ => s) 2 μ) :
    Tendsto (fun n : ℕ => ∫ s, (s - clippedFloor n (1 / (n + 1)) s) ^ 2 ∂μ) atTop (𝓝 0) := by
  have hClipError : ∀ (n : ℕ) s, |s - clippedFloor n (1 / (n + 1)) s| ≤ 1 / (n + 1) + max (|s| - n) 0 := fun n s =>
    abs_sub_clippedFloor_le n.cast_nonneg Nat.one_div_pos_of_nat s
  have habs : MemLp (fun s : ℝ => |s|) 2 μ := hμ.abs
  have bound : MemLp (fun s : ℝ => 1 + |s|) 2 μ := (memLp_const (1 : ℝ)).add habs
  have hMeasurable : ∀ n : ℕ, Measurable fun s => (s - clippedFloor n (1 / (n + 1)) s) ^ 2 := fun n =>
    (measurable_id'.fun_sub (measurable_clippedFloor n (1 / (n + 1)))).pow_const 2
  have dom : ∀ (n : ℕ) s, ‖(s - clippedFloor n (1 / (n + 1)) s) ^ 2‖ ≤ (1 + |s|) ^ 2 := fun n s => by
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((hClipError n s).trans (add_le_add ?_ ?_)) 2
    · exact div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) (by positivity)
    · exact max_le (sub_le_self _ n.cast_nonneg) (abs_nonneg s)
  have point : ∀ s, Tendsto (fun n : ℕ => s - clippedFloor n (1 / (n + 1)) s) atTop (𝓝 0) := fun s => by
    refine squeeze_zero_norm' (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |s|] with n hn
    have := hClipError n s
    rwa [max_eq_right (sub_nonpos.2 hn), add_zero] at this
  have lim := tendsto_integral_of_dominated_convergence _ (fun n => (hMeasurable n).aestronglyMeasurable)
    bound.integrable_sq (fun n => .of_forall (dom n)) (.of_forall fun s => (point s).pow 2)
  simpa using lim

theorem dist_sq_discretize_truncate (x : LatticeFiltration L) (A : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    filtrationDist x ((x.discretize δ 0 hδ).truncate A) ^ 2 = ∫ s, (s - clippedFloor A δ s) ^ 2 ∂x.distribution := by
  rw [filtrationDist_sq_eq_integral, jointMeasure_discretize_truncate, integral_map (measurable_id'.prodMk (measurable_clippedFloor _ _)).aemeasurable
    (by fun_prop)]

theorem finite_range_discretize_truncate (x : LatticeFiltration L) {δ : ℝ} (hδ : 0 < δ) (A : ℝ≥0) :
    (range ((x.discretize δ 0 hδ).truncate A).step).Finite := by
  refine (((finite_Icc ⌈(-A - 0) / δ⌉ ⌈(A - 0) / δ⌉).image fun k : ℤ => x.step (0 + δ * k)).insert ⊥
    |>.insert ⊤).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [step_truncate]
  split_ifs with h₁ h₂
  · simp
  · refine .inr (.inr ⟨⌈(a - 0) / δ⌉, ⟨Int.ceil_mono ?_, Int.ceil_mono ?_⟩, rfl⟩) <;> gcongr
    exact (not_le.1 h₁).le
  · simp

theorem exists_finite_step_approx (x : LatticeFiltration L) {ε : ℝ} (hε : 0 < ε) : ∃ y : LatticeFiltration L, (range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ filtrationDist x y < ε := by
  obtain ⟨n, hn⟩ := ((tendsto_clippedFloor_sq_error (memLp_two_id x)).eventually_lt_const (pow_pos hε 2)).exists
  rw [← NNReal.coe_natCast n, ← dist_sq_discretize_truncate x n (by positivity)] at hn
  refine ⟨_, finite_range_discretize_truncate x _ n, fun a => ?_, lt_of_pow_lt_pow_left₀ 2 hε.le hn⟩
  rw [step_truncate]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]

end LinearSystems.FiltrationMeasures
end

-- Project 11 · P.M95757
section
open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace LinearSystems.FiltrationMeasures
open ValuedLattice LatticeFiltration
variable {L : Type*} [CompleteValuedLattice L]

theorem filtrationDist_nonneg (x y : LatticeFiltration L) : 0 ≤ filtrationDist x y := Real.sqrt_nonneg _

theorem shiftedRelativeIntegral_eq_zero_of_step_le {x y : LatticeFiltration L} {r : ℝ} (h : ∀ a, x.step a ≤ y.step (a - r)) : shiftedRelativeIntegral x y r = 0 := by
  simp only [shiftedRelativeIntegral, fun a => relative_zero (h a), integral_zero]

theorem filtrationDist_self (x : LatticeFiltration L) : filtrationDist x x = 0 := by
  have zero : ∫ r in Ioi (0:ℝ), shiftedRelativeIntegral x x r = 0 := setIntegral_eq_zero_of_forall_eq_zero fun r hr =>
    shiftedRelativeIntegral_eq_zero_of_step_le fun a => x.anti (sub_le_self a (le_of_lt hr))
  simpa [zero] using filtrationDist_sq_eq_sum_integrals x x

theorem shiftedRelativeIntegral_add_le (x y z : LatticeFiltration L) (r r' : ℝ) : shiftedRelativeIntegral x z (r + r') ≤ shiftedRelativeIntegral x y r + shiftedRelativeIntegral y z r' := by
  have shift : shiftedRelativeIntegral y z r' = ∫ a, rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integral_sub_right_eq_self (fun a => rel (y.step a) (z.step (a - r'))) r).symm
  have int : Integrable fun a => rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integrable_rel y z r').comp_sub_right r
  rw [shift, shiftedRelativeIntegral, shiftedRelativeIntegral, ← integral_add (integrable_rel x y r) int]
  refine integral_mono (integrable_rel x z _) ((integrable_rel x y r).add int) fun a => ?_
  simp only [sub_add_eq_sub_sub]
  exact rel_triangle _ _ _

theorem integral_shiftedRelativeIntegral_weighted_le (x y z : LatticeFiltration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), shiftedRelativeIntegral x z r ≤ s⁻¹ * (∫ r in Ioi (0:ℝ), shiftedRelativeIntegral x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), shiftedRelativeIntegral y z r := by
  have int : ∀ (x y : LatticeFiltration L) {s : ℝ}, 0 < s → IntegrableOn (fun r => shiftedRelativeIntegral x y (s * r)) (Ioi 0) := fun x y s hs =>
    (integrableOn_Ioi_comp_mul_left_iff (shiftedRelativeIntegral x y) 0 hs).2 (by simpa using integrableOn_shiftedRelativeIntegral x y)
  have scale : ∀ (x y : LatticeFiltration L) {s : ℝ}, 0 < s →
      s⁻¹ * ∫ r in Ioi (0:ℝ), shiftedRelativeIntegral x y r = ∫ r in Ioi (0:ℝ), shiftedRelativeIntegral x y (s * r) := fun x y s hs => by
    rw [integral_comp_mul_left_Ioi (shiftedRelativeIntegral x y) 0 hs, mul_zero, smul_eq_mul]
  rw [scale x y hs, scale y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine integral_mono (integrableOn_shiftedRelativeIntegral x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have := shiftedRelativeIntegral_add_le x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at this

theorem filtrationDist_sq_weighted_le (x y z : LatticeFiltration L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    filtrationDist x z ^ 2 ≤ s⁻¹ * filtrationDist x y ^ 2 + t⁻¹ * filtrationDist y z ^ 2 := by
  have h₁ := integral_shiftedRelativeIntegral_weighted_le x y z hs ht h
  have h₂ := integral_shiftedRelativeIntegral_weighted_le z y x ht hs (by linarith)
  simp only [filtrationDist_sq_eq_sum_integrals]
  linarith

theorem filtrationDist_triangle (x y z : LatticeFiltration L) : filtrationDist x z ≤ filtrationDist x y + filtrationDist y z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = filtrationDist x y + ε / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = filtrationDist y z + ε / 2 := ⟨_, rfl⟩
  have a₀ : 0 < a := by linarith [filtrationDist_nonneg x y]
  have b₀ : 0 < b := by linarith [filtrationDist_nonneg y z]
  have le : filtrationDist x z ^ 2 ≤ (a + b) ^ 2 :=
    calc filtrationDist x z ^ 2 ≤ (a / (a + b))⁻¹ * filtrationDist x y ^ 2 + (b / (a + b))⁻¹ * filtrationDist y z ^ 2 :=
          filtrationDist_sq_weighted_le x y z (by positivity) (by positivity) (by field_simp)
      _ ≤ (a / (a + b))⁻¹ * a ^ 2 + (b / (a + b))⁻¹ * b ^ 2 := by
          gcongr <;> first | exact filtrationDist_nonneg _ _ | linarith
      _ = (a + b) ^ 2 := by field_simp
  linarith [abs_le_of_sq_le_sq' le (by positivity)]

theorem measurable_step_dist (x y : LatticeFiltration L) : Measurable fun a => latticeDistance (x.step a) (y.step a) := by
  simpa only [distance_eq_sum, sub_zero] using (measurable_shifted_step_rel x y 0).fun_add (measurable_shifted_step_rel y x 0)

theorem lintegral_step_dist_eq_joint (x y : LatticeFiltration L) :
    ∫⁻ a, ENNReal.ofReal (latticeDistance (x.step a) (y.step a)) = ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂jointMeasure x y := by
  have h₁ := lintegral_shifted_step_rel x y 0
  have h₂ := lintegral_shifted_step_rel y x 0
  have m₁ := measurable_shifted_step_rel x y 0
  rw [jointMeasure_swap x y, lintegral_map (by fun_prop) measurable_swap] at h₂
  simp only [sub_zero, Prod.fst_swap, Prod.snd_swap] at h₁ h₂ m₁
  simp only [distance_eq_sum, fun a b => ENNReal.ofReal_add (rel_nonneg (L := L) a b) (rel_nonneg b a)]
  rw [lintegral_add_left m₁.ennreal_ofReal, h₁, h₂, ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun p => ?_
  rcases le_total p.1 p.2 with h | h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero, abs_of_nonneg (sub_nonneg.2 h)]

theorem integrable_step_dist (x y : LatticeFiltration L) : Integrable fun a => latticeDistance (x.step a) (y.step a) := by
  have int : Integrable fun a => rel (x.step a) (y.step (a - 0)) + rel (y.step a) (x.step (a - 0)) :=
    (integrable_rel x y 0).add (integrable_rel y x 0)
  simpa only [distance_eq_sum, sub_zero] using int

theorem integral_step_dist_eq_joint (x y : LatticeFiltration L) : ∫ a, latticeDistance (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂jointMeasure x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => valDist_nonneg _ _) (integrable_step_dist x y).1,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => abs_nonneg _) (by fun_prop), lintegral_step_dist_eq_joint]

theorem integral_sq_le_mass_mul_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  have int := hf.integrable one_le_two
  have hQuadraticNonneg : ∀ t : ℝ, 0 ≤ μ.real univ * (t * t) + (-2 * ∫ ω, f ω ∂μ) * t + ∫ ω, f ω ^ 2 ∂μ := fun t => by
    have expand : ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ =
        μ.real univ * (t * t) + (-2 * t) * (∫ ω, f ω ∂μ) + ∫ ω, f ω ^ 2 ∂μ := by
      have lin : Integrable (fun ω => t * t + (-2 * t) * f ω) μ := (integrable_const _).add (int.const_mul _)
      rw [integral_add lin hf.integrable_sq,
        integral_add (integrable_const _) (int.const_mul _), integral_const, integral_const_mul, smul_eq_mul]
    have nonneg : 0 ≤ ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ :=
      integral_nonneg fun ω => by dsimp only [Pi.zero_apply]; nlinarith [sq_nonneg (t - f ω)]
    linarith
  have := discrim_le_zero hQuadraticNonneg
  rw [discrim] at this
  linarith

theorem integral_step_dist_le (x y : LatticeFiltration L) : ∫ a, latticeDistance (x.step a) (y.step a) ≤ √(totalValue L) * filtrationDist x y := by
  have cs := integral_sq_le_mass_mul_integral_sq (show MemLp (fun p : ℝ × ℝ => |p.1 - p.2|) 2 (jointMeasure x y) from (memLp_joint_sub x y).abs)
  simp only [sq_abs, ← filtrationDist_sq_eq_integral, jointMeasure_univ] at cs
  rw [integral_step_dist_eq_joint]
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (filtrationDist_nonneg x y))).2
  rwa [mul_pow, Real.sq_sqrt CompleteValuedLattice.total_nonneg]

theorem eq_of_filtrationDist_eq_zero {x y : LatticeFiltration L} (h : filtrationDist x y = 0) : x = y := by
  have zero : ∫ a, latticeDistance (x.step a) (y.step a) = 0 :=
    le_antisymm (by simpa [h] using integral_step_dist_le x y) (integral_nonneg fun a => valDist_nonneg _ _)
  rw [integral_eq_zero_iff_of_nonneg (fun a => valDist_nonneg _ _) (integrable_step_dist x y)] at zero
  exact ext_of_dense (Measure.dense_of_ae zero) fun a ha => eq_of_valDist_eq_zero ha

end LinearSystems.FiltrationMeasures
end

-- Project 11 · P.M02727
section
open Filter Topology MeasureTheory Set
open scoped ENNReal
namespace LinearSystems.FiltrationMeasures
open ValuedLattice LatticeFiltration
variable {L : Type*} [CompleteValuedLattice L]

theorem lintegral_le_of_ae_tendsto {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (hEstimate : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) : ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha => (ENNReal.tendsto_ofReal ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop := lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' hEstimate.frequently

theorem lintegral_step_dist_le (x y : LatticeFiltration L) :
    ∫⁻ a, ENNReal.ofReal (latticeDistance (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(totalValue L) * filtrationDist x y) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_step_dist x y) (.of_forall fun a => valDist_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal (integral_step_dist_le x y)

theorem ae_summable_step_dist {x y : ℕ → LatticeFiltration L} (h : Summable fun n => filtrationDist (x n) (y n)) :
    ∀ᵐ a, Summable fun n => latticeDistance ((x n).step a) ((y n).step a) := by
  have hMeasurable : ∀ n, Measurable fun a => ENNReal.ofReal (latticeDistance ((x n).step a) ((y n).step a)) := fun n =>
    (measurable_step_dist _ _).ennreal_ofReal
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (latticeDistance ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (hMeasurable n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => lintegral_step_dist_le (x n) (y n))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (Real.sqrt_nonneg _) (filtrationDist_nonneg _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hMeasurable) fin] with a ha
  simpa only [ENNReal.toReal_ofReal (valDist_nonneg _ _)] using ENNReal.summable_toReal ha.ne

theorem exists_subseq_step_dist_tendsto_zero {x : ℕ → LatticeFiltration L} {y : LatticeFiltration L} (h : Tendsto (fun n => filtrationDist (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ a, Tendsto (fun n => latticeDistance ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, mono, hk⟩ := extraction_forall_of_eventually
    fun n : ℕ => h.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  have sum : Summable fun n => filtrationDist (x (k n)) y :=
    .of_nonneg_of_le (fun n => filtrationDist_nonneg _ _) (fun n => (hk n).le) summable_geometric_two
  exact ⟨k, mono, (ae_summable_step_dist (y := fun _ => y) sum).mono fun a ha => ha.tendsto_atTop_zero⟩

theorem exists_limit_of_summable_dist {s : ℕ → L} (h : Summable fun n => latticeDistance (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n => latticeDistance (s n) b) atTop (𝓝 0) := by
  let := ValuedLattice.toMetricSpace (L := L)
  have hCauchy : CauchySeq s := cauchySeq_of_summable_dist h
  exact exists_limit_of_cauchy s (Metric.cauchySeq_iff.1 hCauchy)

theorem exists_antitone_left_limit_ae {u : ℕ → LatticeFiltration L} (h : ∀ᵐ a, ∃ s, Tendsto (fun n => latticeDistance ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => latticeDistance ((u n).step a) (y a)) atTop (𝓝 0) := by
  let D := {a | ∃ s, Tendsto (fun n => latticeDistance ((u n).step a) s) atTop (𝓝 0)}
  choose! s hs using fun a (ha : a ∈ D) => ha
  let y : ℝ → L := fun a => ⨅ b ∈ D ∩ Iio a, s b
  have anti : Antitone y := fun a a' h => biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  have below : ∀ b ∈ D, ∀ a > b, y a ≤ s b := fun b hb a ha => iInf₂_le b ⟨hb, ha⟩
  have above : ∀ a ∈ D, s a ≤ y a := fun a ha => le_iInf₂ fun b hb =>
    le_of_tendsto_of_le (hs a ha) (hs b hb.1) (.of_forall fun n => (u n).anti (le_of_lt hb.2))
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun b hb => ?_), ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between (show b < a from hb.2)
    exact (iInf₂_le c hc').trans (below b hb.1 c hc)
  · have hValAnti : Antitone fun a => val (y a) := fun a b h => ValuedLattice.val_mono (anti h)
    filter_upwards [h, hValAnti.countable_not_continuousAt.ae_notMem volume] with a ha cont
    have lim : Tendsto (fun b => val (y b)) (𝓝[>] a) (𝓝 (val (y a))) :=
      (not_not.1 cont : ContinuousAt _ a).continuousWithinAt.tendsto
    have le : val (y a) ≤ val (s a) := le_of_tendsto lim <| by
      filter_upwards [self_mem_nhdsWithin] with b hb using ValuedLattice.val_mono (below a ha b hb)
    exact eq_of_le_of_val_le (above a ha) le ▸ hs a ha

theorem weighted_abs_tail_le_secondMoment (x : LatticeFiltration L) : ∫⁻ t in Ioi (0:ℝ), x.distribution {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.distribution) := by
  rw [← lintegral_comp_eq_lintegral_meas_le_mul x.distribution (f := fun s => |s|) (g := fun t => t)
    (.of_forall fun s => abs_nonneg s) (by fun_prop) (fun t _ => by simp)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => le_of_lt ht),
    ofReal_integral_eq_lintegral_ofReal (memLp_two_id x).integrable_sq (.of_forall fun s => sq_nonneg s)]
  refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_
  rw [integral_id, sq_abs]
  nlinarith [sq_nonneg s]

theorem upper_tail_le_second_moment (x : LatticeFiltration L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.distribution) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (weighted_abs_tail_le_secondMoment x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← distribution_Ici, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans hs (le_abs_self s)) _

theorem lower_tail_le_second_moment (x : LatticeFiltration L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (totalValue L - val (x.step (-t)))) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.distribution) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (weighted_abs_tail_le_secondMoment x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← distribution_Iio, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans (lt_neg.1 hs).le (neg_le_abs s)) _

theorem tendsto_val_of_dist_tendsto_zero {s : ℕ → L} {b : L} (h : Tendsto (fun n => latticeDistance (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_val_sub_le_valDist _ _) h)

theorem eq_zero_of_weighted_integrable {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t => t * g t) (Ioi 0)) (hc : 0 ≤ c)
    (h : ∀ t, c ≤ g t) : c = 0 := by
  have : IntegrableOn (fun _ : ℝ => c) (Ioi 1) :=
    (int.mono_set (Ioi_subset_Ioi zero_le_one)).mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg hc]; nlinarith [h t, mem_Ioi.1 ht])
  simpa using (integrableOn_const_iff).1 this

theorem isFiltration_of_ae_limit_bounded {u : ℕ → LatticeFiltration L} {y : ℝ → L} {B : ℝ} (anti : Antitone y) (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n => latticeDistance ((u n).step a) (y a)) atTop (𝓝 0)) (hEstimate : ∀ n, ∫ s, s ^ 2 ∂(u n).distribution ≤ B) :
    IsFiltration y := by
  have hMeasurable : ∀ {y : ℝ → L}, Antitone y → Measurable fun a => val (y a) := fun anti =>
    Antitone.measurable fun a b h => ValuedLattice.val_mono (anti h)
  have finite : ∀ {g : ℝ → ℝ}, Measurable g → (∀ t, 0 ≤ g t) →
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * g t) ≤ ENNReal.ofReal B → IntegrableOn (fun t => t * g t) (Ioi 0) :=
    fun hMeasurableTail g₀ le => ⟨(measurable_id'.mul hMeasurableTail).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (le_of_lt ht) (g₀ t))).2
        (le.trans_lt ENNReal.ofReal_lt_top)⟩
  have pos : IntegrableOn (fun t => t * val (y t)) (Ioi 0) :=
    finite (hMeasurable anti) (fun _ => CompleteValuedLattice.val_nonneg _) <| lintegral_le_of_ae_tendsto
      (fun n => measurable_id'.mul (hMeasurable (u n).anti))
      (ae_restrict_of_ae (lim.mono fun t ht => (tendsto_val_of_dist_tendsto_zero ht).const_mul t))
      (.of_forall fun n => (upper_tail_le_second_moment (u n)).trans (ENNReal.ofReal_le_ofReal (hEstimate n)))
  have neg : IntegrableOn (fun t => t * (totalValue L - val (y (-t)))) (Ioi 0) :=
    finite (((hMeasurable anti).comp measurable_neg).const_sub _) (fun _ => sub_nonneg.2 (CompleteValuedLattice.val_le_total _)) <|
      lintegral_le_of_ae_tendsto (fun n => measurable_id'.mul (((hMeasurable (u n).anti).comp measurable_neg).const_sub _))
        (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae lim).mono
          fun t ht => ((tendsto_val_of_dist_tendsto_zero ht).const_sub _).const_mul t))
        (.of_forall fun n => (lower_tail_le_second_moment (u n)).trans (ENNReal.ofReal_le_ofReal (hEstimate n)))
  refine ⟨anti, left, CompleteValuedLattice.eq_top_of_total_le (sub_nonpos.1 (le_of_eq ?_)), CompleteValuedLattice.eq_bot_of_val_nonpos (le_of_eq ?_), pos, ?_⟩
  · exact eq_zero_of_weighted_integrable neg (sub_nonneg.2 (CompleteValuedLattice.val_le_total _))
      fun t => sub_le_sub_left (ValuedLattice.val_mono (le_iSup y _)) _
  · exact eq_zero_of_weighted_integrable pos (CompleteValuedLattice.val_nonneg _) fun t => ValuedLattice.val_mono (iInf_le y t)
  · rw [← neg_zero] at neg
    simpa using neg.comp_neg_Iio.neg

theorem secondMoment_le_dist_sq_add (x y : LatticeFiltration L) : ∫ s, s ^ 2 ∂x.distribution ≤ 2 * filtrationDist x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.distribution := by
  have i₁ := (memLp_joint_sub x y).integrable_sq.const_mul 2
  have i₂ := (memLp_snd_jointMeasure x y).integrable_sq.const_mul 2
  rw [← map_fst_jointMeasure x y, ← map_snd_jointMeasure x y, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), filtrationDist_sq_eq_integral, ← integral_const_mul, ← integral_const_mul,
    ← integral_add i₁ i₂]
  refine integral_mono (memLp_fst_jointMeasure x y).integrable_sq (i₁.add i₂) fun p => ?_
  dsimp only
  nlinarith [sq_nonneg (p.1 - 2 * p.2)]

theorem symm_shiftedRelativeIntegral_le_add_step_dist (x y v : LatticeFiltration L) (r : ℝ) :
    shiftedRelativeIntegral x y r + shiftedRelativeIntegral y x r ≤ shiftedRelativeIntegral x v r + shiftedRelativeIntegral v x r + ∫ a, latticeDistance (v.step a) (y.step a) := by
  have h₁ := shiftedRelativeIntegral_add_le x v y r 0
  have h₂ := shiftedRelativeIntegral_add_le y v x 0 r
  have h₃ := integral_add (integrable_rel v y 0) (integrable_rel y v 0)
  simp only [add_zero, zero_add, sub_zero, ← distance_eq_sum, shiftedRelativeIntegral] at *
  linarith

theorem lintegral_symm_shiftedRelativeIntegral (x y : LatticeFiltration L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (shiftedRelativeIntegral x y r + shiftedRelativeIntegral y x r) = ENNReal.ofReal (filtrationDist x y ^ 2 / 2) := by
  have int : IntegrableOn (fun r => shiftedRelativeIntegral x y r + shiftedRelativeIntegral y x r) (Ioi 0) := (integrableOn_shiftedRelativeIntegral x y).add (integrableOn_shiftedRelativeIntegral y x)
  rw [← ofReal_integral_eq_lintegral_ofReal int (.of_forall fun r => add_nonneg (shiftedRelativeIntegral_nonneg _ _ _) (shiftedRelativeIntegral_nonneg _ _ _)),
    filtrationDist_sq_eq_sum_integrals, integral_add (integrableOn_shiftedRelativeIntegral x y) (integrableOn_shiftedRelativeIntegral y x), mul_div_cancel_left₀ _ two_ne_zero]

theorem dist_le_of_integral_step_dist_limit {x y : LatticeFiltration L} {v : ℕ → LatticeFiltration L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n => ∫ a, latticeDistance ((v n).step a) (y.step a)) atTop (𝓝 0))
    (hEstimate : ∀ᶠ n in atTop, filtrationDist x (v n) ≤ C) : filtrationDist x y ≤ C := by
  have conv : ∀ r, Tendsto (fun n => shiftedRelativeIntegral x (v n) r + shiftedRelativeIntegral (v n) x r) atTop (𝓝 (shiftedRelativeIntegral x y r + shiftedRelativeIntegral y x r)) := fun r => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    have h₁ := symm_shiftedRelativeIntegral_le_add_step_dist x y (v n) r
    have h₂ := symm_shiftedRelativeIntegral_le_add_step_dist x (v n) y r
    simp only [valDist_comm (y.step _)] at h₂
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have hBound := lintegral_le_of_ae_tendsto (μ := volume.restrict (Ioi 0)) (C := ENNReal.ofReal (C ^ 2 / 2))
    (fun n => (shiftedRelativeIntegral_antitone x (v n)).measurable.fun_add (shiftedRelativeIntegral_antitone (v n) x).measurable) (.of_forall conv)
    (hEstimate.mono fun n hn => by
      rw [lintegral_symm_shiftedRelativeIntegral]
      exact ENNReal.ofReal_le_ofReal (by gcongr; exact filtrationDist_nonneg _ _))
  rw [lintegral_symm_shiftedRelativeIntegral, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hBound
  exact (abs_le_of_sq_le_sq' (by linarith) hC).2

theorem tendsto_latticeDistance (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n => latticeDistance (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => latticeDistance p (s n)) atTop (𝓝 (latticeDistance p b)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h)
  have h₁ := distance_triangle p (s n) b
  have h₂ := distance_triangle p b (s n)
  rw [valDist_comm b] at h₂
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

theorem exists_limit_of_geometric_tail_bound (u : ℕ → LatticeFiltration L) (h : ∀ N n m, N ≤ n → N ≤ m → filtrationDist (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n => filtrationDist (u n) y) atTop (𝓝 0) := by
  have sum : Summable fun n => filtrationDist (u n) (u (n + 1)) :=
    .of_nonneg_of_le (fun n => filtrationDist_nonneg _ _) (fun n => (h n _ _ le_rfl n.le_succ).le) summable_geometric_two
  obtain ⟨s, anti, left, lim⟩ := exists_antitone_left_limit_ae ((ae_summable_step_dist sum).mono fun a => exists_limit_of_summable_dist)
  have hEstimate : ∀ n, ∫ s, s ^ 2 ∂(u n).distribution ≤ 2 * 1 ^ 2 + 2 * ∫ s, s ^ 2 ∂(u 0).distribution := fun n => by
    refine (secondMoment_le_dist_sq_add (u n) (u 0)).trans ?_
    gcongr
    exacts [filtrationDist_nonneg _ _, by simpa using (h 0 n 0 n.zero_le le_rfl).le]
  let y : LatticeFiltration L := .ofLaws s (isFiltration_of_ae_limit_bounded anti left lim hEstimate)
  have hTailBound : ∀ n, ∀ᶠ m in atTop, filtrationDist (u n) (u m) ≤ (1 / 2) ^ n := fun n =>
    (eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le
  have hGeomTends : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := summable_geometric_two.tendsto_atTop_zero
  have one : ∀ n, ∫ a, latticeDistance ((u n).step a) (y.step a) ≤ √(totalValue L) * (1 / 2) ^ n := fun n => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal (integrable_step_dist _ y) (.of_forall fun a => valDist_nonneg _ _)]
    refine lintegral_le_of_ae_tendsto (fun m => measurable_step_dist (u n) (u m)) (lim.mono fun a => tendsto_latticeDistance _)
      ((hTailBound n).mono fun m hm => (lintegral_step_dist_le _ _).trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  have l1 : Tendsto (fun n => ∫ a, latticeDistance ((u n).step a) (y.step a)) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg fun a => valDist_nonneg _ _) one (by simpa using hGeomTends.const_mul √(totalValue L))
  exact ⟨y, squeeze_zero (fun n => filtrationDist_nonneg _ _) (fun n => dist_le_of_integral_step_dist_limit (by positivity) l1 (hTailBound n)) hGeomTends⟩

end LinearSystems.FiltrationMeasures
end

-- Project 11 · P.M80258
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace LatticeFiltration
variable {L : Type*} [CompleteValuedLattice L]
def mixedMoment (x y : LatticeFiltration L) : ℝ := ∫ p, p.1 * p.2 ∂jointMeasure x y
theorem filtrationDist_sq_eq_integral (x y : LatticeFiltration L) : filtrationDist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointMeasure x y := FiltrationMeasures.filtrationDist_sq_eq_integral x y
theorem integrable_rel (x y : LatticeFiltration L) (r : ℝ) (hr : 0 ≤ r) :
    Integrable fun a => ValuedLattice.rel (x.step a) (y.step (a - r)) := FiltrationMeasures.integrable_rel x y r
theorem shiftedRelativeIntegral_eq_integral_posPart (x y : LatticeFiltration L) (r : ℝ) (hr : 0 ≤ r) : shiftedRelativeIntegral x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂jointMeasure x y :=
  FiltrationMeasures.shiftedRelativeIntegral_eq_integral_posPart x y r
theorem integrableOn_shiftedRelativeIntegral (x y : LatticeFiltration L) : IntegrableOn (shiftedRelativeIntegral x y) (Set.Ioi 0) := FiltrationMeasures.integrableOn_shiftedRelativeIntegral x y
theorem sum_step_mem_sublattice {S : Sublattice L} {x y : LatticeFiltration L} (hx : (Set.range x.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (sumFiltration x y).step c ∈ S := Pairing.sum_step_mem_sublattice hx hxS hyS c
theorem sumFiltration_comm (x y : LatticeFiltration L) : sumFiltration x y = sumFiltration y x := Pairing.sumFiltration_comm x y
theorem integratedDegree_add_le_sum (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : LatticeFiltration L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : integratedDegree deg x + integratedDegree deg y ≤ integratedDegree deg (sumFiltration x y) :=
  Pairing.integratedDegree_add_le_sum deg S h0 sup hx hy hxS hyS
theorem jointMeasure_comp (φ ψ : ℝ → ℝ) (hφ : MonotoneLinearGrowth φ) (hψ : MonotoneLinearGrowth ψ) (x y : LatticeFiltration L) :
    jointMeasure (comp φ hφ x) (comp ψ hψ y) = (jointMeasure x y).map fun p => (φ p.1, ψ p.2) := Pairing.jointMeasure_comp φ ψ hφ hψ x y
theorem jointMeasure_self (x : LatticeFiltration L) : jointMeasure x x = x.distribution.map fun a => (a, a) := Pairing.jointMeasure_self x
theorem jointMeasure_scale (s t : ℝ≥0) (x y : LatticeFiltration L) :
    jointMeasure (scale s x) (scale t y) = (jointMeasure x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) :=
  Pairing.jointMeasure_scale s t x y
theorem jointMeasure_sum_right (x y : LatticeFiltration L) : jointMeasure x (sumFiltration x y) = (jointMeasure x y).map fun p => (p.1, p.1 + p.2) := Pairing.jointMeasure_sum_right x y
theorem distribution_sum (x y : LatticeFiltration L) : (sumFiltration x y).distribution = (jointMeasure x y).map fun p => p.1 + p.2 := Pairing.distribution_sum x y
theorem mixedMoment_add_le_sum (z : LatticeFiltration L) {x y : LatticeFiltration L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    mixedMoment z x + mixedMoment z y ≤ mixedMoment z (sumFiltration x y) := Pairing.pairing_add_le_pairing_sum z hx hy
end LatticeFiltration

end LinearSystems
end

-- Project 11 · P.M53332
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
universe u

namespace LatticeFiltration
variable {L : Type*} [CompleteValuedLattice L]
theorem filtrationDist_self (x : LatticeFiltration L) : filtrationDist x x = 0 := FiltrationMeasures.filtrationDist_self x
theorem filtrationDist_comm (x y : LatticeFiltration L) : filtrationDist x y = filtrationDist y x := by simp only [filtrationDist, add_comm]
theorem filtrationDist_triangle (x y z : LatticeFiltration L) : filtrationDist x z ≤ filtrationDist x y + filtrationDist y z := FiltrationMeasures.filtrationDist_triangle x y z
theorem eq_of_filtrationDist_eq_zero {x y : LatticeFiltration L} (h : filtrationDist x y = 0) : x = y := FiltrationMeasures.eq_of_filtrationDist_eq_zero h
instance instMetricSpace : MetricSpace (LatticeFiltration L) where
  dist := filtrationDist
  dist_self := filtrationDist_self
  dist_comm := filtrationDist_comm
  dist_triangle := filtrationDist_triangle
  eq_of_dist_eq_zero := eq_of_filtrationDist_eq_zero
theorem dist_eq_sqrt_integral (x y : LatticeFiltration L) : dist x y = √(2 * ∫ r in Set.Ioi (0:ℝ), (shiftedRelativeIntegral x y r + shiftedRelativeIntegral y x r)) := rfl
theorem dist_sq_eq_joint_integral (x y : LatticeFiltration L) : dist x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂jointMeasure x y := filtrationDist_sq_eq_integral x y
theorem integrable_step_dist_and_bound (x y : LatticeFiltration L) : Integrable (fun a => ValuedLattice.latticeDistance (x.step a) (y.step a)) ∧
    ∫ a, ValuedLattice.latticeDistance (x.step a) (y.step a) ≤ √(totalValue L) * dist x y :=
  ⟨FiltrationMeasures.integrable_step_dist x y, FiltrationMeasures.integral_step_dist_le x y⟩
theorem exists_finite_step_approx (x : LatticeFiltration L) {ε : ℝ} (hε : 0 < ε) : ∃ y : LatticeFiltration L, (Set.range y.step).Finite ∧
    (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧ dist x y < ε := FiltrationMeasures.exists_finite_step_approx x hε
theorem dense_finite_step_range : Dense {x : LatticeFiltration L | (Set.range x.step).Finite} := fun x =>
  Metric.mem_closure_iff.2 fun _ hε => (exists_finite_step_approx x hε).imp fun _ h => ⟨h.1, h.2.2⟩
theorem filtrationMetric_complete : CompleteSpace (LatticeFiltration L) :=
  Metric.complete_of_convergent_controlled_sequences ((1 / 2) ^ ·) (fun _ => by positivity) fun u hu =>
    (FiltrationMeasures.exists_limit_of_geometric_tail_bound u hu).imp fun _ => tendsto_iff_dist_tendsto_zero.2
theorem exists_subseq_step_dist_tendsto_zero {x : ℕ → LatticeFiltration L} {y : LatticeFiltration L} (h : Tendsto x atTop (𝓝 y)) : ∃ k : ℕ → ℕ, StrictMono k ∧
    ∀ᵐ a, Tendsto (fun n => ValuedLattice.latticeDistance ((x (k n)).step a) (y.step a)) atTop (𝓝 0) :=
  FiltrationMeasures.exists_subseq_step_dist_tendsto_zero (tendsto_iff_dist_tendsto_zero.1 h)
end LatticeFiltration

end LinearSystems
end

end RationalAbcReading.LocalGeometry
