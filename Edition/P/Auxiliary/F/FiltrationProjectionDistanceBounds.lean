/- Reading edition
Converts errors in step relations into squared distance bounds, controls distance loss
under interval projection and bounds the addition error of homogeneous nonexpansive maps.
-/

module

public import P.Auxiliary.F.FiltrationApproximationAndMerging
public import P.Auxiliary.O.OppositeFiltrationsAndMetricMaps

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.FiltrationDistanceComparison
open MetricCone ValuedLattice Filtration2
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L']

private theorem pairing_le {x y : Filtration2 L} {x' y' : Filtration2 L'} {R δ : ℝ} (hx : x.SupportedIn R) (hy : y.SupportedIn R)
    (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) {r : ℝ} (hr : 0 < r) :
    shiftOverlap x y r ≤ shiftOverlap x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r := by
  have high : ∀ a, R < a → rel (x.step a) (y.step (a - r)) = 0 := fun a ha => rel_eq_zero_of_le ((hx.high a ha).trans_le bot_le)
  have low : ∀ a, a - r ≤ -R → rel (x.step a) (y.step (a - r)) = 0 := fun a ha =>
    rel_eq_zero_of_le (le_top.trans_eq (hy.low _ ha).symm)
  rcases le_or_gt r (2 * R) with h₂ | h₂
  · have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    have val : ∫ a, (Ioc (-R) R).indicator (fun _ : ℝ => δ) a = 2 * R * δ := by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hr, h₂⟩), ← val, shiftOverlap, shiftOverlap,
      ← integral_add (integrable_rel x' y' r hr.le) int]
    refine integral_mono (integrable_rel x y r hr.le) ((integrable_rel x' y' r hr.le).add int) fun a => ?_
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a (a - r)
    · have zero : rel (x.step a) (y.step (a - r)) = 0 := by
        rcases not_and_or.1 ha with h' | h'
        exacts [low a (by linarith [not_lt.1 h']), high a (not_le.1 h')]
      simpa only [indicator_of_notMem ha, add_zero, zero] using rel_nonneg _ _
  · rw [indicator_of_notMem (fun h' => h₂.not_ge h'.2), add_zero]
    refine integral_mono (integrable_rel x y r hr.le) (integrable_rel x' y' r hr.le) fun a => ?_
    have zero : rel (x.step a) (y.step (a - r)) = 0 := (lt_or_ge R a).elim (high a) fun h' => low a (by linarith)
    simpa only [zero] using rel_nonneg _ _

private theorem integral_shiftOverlap_le_add {x y : Filtration2 L} {x' y' : Filtration2 L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.SupportedIn R)
    (hy : y.SupportedIn R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, shiftOverlap x y r ≤ (∫ r in Ioi 0, shiftOverlap x' y' r) + 4 * R ^ 2 * δ := by
  have int : IntegrableOn ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * δ) (Ioi 0) :=
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have val : ∫ r in Ioi 0, (Ioc 0 (2 * R)).indicator (fun _ : ℝ => 2 * R * δ) r = 4 * R ^ 2 * δ := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring
  rw [← val, ← integral_add (integrableOn_pair x' y') int]
  exact setIntegral_mono_on (integrableOn_pair x y) ((integrableOn_pair x' y').add int) measurableSet_Ioi
    fun r hr => pairing_le hx hy h hr

private theorem dist_sq_eq_overlap_integrals (x y : Filtration2 L) :
    dist x y ^ 2 = 2 * ((∫ r in Ioi 0, shiftOverlap x y r) + ∫ r in Ioi 0, shiftOverlap y x r) := by
  have nonneg : ∀ x y : Filtration2 L, 0 ≤ ∫ r in Ioi 0, shiftOverlap x y r := fun x y =>
    integral_nonneg fun r => integral_nonneg fun a => rel_nonneg _ _
  rw [dist_eq_sqrt_shiftOverlap, integral_add (integrableOn_pair x y) (integrableOn_pair y x),
    Real.sq_sqrt (by linarith [nonneg x y, nonneg y x])]

theorem dist_sq_le_of_rel_le_add {x y : Filtration2 L} {x' y' : Filtration2 L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.SupportedIn R)
    (hy : y.SupportedIn R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ)
    (h' : ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b) + δ) :
    dist x y ^ 2 ≤ dist x' y' ^ 2 + 16 * R ^ 2 * δ := by
  rw [dist_sq_eq_overlap_integrals, dist_sq_eq_overlap_integrals]
  linarith [integral_shiftOverlap_le_add hR hx hy h, integral_shiftOverlap_le_add hR hy hx h']

theorem rel_le_projection_rel_add_val (O S T : L) : rel S T ≤ rel (intervalProjection O ⊤ S) (intervalProjection O ⊤ T) + val O := by
  have e : rel (intervalProjection O ⊤ S) (intervalProjection O ⊤ T) = rel (S ⊔ O) (T ⊔ O) := by
    change val (S ⊓ ⊤ ⊔ O) - val O - (val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) - val O) = _
    rw [inf_top_eq, inf_top_eq, rel]
    ring
  have h₁ := rel_triangle S (T ⊔ O) T
  have h₂ := rel_mono_left (le_sup_left : S ≤ S ⊔ O) (T ⊔ O)
  have h₃ := rel_sup_left_le2 T O T
  have h₄ := CompleteValuedLattice.val_nonneg (O ⊓ T)
  rw [rel_eq_zero_of_le le_rfl, zero_add] at h₃
  rw [e]
  linarith [show rel O T = val O - val (O ⊓ T) from rfl]

theorem dist_le_projected_dist_add (x y : Filtration2 L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (upper_companion O ⊤ x) (upper_companion O ⊤ y) + ε := by
  have controlled_approx_of_same_point : ∀ z : Filtration2 L, ∀ᶠ R : ℝ≥0 in atTop, dist (truncate2 R z) z < ε / 5 := fun z =>
    Metric.tendsto_nhds.1 (tendsto_truncate z) _ (by positivity)
  obtain ⟨R, hx, hy⟩ := ((controlled_approx_of_same_point x).and (controlled_approx_of_same_point y)).exists
  refine ⟨(ε / 5) ^ 2 / (16 * R ^ 2 + 1), by positivity, fun O hO => ?_⟩
  have small : 16 * (R : ℝ) ^ 2 * val O ≤ (ε / 5) ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hO
    nlinarith [CompleteValuedLattice.val_nonneg O]
  have sq := dist_sq_le_of_rel_le_add (x' := upper_companion O ⊤ (truncate2 R x)) (y' := upper_companion O ⊤ (truncate2 R y)) R.coe_nonneg
    (truncate_supportedIn x R) (truncate_supportedIn y R) (fun _ _ => rel_le_projection_rel_add_val O _ _) fun _ _ => rel_le_projection_rel_add_val O _ _
  have bounded : dist (truncate2 R x) (truncate2 R y) ≤ dist (upper_companion O ⊤ (truncate2 R x)) (upper_companion O ⊤ (truncate2 R y)) + ε / 5 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_nonneg (dist_nonneg (x := upper_companion O ⊤ (truncate2 R x)) (y := upper_companion O ⊤ (truncate2 R y))) hε.le
    linarith [add_sq (dist (upper_companion O ⊤ (truncate2 R x)) (upper_companion O ⊤ (truncate2 R y))) (ε / 5)]
  have profile_le_add_abs : ∀ z z' : Filtration2 L, dist (upper_companion O ⊤ z) (upper_companion O ⊤ z') ≤ dist z z' := fun z z' => by
    simpa using (lipschitz_restrict O ⊤).dist_le_mul z z'
  have h₁ := dist_triangle4 x (truncate2 R x) (truncate2 R y) y
  have h₂ := dist_triangle4 (upper_companion O ⊤ (truncate2 R x)) (upper_companion O ⊤ x) (upper_companion O ⊤ y) (upper_companion O ⊤ (truncate2 R y))
  have h₃ := profile_le_add_abs y (truncate2 R y)
  rw [dist_comm x (truncate2 R x)] at h₁
  rw [dist_comm y (truncate2 R y)] at h₃
  linarith [profile_le_add_abs (truncate2 R x) x]

theorem dist_sq_map_box_le_dist_sq_loss {X Y : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] [MetricSpace Y] [MetricCone Y]
    [CompleteCATZeroSpace Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    (x y : X) : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have cellsFromWires : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₁ := (hf _ _).trans_eq ((dist_comm _ _).trans (CompleteCATZeroSpace.dist_left_geodesic x y cellsFromWires))
  have h₂ := (hf _ _).trans_eq (CompleteCATZeroSpace.dist_geodesic_right x y cellsFromWires)
  have cn := CompleteCATZeroSpace.dist_mid_sq_le (f x) (f y) (f (CompleteCATZeroSpace.interp x y (1 / 2)))
  have s₁ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have s₂ := pow_le_pow_left₀ dist_nonneg h₂ 2
  rw [box, box, hs, MetricCone.dist_smul_smul, CompleteCATZeroSpace.mid, NNReal.coe_ofNat]
  nlinarith

end AuxiliaryTheory.FiltrationDistanceComparison
