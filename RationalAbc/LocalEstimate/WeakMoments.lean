import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith

/-!
# Weak limits with controlled second moments

Assume finite measures with finite second moments at each index.
On a proper space, eventual bounds on mass and second moment give
a compact set of finite measures containing the family eventually.
For quadratic tests, assume the limiting measure also has finite
second moment and that the integral of the squared excess above a
real threshold can be made uniformly small eventually.

The final proofs bound a continuous test integral between the masses
of a closed set and a surrounding open set, then pass to the limit.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.FiltrationLimits
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {I : Type*}

-- Project 11 · P.M52418 · lines 13–27
def WeakLimit (μ : I → Measure E) (l : Filter I) (γ : Measure E) : Prop :=
  ∀ f : E → ℝ, Continuous f → ∀ B, (∀ p, |f p| ≤ B) → Tendsto (fun i => ∫ p, f p ∂μ i) l (𝓝 (∫ p, f p ∂γ))

theorem integrable_bounded {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ p, |f p| ≤ B) : Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ hB)

omit [BorelSpace E] in
theorem mass_outside_ball {μ : Measure E} [IsFiniteMeasure μ] (int : Integrable (fun p => ‖p‖ ^ 2) μ)
    {R : ℝ} (hR : 0 < R) : μ.real (Metric.closedBall 0 R)ᶜ ≤ (∫ p, ‖p‖ ^ 2 ∂μ) / R ^ 2 := by
  rw [le_div_iff₀' (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun p hp => ?_) (sq_nonneg R))
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p => sq_nonneg ‖p‖) int (R ^ 2))
  have : R < ‖p‖ := by simpa using hp
  exact pow_le_pow_left₀ hR.le this.le 2

-- Project 11 · P.M52418 · lines 29–46
theorem exists_weak_limit [ProperSpace E] (𝒰 : Ultrafilter I) (μ : I → Measure E) [∀ i, IsFiniteMeasure (μ i)]
    (int : ∀ i, Integrable (fun p => ‖p‖ ^ 2) (μ i)) {C M : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), (μ i).real univ ≤ C)
    (hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂μ i ≤ M) :
    ∃ γ : Measure E, IsFiniteMeasure γ ∧ WeakLimit μ 𝒰 γ := by
  let ν : I → FiniteMeasure E := fun i => ⟨μ i, inferInstance⟩
  have lim : Tendsto (fun n : ℕ => (M / ((n : ℝ) + 1) ^ 2).toNNReal) atTop (𝓝 0) := by
    rw [← Real.toNNReal_zero]
    refine (continuous_real_toNNReal.tendsto 0).comp (Tendsto.const_div_atTop ?_ M)
    exact (tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have compact := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le (E := E) C.toNNReal lim
    (K := fun n => Metric.closedBall 0 ((n : ℝ) + 1)) (fun n => isCompact_closedBall _ _) (Or.inl inferInstance)
  obtain ⟨γ, -, hγ⟩ := compact.ultrafilter_le_nhds (𝒰.map ν) (le_principal_iff.2 ((hC.and hM).mono fun i hi =>
    ⟨NNReal.coe_le_coe.1 (hi.1.trans (Real.le_coe_toNNReal C)), fun n => NNReal.coe_le_coe.1 <|
      ((mass_outside_ball (int i) (by positivity)).trans
        (div_le_div_of_nonneg_right hi.2 (sq_nonneg _))).trans (Real.le_coe_toNNReal _)⟩))
  refine ⟨γ, inferInstance, fun f hf B hB => ?_⟩
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hγ
    (BoundedContinuousFunction.ofNormedAddCommGroup f hf B hB)

-- Project 11 · P.M52418 · lines 48–75
variable {μ : I → Measure E} [∀ i, IsFiniteMeasure (μ i)] {l : Filter I} [l.NeBot] {γ : Measure E}
  [IsFiniteMeasure γ]

theorem WeakLimit.integral_le (h : WeakLimit μ l γ) {g : E → ℝ} (hg : Continuous g) (h0 : ∀ p, 0 ≤ g p)
    (int : ∀ i, Integrable g (μ i)) {M : ℝ} (hM : ∀ᶠ i in l, ∫ p, g p ∂μ i ≤ M) :
    Integrable g γ ∧ ∫ p, g p ∂γ ≤ M := by
  have cont : ∀ n : ℕ, Continuous fun p => min (g p) n := fun n => by fun_prop
  have bound : ∀ (n : ℕ) p, |min (g p) n| ≤ n := fun n p => by
    rw [abs_of_nonneg (le_min (h0 p) n.cast_nonneg)]; exact min_le_right _ _
  have le : ∀ n : ℕ, ∫ p, min (g p) n ∂γ ≤ M := fun n => le_of_tendsto (h _ (cont n) n (bound n))
    (hM.mono fun i hi => (integral_mono (integrable_bounded (cont n) (bound n)) (int i)
      fun p => min_le_left _ _).trans hi)
  have bound_nonneg : 0 ≤ M := le_trans (integral_nonneg fun p => le_min (h0 p) (Nat.cast_nonneg 0)) (le 0)
  have lim : Tendsto (fun n : ℕ => ∫⁻ p, ENNReal.ofReal (min (g p) n) ∂γ) atTop
      (𝓝 (∫⁻ p, ENNReal.ofReal (g p) ∂γ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => (cont n).measurable.ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun p m n hmn => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hmn)))
      (ae_of_all _ fun p => tendsto_const_nhds.congr' ?_)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (g p)] with n hn
    rw [min_eq_left hn]
  have key : ∫⁻ p, ENNReal.ofReal (g p) ∂γ ≤ ENNReal.ofReal M := le_of_tendsto' lim fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_bounded (cont n) (bound n))
      (ae_of_all _ fun p => le_min (h0 p) n.cast_nonneg)]
    exact ENNReal.ofReal_le_ofReal (le n)
  have integrable_limit : Integrable g γ := ⟨hg.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2 (key.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_limit (ae_of_all _ h0)] at key
  exact ⟨integrable_limit, (ENNReal.ofReal_le_ofReal_iff bound_nonneg).1 key⟩

-- Project 11 · P.M52418 · lines 77–94
def excessSq (A : ℝ) (p : E) : ℝ := max (‖p‖ - A) 0 ^ 2

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_excessSq (A : ℝ) : Continuous (excessSq A : E → ℝ) := by unfold excessSq; fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
theorem sq_le_excessSq (A : ℝ) (p : E) : ‖p‖ ^ 2 ≤ 2 * A ^ 2 + 2 * excessSq A p := by
  have h : ‖p‖ ≤ A + max (‖p‖ - A) 0 := by linarith [le_max_left (‖p‖ - A) 0]
  have := pow_le_pow_left₀ (norm_nonneg p) h 2
  rw [excessSq]
  nlinarith [sq_nonneg (A - max (‖p‖ - A) 0)]

omit [MeasurableSpace E] [BorelSpace E] in
theorem excessSq_le (A : ℝ) (p : E) : excessSq A p ≤ 2 * A ^ 2 + 2 * ‖p‖ ^ 2 := by
  rw [excessSq]
  rcases le_total (‖p‖ - A) 0 with h | h
  · rw [max_eq_right h, zero_pow two_ne_zero]; positivity
  · rw [max_eq_left h]; nlinarith [sq_nonneg (A + ‖p‖)]

-- Project 11 · P.M52418 · lines 96–111
theorem integrable_quadratic {ν : Measure E} [IsFiniteMeasure ν] (int : Integrable (fun p => ‖p‖ ^ 2) ν)
    {f : E → ℝ} (hf : Continuous f) {K K' : ℝ} (hK : ∀ p, |f p| ≤ K + K' * ‖p‖ ^ 2) : Integrable f ν :=
  ((integrable_const K).add (int.const_mul K')).mono' hf.aestronglyMeasurable (ae_of_all _ hK)

theorem integrable_excessSq {ν : Measure E} [IsFiniteMeasure ν] (int : Integrable (fun p => ‖p‖ ^ 2) ν) (A : ℝ) :
    Integrable (excessSq A) ν :=
  integrable_quadratic int (continuous_excessSq A) fun p => (abs_of_nonneg (sq_nonneg _)).trans_le (excessSq_le A p)

theorem moment_le {ν : Measure E} [IsFiniteMeasure ν] (int : Integrable (fun p => ‖p‖ ^ 2) ν) (A : ℝ) :
    ∫ p, ‖p‖ ^ 2 ∂ν ≤ 2 * A ^ 2 * ν.real univ + 2 * ∫ p, excessSq A p ∂ν := by
  have := integral_mono int ((integrable_const (2 * A ^ 2)).add ((integrable_excessSq int A).const_mul 2))
    (sq_le_excessSq A)
  rw [integral_add' (integrable_const _) ((integrable_excessSq int A).const_mul 2), integral_const,
    integral_const_mul, smul_eq_mul] at this
  linarith


-- Project 11 · P.M52418 · lines 112–129
private theorem clipping_error {ν : Measure E} [IsFiniteMeasure ν] (int : Integrable (fun p => ‖p‖ ^ 2) ν)
    {f : E → ℝ} (hf : Continuous f) {K : ℝ} (hK : ∀ p, |f p| ≤ K * (1 + ‖p‖ ^ 2)) (A : ℝ) :
    |∫ p, f p ∂ν - ∫ p, max (-(K * (1 + 2 * A ^ 2))) (min (K * (1 + 2 * A ^ 2)) (f p)) ∂ν| ≤
      2 * K * ∫ p, excessSq A p ∂ν := by
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
  set T := K * (1 + 2 * A ^ 2) with hT
  have threshold_nonneg : 0 ≤ T := by positivity
  have integrable_test : Integrable f ν := integrable_quadratic int hf (K := K) (K' := K) fun p => by linarith [hK p]
  have integrable_clipped : Integrable (fun p => max (-T) (min T (f p))) ν :=
    integrable_bounded (B := T) (by fun_prop) fun p =>
      abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  rw [← integral_sub integrable_test integrable_clipped, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (integrable_test.sub integrable_clipped).abs ((integrable_excessSq int A).const_mul _)
    fun p => ?_)
  have h₁ := abs_le.1 ((hK p).trans (mul_le_mul_of_nonneg_left (add_le_add_right (sq_le_excessSq A p) 1) hK0))
  have h₂ : 0 ≤ K * excessSq A p := mul_nonneg hK0 (sq_nonneg _)
  simp only [abs_le, max_def, min_def]
  split_ifs <;> constructor <;> nlinarith [h₁.1, h₁.2]

-- Project 11 · P.M52418 · lines 131–150
theorem WeakLimit.tendsto_integral_quadratic (h : WeakLimit μ l γ) (int : ∀ i, Integrable (fun p => ‖p‖ ^ 2) (μ i))
    (integrable_limit : Integrable (fun p => ‖p‖ ^ 2) γ) (hU : ∀ ε > 0, ∃ A, ∀ᶠ i in l, ∫ p, excessSq A p ∂μ i ≤ ε)
    {f : E → ℝ} (hf : Continuous f) {K : ℝ} (hK : ∀ p, |f p| ≤ K * (1 + ‖p‖ ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂μ i) l (𝓝 (∫ p, f p ∂γ)) := by
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨A, hA⟩ := hU (ε / (8 * (K + 1))) (by positivity)
  have hγ := (h.integral_le (continuous_excessSq A) (fun p => sq_nonneg _) (fun i => integrable_excessSq (int i) A) hA).2
  have small : 2 * K * (ε / (8 * (K + 1))) ≤ ε / 4 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  set T := K * (1 + 2 * A ^ 2) with hT
  have threshold_nonneg : 0 ≤ T := by positivity
  have cut := h (fun p => max (-T) (min T (f p))) (by fun_prop) T
    fun p => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  filter_upwards [hA, Metric.tendsto_nhds.1 cut (ε / 4) (by positivity)] with i h₁ h₂
  have e₁ := (clipping_error (int i) hf hK A).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have e₂ := (clipping_error integrable_limit hf hK A).trans (mul_le_mul_of_nonneg_left hγ (by positivity))
  rw [Real.dist_eq, abs_lt] at h₂ ⊢
  rw [abs_le] at e₁ e₂
  constructor <;> linarith [e₁.1, e₁.2, e₂.1, e₂.2, h₂.1, h₂.2]

-- Project 11 · P.M52418 · lines 152–179
omit [l.NeBot] in
private theorem continuous_sandwich {F G : Set E} (hF : IsClosed F) (hG : IsOpen G) (h : F ⊆ G) :
    ∃ f : E → ℝ, Continuous f ∧ (∀ z, |f z| ≤ 1) ∧ ∀ (ν : Measure E) [IsFiniteMeasure ν],
      ν.real F ≤ ∫ z, f z ∂ν ∧ ∫ z, f z ∂ν ≤ ν.real G := by
  obtain ⟨f, f₀, f₁, mem⟩ := exists_continuous_zero_one_of_isClosed hG.isClosed_compl hF
    (disjoint_compl_left_iff_subset.2 h)
  have bound : ∀ z, |f z| ≤ 1 := fun z => abs_le.2 ⟨by linarith [(mem z).1], (mem z).2⟩
  refine ⟨f, f.continuous, bound, fun ν _ => ?_⟩
  have int : Integrable f ν := integrable_bounded f.continuous bound
  constructor
  · rw [← integral_indicator_one hF.measurableSet]
    refine integral_mono ((integrable_const 1).indicator hF.measurableSet) int fun z => ?_
    by_cases hz : z ∈ F
    · rw [indicator_of_mem hz, f₁ hz]
    · rw [indicator_of_notMem hz]; exact (mem z).1
  · rw [← integral_indicator_one hG.measurableSet]
    refine integral_mono int ((integrable_const 1).indicator hG.measurableSet) fun z => ?_
    by_cases hz : z ∈ G
    · rw [indicator_of_mem hz]; exact (mem z).2
    · rw [indicator_of_notMem hz, f₀ hz, Pi.zero_apply]

theorem WeakLimit.closed_open_bounds (h : WeakLimit μ l γ) {F G : Set E} (hF : IsClosed F) (hG : IsOpen G)
    (hFG : F ⊆ G) : (∀ v, Tendsto (fun i => (μ i).real F) l (𝓝 v) → v ≤ γ.real G) ∧
      ∀ (g : I → ℝ) v, Tendsto g l (𝓝 v) → (∀ i, (μ i).real G ≤ g i) → γ.real F ≤ v := by
  obtain ⟨f, cont, bound, between⟩ := continuous_sandwich hF hG hFG
  exact ⟨fun v limit => (le_of_tendsto_of_tendsto' limit (h f cont 1 bound) fun i => (between (μ i)).1).trans (between γ).2,
    fun g v limit hg => (between γ).1.trans
      (le_of_tendsto_of_tendsto' (h f cont 1 bound) limit fun i => (between (μ i)).2.trans (hg i))⟩

end RationalAbcReading.LocalGeometry.LinearSystems.FiltrationLimits
