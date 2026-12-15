/- Reading edition
Bounds local pairings between two Gram pairings and establishes continuity, measurability,
integrability, and convergence under truncation.
-/

module
public import P.Auxiliary.L.LocalPairingsOfGeneratedFiltrations

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ValuedLattice
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace PairingRestriction

variable (ξ η : ProjectiveFiltration Λ M) (s : OnePoint K) (z z' : M.F) (x : ApproximableFamily Λ M)

section Density
@[reducible] local instance metricSpaceApproximable : MetricSpace (ApproximableFamily Λ M) := ValuedLattice.metricSpace2

private theorem continuous_of_dist_le_sqrt {Y : Type*} [PseudoMetricSpace Y] {F : ApproximableFamily Λ M → Y} (C : ℝ)
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(dist2 x y)) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  have := ((continuous_id'.dist continuous_const :
    Continuous fun y : ApproximableFamily Λ M => dist y x₀).sqrt.const_mul C).tendsto x₀
  simp only [dist_self, Real.sqrt_zero, mul_zero] at this
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => h y x₀) this

private theorem dist_indicator_eq_sqrt {L : Type*} [CompleteValuedLattice L] (S T : L) : dist (Filtration2.indicator2 S) (Filtration2.indicator2 T) = √(dist2 S T) := by
  rw [← Filtration2.dist_indicator_sq, Real.sqrt_sq dist_nonneg]

private theorem continuous_localPairing2 : Continuous (ApproximableFamily.localPairing s z : ApproximableFamily Λ M → ℝ) :=
  continuous_of_dist_le_sqrt (norm2 z) fun x y => abs_sub_le_iff.2
    ⟨ApproximableFamily.extension_sub_le s z x y, ValuedLattice.valDist_comm x y ▸ ApproximableFamily.extension_sub_le s z y x⟩

private theorem continuous_indicator : Continuous (Filtration2.indicator2 : ApproximableFamily Λ M → ProjectiveFiltration Λ M) :=
  continuous_of_dist_le_sqrt 1 fun x y => by rw [dist_indicator_eq_sqrt, one_mul]

private theorem continuous_indicator_eval : Continuous fun x : ApproximableFamily Λ M => Filtration2.indicator2 (x.1 s) :=
  continuous_of_dist_le_sqrt 1 fun x y => by
    rw [dist_indicator_eq_sqrt, one_mul]
    exact Real.sqrt_le_sqrt ((ApproximableFamily.dist_le_iff_forall x y _).1 le_rfl s)

private theorem le_of_dense2 {F G : ApproximableFamily Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : SaturatedFiltration M), c.generatedFiltration Λ f = Filtration2.indicator2 x → F x ≤ G x) (x : ApproximableFamily Λ M) : F x ≤ G x := by
  refine closure_minimal (s := {y | ∃ (f : ℕ) (c : SaturatedFiltration M), c.generatedFiltration Λ f = Filtration2.indicator2 y})
    (fun y ⟨f, c, hc⟩ => h y f c hc) (isClosed_le hF hG) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, 𝔞, _, ha, _, hx, _⟩ := ApproximableFamily.exists_gen_approx_pair (Λ := Λ) x x (half_pos hε)
  exact ⟨_, ⟨f, unitIntervalFiltration 𝔞 ha, generated_filtration_indicator 𝔞 ha f⟩, hx.trans_lt (half_lt_self hε)⟩

theorem gram_const_le_localPairing : pairing2 (Filtration2.indicator2 x) (ProjectiveFiltration.constantLift Λ z) ≤ ApproximableFamily.localPairing s z x := by
  refine le_of_dense2 (continuous_inner2.comp (continuous_indicator.prodMk continuous_const)) (continuous_localPairing2 s z) (fun y f c hc => ?_) x
  have := is_finite_basic_box (Λ := Λ) c f s 0 z
  rwa [hc, zero_box, local_pairing_indicator, local_pairing_indicator, ApproximableFamily.extension_zero, zero_add, inner_comm] at this

theorem localPairing_le_gram_fiber : ApproximableFamily.localPairing s z x ≤ pairing2 (Filtration2.indicator2 (x.1 s)) z := by
  refine le_of_dense2 (continuous_localPairing2 s z)
    (continuous_inner2.comp ((continuous_indicator_eval s).prodMk continuous_const)) (fun y f c hc => ?_) x
  have e : ProjectiveFiltration.eval2 (Filtration2.indicator2 y) s = Filtration2.indicator2 (y.1 s) := Filtration2.map_indicator _ _ _ y
  have := local_pairing_le_fiber_inner (Λ := Λ) c f s z
  rwa [hc, local_pairing_indicator, e, inner_comm] at this

theorem localPairing_sub_le_dist_mul : ApproximableFamily.localPairing s z x - ApproximableFamily.localPairing s z' x ≤ dist z z' * norm2 (Filtration2.indicator2 x) := by
  refine le_of_dense2 ((continuous_localPairing2 s z).sub (continuous_localPairing2 s z')) (continuous_const.mul (continuous_indicator.dist continuous_const))
    (fun y f c hc => ?_) x
  have := local_pairing_sub_le_dist_mul_norm2 (Λ := Λ) c f s z z'
  rwa [hc, local_pairing_indicator, local_pairing_indicator] at this
end Density

theorem continuous_localPairing_left : Continuous fun z : M.F => ApproximableFamily.localPairing s z x :=
  (LipschitzWith.of_le_add_mul' (norm2 (Filtration2.indicator2 x)) fun z z' => by
    linarith [localPairing_sub_le_dist_mul s z z' x]).continuous

theorem measurable_localPairing_step : Measurable fun a => ApproximableFamily.localPairing s z (ξ.step a) := by
  have up : Monotone fun x : ApproximableFamily Λ M => ApproximableFamily.localPairing s z x - ApproximableFamily.localPairing s (z ⊓ 0) x := fun y x h => by
    have := ApproximableFamily.extension_sub_mono s h (z := z ⊓ 0) (z' := z) fun _ => inf_le_left
    linarith
  have down : Antitone fun x : ApproximableFamily Λ M => ApproximableFamily.localPairing s (z ⊓ 0) x := fun y x h => by
    have := ApproximableFamily.extension_sub_mono s h (z := z ⊓ 0) (z' := 0) fun _ => inf_le_right
    rw [ApproximableFamily.extension_zero, ApproximableFamily.extension_zero] at this
    linarith
  have := (Monotone.comp_antitone up ξ.anti).measurable.add (Antitone.comp down ξ.anti).measurable
  simpa [Function.comp_def, Pi.add_def] using this

private theorem abs_degree_integrand_le_of_between {z₁ z₂ : M.F} (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) (a : ℝ) :
    |Filtration2.degreeIntegrand (ApproximableFamily.localPairing s z) ξ a| ≤ |Filtration2.degreeIntegrand (ApproximableFamily.localPairing s z₁) ξ a| + |Filtration2.degreeIntegrand (ApproximableFamily.localPairing s z₂) ξ a| := by
  refine le_trans ?_ (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  rcases le_or_gt a 0 with ha | ha
  · have k₁ := ApproximableFamily.extension_sub_mono s (le_top : ξ.step a ≤ ⊤) h₁
    have k₂ := ApproximableFamily.extension_sub_mono s (le_top : ξ.step a ≤ ⊤) h₂
    simp only [Filtration2.degreeIntegrand, ha, ↓reduceIte] at k₁ k₂ ⊢
    rw [max_comm]
    exact abs_le_max_abs_abs (by linarith) (by linarith)
  · have k₁ := ApproximableFamily.extension_sub_mono s (bot_le : ⊥ ≤ ξ.step a) h₁
    have k₂ := ApproximableFamily.extension_sub_mono s (bot_le : ⊥ ≤ ξ.step a) h₂
    simp only [Filtration2.degreeIntegrand, ha.not_ge, ↓reduceIte, local_pairing_bot] at k₁ k₂ ⊢
    exact abs_le_max_abs_abs (by linarith) (by linarith)

theorem integrable_centered_localPairing : Integrable (Filtration2.degreeIntegrand (ApproximableFamily.localPairing s z) ξ) := by
  refine Filtration2.integrable_degreeIntegrand_of_bounds (lo := fun a => pairing2 (Filtration2.indicator2 (ξ.step a)) (ProjectiveFiltration.constantLift Λ z))
    (hi := fun a => pairing2 (Filtration2.indicator2 ((ξ.eval2 s).step a)) z) (measurable_localPairing_step ξ s z) ?_ ?_
    fun a => ⟨gram_const_le_localPairing s z _, localPairing_le_gram_fiber s z _⟩
  · simpa only [show (ProjectiveFiltration.constantLift Λ z).mean2 = z.mean2 from Filtration2.degree_map2 _ _ _ _, local_pairing_top] using Filtration2.integrable_centered_inner_step ξ (ProjectiveFiltration.constantLift Λ z)
  · simpa only [local_pairing_top] using Filtration2.integrable_centered_inner_step (ξ.eval2 s) z

theorem tendsto_localPairing_truncate : Tendsto (fun A : ℝ≥0 => ProjectiveFiltration.localPairing s (z.truncate2 A) ξ) atTop (𝓝 (ProjectiveFiltration.localPairing s z ξ)) := by
  have e : ∀ w : M.F, ProjectiveFiltration.localPairing s w ξ = ∫ a, Filtration2.degreeIntegrand (ApproximableFamily.localPairing s w) ξ a :=
    fun w => Filtration2.integratedDegree_eq_integral (integrable_centered_localPairing ξ s w)
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun a => |Filtration2.degreeIntegrand (ApproximableFamily.localPairing s (z ⊓ 0)) ξ a| + |Filtration2.degreeIntegrand (ApproximableFamily.localPairing s (z ⊔ 0)) ξ a|)
    (.of_forall fun A => (integrable_centered_localPairing ξ s _).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => ?_)
    ((integrable_centered_localPairing ξ s _).abs.add (integrable_centered_localPairing ξ s _).abs) (.of_forall fun a => ?_)
  · rw [Real.norm_eq_abs]
    exact abs_degree_integrand_le_of_between ξ s _ (Filtration2.truncate_mem_inf_sup_zero A z).1 (Filtration2.truncate_mem_inf_sup_zero A z).2 a
  · have c := fun x : ApproximableFamily Λ M => ((continuous_localPairing_left s x).tendsto z).comp (Filtration2.tendsto_truncate z)
    unfold Filtration2.degreeIntegrand
    split_ifs
    · exact (c (ξ.step a)).sub (c ⊤)
    · simpa only [sub_zero, Function.comp_def] using c (ξ.step a)

private theorem abs_localPairing_sub_le {R : ℝ} (hz : z.SupportedIn R) (x y : ApproximableFamily Λ M) (h : y ≤ x) :
    |ApproximableFamily.localPairing s z x - ApproximableFamily.localPairing s z y| ≤ R * (val x - val y) := by
  have lo : ∀ a, (Filtration2.const (-R) : M.F).step a ≤ z.step a := fun a => by
    rw [Filtration2.step_const]; split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have hi : ∀ a, z.step a ≤ (Filtration2.const R : M.F).step a := fun a => by
    rw [Filtration2.step_const]; split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  have c : ∀ c : ℝ, ApproximableFamily.localPairing s (Filtration2.const c : M.F) x - ApproximableFamily.localPairing s (Filtration2.const c) y = c * (val x - val y) := fun c => by
    simp only [← Filtration2.zero_translate, ApproximableFamily.extension_shift, ApproximableFamily.extension_zero]
    ring
  have h₁ := ApproximableFamily.extension_sub_mono s h lo
  have h₂ := ApproximableFamily.extension_sub_mono s h hi
  rw [c] at h₁ h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem continuous_localPairing_truncate (A : ℝ≥0) : Continuous (ProjectiveFiltration.localPairing s (z.truncate2 A) : ProjectiveFiltration Λ M → ℝ) := by
  have hPairingLip : ∀ S T : ApproximableFamily Λ M, ApproximableFamily.localPairing s (z.truncate2 A) S - ApproximableFamily.localPairing s (z.truncate2 A) T ≤ A * dist2 S T :=
    ValuedLattice.sub_le_dist_of_comparable_bound (abs_localPairing_sub_le s _ (Filtration2.truncate_supportedIn z A))
  refine (LipschitzWith.of_le_add_mul' (A * √(mass2 (ApproximableFamily Λ M))) fun ξ η => ?_).continuous
  exact sub_le_iff_le_add'.1 (Filtration2.integratedDegree_sub_le_dist A.2 hPairingLip (integrable_centered_localPairing ξ s _) (integrable_centered_localPairing η s _))

end PairingRestriction
end LocalModels
end AuxiliaryTheory
