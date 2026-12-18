/- Reading edition
Defines uniform approximation by truncations along an ultrafilter and proves stability
under admissible composition, filtration addition and eventual equality of distributions.
-/

module

public import P.Auxiliary.F.FiltrationMapsAndTruncation
public import P.Auxiliary.W.WeakMeasureLimitsAndQuadraticTails

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.FiltrationUltraproduct
universe u
open MetricCone Filtration2

section One
variable {L : Type*} [CompleteValuedLattice L]

theorem integrable_norm_sq_distribution (x : Filtration2 L) : Integrable (fun a : ℝ => ‖a‖ ^ 2) x.marginalMeasure := by
  simpa only [Real.norm_eq_abs, sq_abs] using (memLp_two_id2 x).integrable_sq

theorem dist_sq_truncate_eq_integral (A : ℝ≥0) (x : Filtration2 L) : dist x (x.truncate2 A) ^ 2 = ∫ a, squaredNormExcess A a ∂x.marginalMeasure := dist_truncate_sq A x

theorem distribution_comp {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) (x : Filtration2 L) : (comp φ h x).marginalMeasure = x.marginalMeasure.map φ := by
  have hm := h.mono.measurable
  rw [marginalMeasure, jointMeasure_comp, ← map_fst_jointMeasure x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hm measurable_fst]
  rfl

theorem dist_comp_truncate_le {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) {K : ℝ≥0} (hK : ∀ a, |φ a| ≤ K * (1 + |a|)) (A : ℝ≥0)
    (x : Filtration2 L) : dist (comp φ h x) ((comp φ h x).truncate2 (K * (1 + A))) ≤ K * dist x (x.truncate2 A) := by
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, dist_sq_truncate_eq_integral, dist_sq_truncate_eq_integral, distribution_comp,
    integral_map h.mono.measurable.aemeasurable (continuous_squaredExcess _).aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => sq_nonneg _)
    ((integrable_squaredExcess (integrable_norm_sq_distribution x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [squaredNormExcess, ← mul_pow, Real.norm_eq_abs]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  have := mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg
  push_cast
  linarith [hK a]

theorem bounded_of_const_bounds {x : Filtration2 L} {R : ℝ} (h₁ : const (-R) ≤ x) (h₂ : x ≤ const R) : SupportedIn x R :=
  bounded_iff_const_le.2 ⟨h₁, h₂⟩

theorem bounded_box {x y : Filtration2 L} {R R' : ℝ} (hx : SupportedIn x R) (hy : SupportedIn y R') : SupportedIn (x ⊞₂ y) (R + R') := by
  have sum : ∀ c d : ℝ, (const c : Filtration2 L) ⊞₂ const d = const (c + d) := fun c d => by
    rw [box_const, ← zero_translate, translate2_translate2, zero_translate]
  refine bounded_of_const_bounds ?_ ?_
  · rw [neg_add, ← sum]; exact box_mono (bounded_iff_const_le.1 hx).1 (bounded_iff_const_le.1 hy).1
  · rw [← sum]; exact box_mono (bounded_iff_const_le.1 hx).2 (bounded_iff_const_le.1 hy).2

end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {x y : ∀ i, Filtration2 (L i)}

def uniformlyApproximableAlong (𝒰 : Ultrafilter I) (x : ∀ i, Filtration2 (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate2 A) ≤ ε

namespace uniformlyApproximableAlong

theorem of_bounded {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), SupportedIn (x i) R) : uniformlyApproximableAlong 𝒰 x :=
  fun _ hε => ⟨R.toNNReal, h.mono fun _ hi => by
    rw [(hi.mono (Real.le_coe_toNNReal R)).truncate_eq_self, dist_self]; exact hε.le⟩

theorem of_uniform_approx (h : ∀ ε > 0, ∃ y, uniformlyApproximableAlong 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) : uniformlyApproximableAlong 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, hYApprox⟩ := h (ε / 4) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 4) (by positivity)
  refine ⟨A, (hYApprox.and hA).mono fun i hi => ?_⟩
  linarith [dist_truncate_le_two_mul (x := x i) (truncate_supportedIn (y i) A), dist_triangle (x i) (y i) ((y i).truncate2 A),
    hi.1, hi.2]

theorem congr (hx : uniformlyApproximableAlong 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : uniformlyApproximableAlong 𝒰 y :=
  fun ε hε => (hx ε hε).imp fun _ hA => (hA.and h).mono fun _ hi => hi.2 ▸ hi.1

theorem of_eventually_measure_eq {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {x' : ∀ i, Filtration2 (L' i)} (hx : uniformlyApproximableAlong 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).marginalMeasure = (x i).marginalMeasure) : uniformlyApproximableAlong 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A hA => (hA.and h).mono fun i hi => le_trans (le_of_eq <|
    (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_truncate_sq, dist_truncate_sq, hi.2])) hi.1

theorem of_eventually_const_measure {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).marginalMeasure = μ) : uniformlyApproximableAlong 𝒰 x := by
  obtain ⟨j, hj⟩ := h.exists
  intro ε hε
  obtain ⟨A, hA⟩ := (Metric.tendsto_nhds.1 (tendsto_truncate (x j)) ε hε).exists
  refine ⟨A, h.mono fun i hi => le_trans (le_of_eq ?_) (dist_comm (x j) _ ▸ hA).le⟩
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_truncate_sq, dist_truncate_sq, hi, hj])

theorem exists_common_truncation {ι : Type*} (s : Finset ι) {z : ι → ∀ i, Filtration2 (L i)} (h : ∀ k ∈ s, uniformlyApproximableAlong 𝒰 (z k)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ s, dist (z k i) ((z k i).truncate2 A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [dist_truncate_mono (z k i) (Finset.le_sup (f := A) hk)]

theorem pair2 (hx : uniformlyApproximableAlong 𝒰 x) (hy : uniformlyApproximableAlong 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).truncate2 A) ≤ ε ∧ dist (y i) ((y i).truncate2 A) ≤ ε := by
  obtain ⟨A, hA⟩ := exists_common_truncation Finset.univ (z := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem comp (hx : uniformlyApproximableAlong 𝒰 x) {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) : uniformlyApproximableAlong 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.linear_growth
  have hK : ∀ a, |φ a| ≤ C.toNNReal * (1 + |a|) := fun a =>
    (hC a).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (by positivity))
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (C.toNNReal + 1)) (by positivity)
  refine ⟨_, hA.mono fun i hi => (dist_comp_truncate_le h hK A (x i)).trans ?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  nlinarith [dist_nonneg (x := x i) (y := (x i).truncate2 A)]

theorem box (hx : uniformlyApproximableAlong 𝒰 x) (hy : uniformlyApproximableAlong 𝒰 y) : uniformlyApproximableAlong 𝒰 fun i => x i ⊞₂ y i := by
  refine of_uniform_approx fun ε hε => ?_
  obtain ⟨A, hA⟩ := hx.pair2 hy (half_pos hε)
  refine ⟨fun i => (x i).truncate2 A ⊞₂ (y i).truncate2 A, of_bounded (.of_forall fun i =>
    bounded_box (truncate_supportedIn _ A) (truncate_supportedIn _ A)), hA.mono fun i hi => (dist_box_le_add_dist _ _ _ _).trans ?_⟩
  linarith [hi.1, hi.2]

end uniformlyApproximableAlong
end AuxiliaryTheory.FiltrationUltraproduct
