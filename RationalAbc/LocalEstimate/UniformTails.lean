import RationalAbc.LocalEstimate.FiltrationBounds
import RationalAbc.LocalEstimate.WeakMoments
import RationalAbc.Lifts.ConeAlgebra

/-!
# Uniform approximation by truncated filtrations

For any target error, one radius should approximate the whole family
on a set belonging to the ultrafilter. Different target errors may
need different radii and different sets of indices. Squared distance
to the truncation equals the integral of the squared excess, so this
condition depends only on the individual laws. It is stable under
monotone transforms of linear growth and under cone addition ⊞₂.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Topology MeasureTheory Set
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
open scoped NNReal ENNReal
noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.FiltrationLimits
universe u
open LatticeFiltration

-- Project 11 · P.M37829 · lines 15–27
section One
variable {L : Type*} [CompleteValuedLattice L]

theorem integrable_norm_sq (x : LatticeFiltration L) : Integrable (fun a : ℝ => ‖a‖ ^ 2) x.distribution := by
  simpa only [Real.norm_eq_abs, sq_abs] using (memLp_two_id x).integrable_sq

theorem dist_sq_excess (A : ℝ≥0) (x : LatticeFiltration L) : dist x (x.truncate A) ^ 2 = ∫ a, excessSq A a ∂x.distribution := dist_truncate_sq A x

theorem distribution_comp {φ : ℝ → ℝ} (h : MonotoneLinearGrowth φ) (x : LatticeFiltration L) : (comp φ h x).distribution = x.distribution.map φ := by
  have hm := h.mono.measurable
  rw [distribution, jointMeasure_comp, ← map_fst_jointMeasure x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hm measurable_fst]
  rfl

-- Project 11 · P.M37829 · lines 29–40
theorem truncate_comp_le {φ : ℝ → ℝ} (h : MonotoneLinearGrowth φ) {K : ℝ≥0} (hK : ∀ a, |φ a| ≤ K * (1 + |a|)) (A : ℝ≥0)
    (x : LatticeFiltration L) : dist (comp φ h x) ((comp φ h x).truncate (K * (1 + A))) ≤ K * dist x (x.truncate A) := by
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, dist_sq_excess, dist_sq_excess, distribution_comp,
    integral_map h.mono.measurable.aemeasurable (continuous_excessSq _).aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => sq_nonneg _)
    ((integrable_excessSq (integrable_norm_sq x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [excessSq, ← mul_pow, Real.norm_eq_abs]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  have := mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg
  push_cast
  linarith [hK a]

-- Project 11 · P.M37829 · lines 42–52
theorem bounded_of_const_bounds {x : LatticeFiltration L} {R : ℝ} (h₁ : const (-R) ≤ x) (h₂ : x ≤ const R) : BoundedLevels x R :=
  boundedLevels_iff.2 ⟨h₁, h₂⟩

theorem bounded_box {x y : LatticeFiltration L} {R R' : ℝ} (hx : BoundedLevels x R) (hy : BoundedLevels y R') : BoundedLevels (x ⊞₂ y) (R + R') := by
  have sum : ∀ c d : ℝ, (const c : LatticeFiltration L) ⊞₂ const d = const (c + d) := fun c d => by
    rw [box_const, ← zero_translate_eq_const, translate_translate, zero_translate_eq_const]
  refine bounded_of_const_bounds ?_ ?_
  · rw [neg_add, ← sum]; exact box_mono (boundedLevels_iff.1 hx).1 (boundedLevels_iff.1 hy).1
  · rw [← sum]; exact box_mono (boundedLevels_iff.1 hx).2 (boundedLevels_iff.1 hy).2

end One

-- Project 11 · P.M37829 · lines 54–63
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {x y : ∀ i, LatticeFiltration (L i)}

def UniformTails (𝒰 : Ultrafilter I) (x : ∀ i, LatticeFiltration (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate A) ≤ ε

namespace UniformTails

theorem of_bounded {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), BoundedLevels (x i) R) : UniformTails 𝒰 x :=
  fun _ hε => ⟨R.toNNReal, h.mono fun _ hi => by
    rw [(hi.mono (Real.le_coe_toNNReal R)).truncate_eq, dist_self]; exact hε.le⟩

-- Project 11 · P.M37829 · lines 65–86
theorem of_approximation (h : ∀ ε > 0, ∃ y, UniformTails 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) : UniformTails 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, close⟩ := h (ε / 4) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 4) (by positivity)
  refine ⟨A, (close.and hA).mono fun i hi => ?_⟩
  linarith [dist_truncate_le_of_bounded (x := x i) (boundedLevels_truncate (y i) A), dist_triangle (x i) (y i) ((y i).truncate A),
    hi.1, hi.2]

theorem congr (hx : UniformTails 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : UniformTails 𝒰 y :=
  fun ε hε => (hx ε hε).imp fun _ hA => (hA.and h).mono fun _ hi => hi.2 ▸ hi.1

theorem of_same_law {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {x' : ∀ i, LatticeFiltration (L' i)} (hx : UniformTails 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).distribution = (x i).distribution) : UniformTails 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A hA => (hA.and h).mono fun i hi => le_trans (le_of_eq <|
    (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_truncate_sq, dist_truncate_sq, hi.2])) hi.1

theorem of_constant_law {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).distribution = μ) : UniformTails 𝒰 x := by
  obtain ⟨j, hj⟩ := h.exists
  intro ε hε
  obtain ⟨A, hA⟩ := (Metric.tendsto_nhds.1 (tendsto_truncate (x j)) ε hε).exists
  refine ⟨A, h.mono fun i hi => le_trans (le_of_eq ?_) (dist_comm (x j) _ ▸ hA).le⟩
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_truncate_sq, dist_truncate_sq, hi, hj])

-- Project 11 · P.M37829 · lines 88–98
theorem common_cutoff {ι : Type*} (s : Finset ι) {z : ι → ∀ i, LatticeFiltration (L i)} (h : ∀ k ∈ s, UniformTails 𝒰 (z k)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ s, dist (z k i) ((z k i).truncate A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [dist_truncate_le_of_le (z k i) (Finset.le_sup (f := A) hk)]

theorem pair (hx : UniformTails 𝒰 x) (hy : UniformTails 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).truncate A) ≤ ε ∧ dist (y i) ((y i).truncate A) ≤ ε := by
  obtain ⟨A, hA⟩ := common_cutoff Finset.univ (z := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

-- Project 11 · P.M37829 · lines 100–117
theorem comp (hx : UniformTails 𝒰 x) {φ : ℝ → ℝ} (h : MonotoneLinearGrowth φ) : UniformTails 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.linearGrowth
  have hK : ∀ a, |φ a| ≤ C.toNNReal * (1 + |a|) := fun a =>
    (hC a).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (by positivity))
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (C.toNNReal + 1)) (by positivity)
  refine ⟨_, hA.mono fun i hi => (truncate_comp_le h hK A (x i)).trans ?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  nlinarith [dist_nonneg (x := x i) (y := (x i).truncate A)]

theorem box (hx : UniformTails 𝒰 x) (hy : UniformTails 𝒰 y) : UniformTails 𝒰 fun i => x i ⊞₂ y i := by
  refine of_approximation fun ε hε => ?_
  obtain ⟨A, hA⟩ := hx.pair hy (half_pos hε)
  refine ⟨fun i => (x i).truncate A ⊞₂ (y i).truncate A, of_bounded (.of_forall fun i =>
    bounded_box (boundedLevels_truncate _ A) (boundedLevels_truncate _ A)), hA.mono fun i hi => (dist_box_le _ _ _ _).trans ?_⟩
  linarith [hi.1, hi.2]

end UniformTails

end RationalAbcReading.LocalGeometry.LinearSystems.FiltrationLimits
