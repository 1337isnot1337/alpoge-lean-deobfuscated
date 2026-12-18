/- Reading edition
Defines uniform truncation approximability of filtration families along an ultrafilter and
proves stability under approximation, congruence, equal laws, bounded support, admissible
compositions and boxed sums.
-/

module

public import P.Auxiliary.F.FiltrationOrderLimitsAndTruncationBounds
public import P.Auxiliary.W.WeakConvergenceWithSecondMomentsPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Ultralimit3
universe u
open MetricCone Filtration2

section One
variable {L : Type*} [CompleteValuedLattice L]

theorem integrable_norm_sq_distribution (x : Filtration2 L) : Integrable (fun a : ℝ => ‖a‖ ^ 2) x.extendedGroupLaw := by
  simpa [Real.norm_eq_abs, sq_abs] using (memLp_two_id2 x).integrable_sq

theorem dist_sq_truncate_eq_integral (A : ℝ≥0) (x : Filtration2 L) : dist x (x.truncate2 A) ^ 2 = ∫ a, reductionDefect A a ∂x.extendedGroupLaw := by
  simpa [reductionDefect, Real.norm_eq_abs] using Filtration2.dist_truncate_sq A x

theorem distribution_comp {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) (x : Filtration2 L) : (comp φ h x).extendedGroupLaw = x.extendedGroupLaw.map φ := by
  have hφ : Measurable φ := h.mono.measurable
  simp only [Filtration2.extendedGroupLaw]
  rw [jointMeasure_comp φ φ h h x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hφ measurable_fst]
  rfl

theorem dist_comp_truncate_le {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) {K : ℝ≥0} (hK : ∀ a, |φ a| ≤ K * (1 + |a|))
    (A : ℝ≥0) (x : Filtration2 L) :
    dist (comp φ h x) ((comp φ h x).truncate2 (K * (1 + A))) ≤ K * dist x (x.truncate2 A) := by
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, dist_sq_truncate_eq_integral, dist_sq_truncate_eq_integral, distribution_comp, ← integral_const_mul,
    integral_map h.mono.measurable.aemeasurable (continuous_squaredExcess _).aestronglyMeasurable]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => by simp only [reductionDefect]; positivity)
    ((integrable_squaredExcess (integrable_norm_sq_distribution x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [reductionDefect, Real.norm_eq_abs, ← mul_pow]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  push_cast
  nlinarith [hK a, mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg]

theorem bounded_of_const_bounds {x : Filtration2 L} {R : ℝ} (h₁ : const (-R) ≤ x) (h₂ : x ≤ const R) : SupportedIn x R :=
  bounded_iff_const_le.2 ⟨h₁, h₂⟩

theorem supported_in_box_add {x y : Filtration2 L} {R R' : ℝ} (hx : SupportedIn x R) (hy : SupportedIn y R') :
    SupportedIn (x ⊞₂ y) (R + R') := by
  obtain ⟨hx₁, hx₂⟩ := bounded_iff_const_le.1 hx
  obtain ⟨hy₁, hy₂⟩ := bounded_iff_const_le.1 hy
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · refine top_unique ((le_of_eq ?_).trans (box_mono (L := L) hx₁ hy₁ a))
    rw [box_const, step_translate, step_const_of_le (by linarith)]
  · refine le_bot_iff.1 ((box_mono (L := L) hx₂ hy₂ a).trans (le_of_eq ?_))
    rw [box_const, step_translate, step_const_of_lt (by linarith)]

end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {x y : ∀ i, Filtration2 (L i)}

def uniformlyApproximableAlong (𝒰 : Ultrafilter I) (x : ∀ i, Filtration2 (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate2 A) ≤ ε

namespace uniformlyApproximableAlong

theorem of_bounded {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), SupportedIn (x i) R) : uniformlyApproximableAlong 𝒰 x := by
  intro ε hε
  refine ⟨R.toNNReal, h.mono fun i hi => ?_⟩
  rw [(hi.mono (Real.le_coe_toNNReal R)).truncate_eq_self, dist_self]
  exact hε.le

theorem of_uniform_approx (h : ∀ ε > 0, ∃ y, uniformlyApproximableAlong 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    uniformlyApproximableAlong 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := h (ε / 3) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 3) (by positivity)
  refine ⟨A, (hxy.and hA).mono fun i ⟨h₁, h₂⟩ => ?_⟩
  have h₃ : dist ((y i).truncate2 A) ((x i).truncate2 A) ≤ dist (x i) (y i) := by
    simpa [dist_comm] using (lipschitz_truncate (L := L i) A).dist_le_mul (y i) (x i)
  linarith [dist_triangle4 (x i) (y i) ((y i).truncate2 A) ((x i).truncate2 A)]

theorem congr (hx : uniformlyApproximableAlong 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : uniformlyApproximableAlong 𝒰 y := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx ε hε
  exact ⟨A, (hA.and h).mono fun i ⟨h₁, h₂⟩ => h₂ ▸ h₁⟩

theorem of_eventually_measure_eq {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {x' : ∀ i, Filtration2 (L' i)} (hx : uniformlyApproximableAlong 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).extendedGroupLaw = (x i).extendedGroupLaw) : uniformlyApproximableAlong 𝒰 x' := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx ε hε
  refine ⟨A, (hA.and h).mono fun i ⟨h₁, h₂⟩ => Eq.trans_le ?_ h₁⟩
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, dist_sq_truncate_eq_integral, dist_sq_truncate_eq_integral, h₂]

theorem of_eventually_const_measure {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).extendedGroupLaw = μ) : uniformlyApproximableAlong 𝒰 x := by
  obtain ⟨i₀, hi₀⟩ := h.exists
  have hc : uniformlyApproximableAlong 𝒰 (L := fun _ => L i₀) fun _ => x i₀ := by
    intro ε hε
    obtain ⟨n, hn⟩ := ((tendsto_order.1 (tendsto_dist_truncate (x i₀))).2 ε hε).exists
    exact ⟨n, Eventually.of_forall fun _ => by simpa using hn.le⟩
  exact of_eventually_measure_eq hc (h.mono fun i hi => hi.trans hi₀.symm)

theorem exists_common_support {ι : Type*} (s : Finset ι) {z : ι → ∀ i, Filtration2 (L i)}
    (h : ∀ k ∈ s, uniformlyApproximableAlong 𝒰 (z k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ s, dist (z k i) ((z k i).truncate2 A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [dist_truncate_mono (z k i) (Finset.le_sup (f := A) hk)]

theorem pair2 (hx : uniformlyApproximableAlong 𝒰 x) (hy : uniformlyApproximableAlong 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).truncate2 A) ≤ ε ∧ dist (y i) ((y i).truncate2 A) ≤ ε := by
  obtain ⟨A, hA⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max A B, (hA.and hB).mono fun i ⟨h₁, h₂⟩ => ⟨?_, ?_⟩⟩
  · linarith [dist_truncate_mono (x i) (le_max_left A B)]
  · linarith [dist_truncate_mono (y i) (le_max_right A B)]

theorem comp (hx : uniformlyApproximableAlong 𝒰 x) {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) : uniformlyApproximableAlong 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.linear_growth
  set K : ℝ≥0 := C.toNNReal
  have hK : ∀ a, |φ a| ≤ K * (1 + |a|) := fun a =>
    (hC a).trans (by gcongr; exact Real.le_coe_toNNReal C)
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (K + 1)) (by positivity)
  refine ⟨K * (1 + A), hA.mono fun i hi => (dist_comp_truncate_le h hK A (x i)).trans ?_⟩
  have hq : ε / (K + 1) * (K + 1) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hi K.coe_nonneg,
    div_nonneg hε.le (by positivity : (0 : ℝ) ≤ K + 1)]

theorem box (hx : uniformlyApproximableAlong 𝒰 x) (hy : uniformlyApproximableAlong 𝒰 y) : uniformlyApproximableAlong 𝒰 fun i => x i ⊞₂ y i := by
  refine of_uniform_approx fun ε hε => ?_
  obtain ⟨A, hA⟩ := pair2 hx hy (half_pos hε)
  refine ⟨fun i => (x i).truncate2 A ⊞₂ (y i).truncate2 A,
    of_bounded (R := A + A) (Eventually.of_forall fun i =>
      supported_in_box_add (truncate_supportedIn _ _) (truncate_supportedIn _ _)),
    hA.mono fun i ⟨h₁, h₂⟩ => (dist_box_eq_of_compatible _ _ _ _).trans (by linarith)⟩

end uniformlyApproximableAlong
end AuxiliaryTheory.Ultralimit3
