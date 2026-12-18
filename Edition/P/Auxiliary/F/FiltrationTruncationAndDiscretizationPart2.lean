/- Reading edition
Shows clamping and grid-floor maps are admissible monotone reparametrizations of
filtrations, computes squared distances to reparametrized filtrations as integrals, and
proves truncations converge while discretizations stay within δ·√mass.
-/

module

public import P.Auxiliary.F.FiltrationCompositionAndJointMeasures
public import P.Auxiliary.F.FiltrationMetricCompletenessPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2.FiltrationCalculus
variable {L : Type*} [CompleteValuedLattice L]

theorem admissible_id : MonotoneWithLinearGrowth id :=
  ⟨monotone_id, 1, fun a => by simp⟩

theorem lipschitzWith_clamp (A : ℝ≥0) : LipschitzWith 1 fun a : ℝ => max (-(A : ℝ)) (min A a) :=
  (LipschitzWith.id.const_min (A : ℝ)).const_max (-(A : ℝ))

theorem admissible_clamp (A : ℝ≥0) : MonotoneWithLinearGrowth fun a => max (-A) (min A a) := by
  refine ⟨fun a b h => by gcongr, 1, fun a => ?_⟩
  have := (lipschitzWith_clamp A).dist_le_mul a 0
  simp [A.coe_nonneg] at this
  linarith

theorem sub_clamp_sq (A : ℝ≥0) (a : ℝ) :
    (a - max (-(A : ℝ)) (min A a)) ^ 2 = max (|a| - A) 0 ^ 2 := by
  have := A.coe_nonneg
  grind [abs_of_nonneg, abs_of_nonpos]

theorem sub_gridFloor_mem_Icc {δ : ℝ} (hδ : 0 < δ) (θ a : ℝ) : a - (θ + δ * ⌊(a - θ) / δ⌋) ∈ Icc 0 δ := by
  have h1 := (le_div_iff₀ hδ).1 (Int.floor_le ((a - θ) / δ))
  have h2 := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one ((a - θ) / δ))
  constructor <;> linarith

theorem admissible_gridFloor {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : MonotoneWithLinearGrowth fun a => θ + δ * ⌊(a - θ) / δ⌋ := by
  refine ⟨fun a b h => ?_, 1 + δ, fun a => ?_⟩
  · have := Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right h θ) hδ.le)
    gcongr
  · have h := sub_gridFloor_mem_Icc hδ θ a
    rw [abs_le]
    constructor <;> nlinarith [h.1, h.2, le_abs_self a, neg_abs_le a, abs_nonneg a]

theorem dist_comp_sq (φ ψ : ℝ → ℝ) (hφ : MonotoneWithLinearGrowth φ) (hψ : MonotoneWithLinearGrowth ψ) (x : Filtration2 L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.extendedGroupLaw := by
  have hm : Measurable fun p : ℝ × ℝ => (φ p.1, ψ p.2) :=
    (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
  have hd : Measurable fun a : ℝ => (a, a) := measurable_id.prodMk measurable_id
  rw [dist_sq_eq_integral_shiftOverlap, jointMeasure_comp, jointMeasure_self, Measure.map_map hm hd,
    integral_map (hm.comp hd).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  rfl

theorem dist_comp_sq2 {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) (x : Filtration2 L) :
    dist x (comp φ h x) ^ 2 = ∫ a, (a - φ a) ^ 2 ∂x.extendedGroupLaw := by
  simpa [comp_id2] using dist_comp_sq id φ admissible_id h x

theorem lipschitz_comp {φ : ℝ → ℝ} (h : MonotoneWithLinearGrowth φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : Filtration2 L → Filtration2 L) := by
  refine .of_dist_le_mul fun x y => le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hm : Measurable fun p : ℝ × ℝ => (φ p.1, φ p.2) :=
    (h.mono.measurable.comp measurable_fst).prodMk (h.mono.measurable.comp measurable_snd)
  rw [dist_sq_eq_integral_shiftOverlap, jointMeasure_comp, integral_map hm.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), mul_pow, dist_sq_eq_integral_shiftOverlap, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _)
    (((memLp_fst_jointMeasure x y).sub (memLp_snd_jointMeasure x y)).integrable_sq.const_mul _) (ae_of_all _ fun p => ?_)
  simpa [Real.dist_eq, mul_pow] using pow_le_pow_left₀ dist_nonneg (hK.dist_le_mul p.1 p.2) 2

theorem lipschitz_truncate (A : ℝ≥0) : LipschitzWith 1 (truncate2 A : Filtration2 L → Filtration2 L) := by
  rw [show (truncate2 A : Filtration2 L → Filtration2 L) = comp _ (admissible_clamp A) from funext (truncate_eq_comp A _)]
  exact lipschitz_comp _ (lipschitzWith_clamp A)

theorem dist_truncate_sq (A : ℝ≥0) (x : Filtration2 L) :
    dist x (x.truncate2 A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.extendedGroupLaw := by
  rw [truncate_eq_comp A (admissible_clamp A) x, dist_comp_sq2]
  exact integral_congr_ae (ae_of_all _ fun a => sub_clamp_sq A a)

theorem le_of_sq_eq_integral_sq_of_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {d δ : ℝ} (hδ : 0 ≤ δ) (hd : d ^ 2 = ∫ p, f p ^ 2 ∂μ) (hf : ∀ᵐ p ∂μ, |f p| ≤ δ) :
    d ≤ δ * √(μ.real univ) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [hd, mul_pow, Real.sq_sqrt measureReal_nonneg, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) (integrable_const _)
    (hf.mono fun p hp => ?_)
  simpa using pow_le_pow_left₀ (abs_nonneg _) hp 2

theorem dist_discretize_le {δ θ : ℝ} (hδ : 0 < δ) (x : Filtration2 L) :
    dist x (x.discretize δ θ hδ) ≤ δ * √(mass2 L) := by
  rw [discretize_eq_comp hδ (admissible_gridFloor hδ θ), ← distribution_univ x]
  exact le_of_sq_eq_integral_sq_of_ae_bound hδ.le (dist_comp_sq2 _ x) (ae_of_all _ fun a =>
    abs_le.2 ⟨by linarith [(sub_gridFloor_mem_Icc hδ θ a).1], (sub_gridFloor_mem_Icc hδ θ a).2⟩)

theorem dist_le_of_le_translate {x y : Filtration2 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.translate2 δ)
    (h₂ : y ≤ x.translate2 δ) : dist x y ≤ δ * √(mass2 L) := by
  have h : ∀ᵐ p ∂jointMeasure x y, p.2 ≤ p.1 + δ :=
    ae_of_ae_map measurable_swap.aemeasurable (jointMeasure_swap x y ▸ ae_fst_le_snd_add_of_le_translate h₂)
  rw [← jointMeasure_univ x y]
  exact le_of_sq_eq_integral_sq_of_ae_bound hδ (dist_sq_eq_integral_shiftOverlap x y) (((ae_fst_le_snd_add_of_le_translate h₁).and h).mono fun p hp =>
    abs_le.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩)

theorem tendsto_truncate (x : Filtration2 L) : Tendsto (fun A : ℝ≥0 => truncate2 A x) atTop (𝓝 x) := by
  have hsq : Tendsto (fun A : ℝ≥0 => ∫ a, max (|a| - A) 0 ^ 2 ∂x.extendedGroupLaw) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := x.extendedGroupLaw) (l := atTop)
      (F := fun (A : ℝ≥0) (a : ℝ) => max (|a| - A) 0 ^ 2) (f := fun _ => (0 : ℝ))
      (fun a : ℝ => a ^ 2) (.of_forall fun A => (by fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun A => ae_of_all _ fun a => ?_) (memLp_two_id2 x).integrable_sq
      (ae_of_all _ fun a => ?_)
    · simpa only [integral_zero] using this
    · rw [Real.norm_of_nonneg (by positivity), ← sq_abs a]
      gcongr
      exact max_le (by linarith [A.coe_nonneg]) (abs_nonneg a)
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop |a|.toNNReal).mono fun A hA => ?_)
      simp [Real.toNNReal_le_iff_le_coe.1 hA]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm x, ← dist_truncate_sq, Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end Filtration2.FiltrationCalculus
end AuxiliaryTheory
