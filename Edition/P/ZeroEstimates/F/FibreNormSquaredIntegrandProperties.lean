/- Reading edition
Defines the pointwise quadratic integrand governing fibre interpolation squared norms,
proves continuity of the limit density, and establishes measurability, nonnegativity,
upper bounds, integrability, and disjoint indicator splitting for the integrand.
-/

module
public import P.ZeroEstimates.P.ProjectivePairCoreAndWeightSplitting

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.PerturbedInterpolationNorm
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace AuxiliaryTheory.PrimeCoordinates.ImportedGap

variable {p : ℕ} [Fact p.Prime]

def normSqIntegrand (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0) (μ : ℝ) : ℝ :=
  2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
    ((μ.toNNReal * limitDensity N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2

theorem continuous_limit_density2 (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => (limitDensity N ω : ℝ) := by
  rw [Metric.continuous_iff]
  intro ω ε hε
  refine ⟨ε / (N.card + 1), by positivity, fun ω' h => ?_⟩
  rw [Real.dist_eq]
  have hc : (0 : ℝ) ≤ N.card := by positivity
  calc |(limitDensity N ω' : ℝ) - limitDensity N ω| ≤ ∑ v ∈ N, |(ω' v : ℝ) - ω v| := limitDensity_lipschitz N ω' ω
    _ ≤ ∑ _v ∈ N, ε / (N.card + 1) := Finset.sum_le_sum fun v _ => by
        have h' := (dist_le_pi_dist ω' ω v).trans_lt h
        rw [NNReal.dist_eq] at h'
        exact h'.le
    _ = N.card * (ε / (N.card + 1)) := by simp
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

theorem measurable_norm_sq_integrand (N : Finset (OnePoint (ZMod p))) {d c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    (hd : ∀ v, Measurable (d v)) (hc : ∀ v, Measurable (c v)) : Measurable (normSqIntegrand N d c) := by
  have hq : Measurable fun μ : ℝ => fun v => d v μ / μ.toNNReal :=
    Measurable.of_eval fun v => by exact (hd v).div measurable_real_toNNReal
  have hs : Measurable fun μ : ℝ => (limitDensity N (fun v => d v μ / μ.toNNReal) : ℝ) :=
    (continuous_limit_density2 N).measurable.comp hq
  have hsum : Measurable fun μ : ℝ => ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) :=
    Finset.measurable_sum _ fun v _ =>
      ((hd v).coe_nnreal_real.div_const 2).add (hc v).coe_nnreal_real
  unfold normSqIntegrand
  push_cast
  exact (measurable_const.mul (hsum.pow_const 2)).add
    (((measurable_real_toNNReal.coe_nnreal_real.mul hs).pow_const 2).div_const 2)

theorem norm_sq_integrand_nonneg (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (μ : ℝ) : 0 ≤ normSqIntegrand N d c μ := by
  unfold normSqIntegrand
  positivity

theorem norm_sq_integrand_le_of_bounds {N : Finset (OnePoint (ZMod p))} {d c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    {D C μ : ℝ} (hμ : μ ∈ Set.Ico 1 (p : ℝ)) (hD : ∀ v ∈ N, (d v μ : ℝ) ≤ D)
    (hC : ∀ v ∈ N, (c v μ : ℝ) ≤ C) :
    normSqIntegrand N d c μ ≤ 2 * (N.card * (D / 2 + C)) ^ 2 + (N.card * D) ^ 2 / 2 := by
  have hμ0 : μ.toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    linarith [hμ.1]
  have h1 : ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) ≤ N.card * (D / 2 + C) := by
    have := Finset.sum_le_sum fun v hWitness => add_le_add (div_le_div_of_nonneg_right (hD v hWitness) (by norm_num : (0:ℝ) ≤ 2)) (hC v hWitness)
    simpa [mul_add] using this
  have h2 : ((μ.toNNReal * limitDensity N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤ N.card * D := by
    have h3 : μ.toNNReal * limitDensity N (fun v => d v μ / μ.toNNReal) ≤ ∑ v ∈ N, d v μ := by
      calc μ.toNNReal * limitDensity N (fun v => d v μ / μ.toNNReal)
          ≤ μ.toNNReal * ∑ v ∈ N, d v μ / μ.toNNReal := by gcongr; exact limitDensity_le_sum N _
        _ = ∑ v ∈ N, d v μ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => mul_div_cancel₀ _ hμ0
    calc ((μ.toNNReal * limitDensity N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤ ∑ v ∈ N, (d v μ : ℝ) := by
          exact_mod_cast h3
      _ ≤ ∑ _v ∈ N, D := Finset.sum_le_sum hD
      _ = N.card * D := by simp
  unfold normSqIntegrand
  have h0 : 0 ≤ ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) := by positivity
  have h4 := pow_le_pow_left₀ h0 h1 2
  have h5 := pow_le_pow_left₀ (NNReal.coe_nonneg _) h2 2
  linarith

theorem integrable_norm_sq_integrand {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) (N : Finset (OnePoint (ZMod p)))
    {d c : OnePoint (ZMod p) → ℝ → ℝ≥0} (hd : ∀ v, isAdmissibleWeight p (d v)) (hc : ∀ v, isAdmissibleWeight p (c v)) :
    Integrable (normSqIntegrand N d c) B.m := by
  choose dBound2 hDLeMax using fun v => (hd v).2
  choose auxWeight hWeightLower using fun v => (hc v).2
  refine Integrable.of_bound (measurable_norm_sq_integrand N (fun v => (hd v).1) fun v => (hc v).1).aestronglyMeasurable
    (2 * (N.card * ((∑ v ∈ N, (dBound2 v : ℝ)) / 2 + ∑ v ∈ N, (auxWeight v : ℝ))) ^ 2 +
      (N.card * ∑ v ∈ N, (dBound2 v : ℝ)) ^ 2 / 2) ?_
  filter_upwards [ae_mem_interval B.measure_compl_support_eq_zero] with μ hμ
  rw [Real.norm_of_nonneg (norm_sq_integrand_nonneg N d c μ)]
  refine norm_sq_integrand_le_of_bounds hμ (fun v hWitness => ?_) (fun v hWitness => ?_)
  · calc (d v μ : ℝ) ≤ dBound2 v := by exact_mod_cast hDLeMax v ⟨μ, hμ, rfl⟩
      _ ≤ ∑ v ∈ N, (dBound2 v : ℝ) := Finset.single_le_sum (f := fun v => (dBound2 v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) hWitness
  · calc (c v μ : ℝ) ≤ auxWeight v := by exact_mod_cast hWeightLower v ⟨μ, hμ, rfl⟩
      _ ≤ ∑ v ∈ N, (auxWeight v : ℝ) := Finset.single_le_sum (f := fun v => (auxWeight v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) hWitness

theorem norm_sq_integrand_add_disjoint (N : Finset (OnePoint (ZMod p))) {γ : ℝ → ℝ≥0} {I : Set ℝ}
    (hI : γ = I.indicator Real.toNNReal) (ω β : OnePoint (ZMod p) → ℝ≥0) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v μ, γ μ * d v μ = 0) (hc : ∀ v μ, γ μ * c v μ = 0) (μ : ℝ) :
    normSqIntegrand N (fun v => ω v • γ + d v) (fun v => β v • γ + c v) μ =
      (2 * ((∑ v ∈ N, (ω v : ℝ)) / 2 + ∑ v ∈ N, (β v : ℝ)) ^ 2 + (limitDensity N ω : ℝ) ^ 2 / 2) *
        (γ μ * γ μ : ℝ) + normSqIntegrand N d c μ := by
  by_cases h : γ μ = 0
  · simp [normSqIntegrand, h]
  · have hDZero : ∀ v, d v μ = 0 := fun v => (mul_eq_zero.1 (hd v μ)).resolve_left h
    have hc0 : ∀ v, c v μ = 0 := fun v => (mul_eq_zero.1 (hc v μ)).resolve_left h
    have hGammaEq : γ μ = μ.toNNReal := by
      rw [hI] at h ⊢
      by_cases hm : μ ∈ I
      · exact Set.indicator_of_mem hm _
      · exact absurd (Set.indicator_of_notMem hm _) h
    have hμ0 : μ.toNNReal ≠ 0 := hGammaEq ▸ h
    have e1 : (fun v => (ω v • γ + d v) μ / μ.toNNReal) = ω := by
      funext v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hDZero, add_zero, hGammaEq]
      exact mul_div_cancel_right₀ _ hμ0
    have e2 : (fun v => d v μ / μ.toNNReal) = fun _ => 0 := by
      funext v
      simp [hDZero]
    unfold normSqIntegrand
    rw [e1, e2, limitDensity_zero]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hDZero, hc0, add_zero, ← hGammaEq]
    push_cast
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
    simp
    ring

end ZeroEstimates.Cone.PerturbedInterpolationNorm
