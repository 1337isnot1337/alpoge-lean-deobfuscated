/- Reading edition
Constructs admissible weight perturbations within δp on [1,p) for which the squared
interpolation norm splits into an integral and the squared background interpolation norm.
-/

module
public import P.AuxiliaryBounds.F.FibreInterpolationNormIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.PerturbedInterpolationNorm
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace AuxiliaryTheory.PrimeCoordinates.ImportedGap

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M)

theorem exists_eventually_reindex_sequence (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, isAdmissibleWeight p γ → SlotIndex B γ (y v)) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, isAdmissibleWeight p (d v)) (hc : ∀ v, isAdmissibleWeight p (c v)) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ d' c' : OnePoint (ZMod p) → ℝ → ℝ≥0, (∀ v, isAdmissibleWeight p (d' v)) ∧ (∀ v, isAdmissibleWeight p (c' v)) ∧
      (∀ v, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(d' v μ : ℝ) - d v μ| ≤ δ * p ∧ |(c' v μ : ℝ) - c v μ| ≤ δ * p) ∧
      norm2 (fibreInterp p N (fun v => (ratio_scalar_descends B (d' v) v ⊞₂ V B (c' v)) ⊞₂ y v) s) ^ 2 =
        ∫ μ, normSqIntegrand N d' c' μ ∂B.m + norm2 (fibreInterp p N y s) ^ 2 := by
  classical
  choose weightD nd hWeightDMeas hd' using fun v => exists_measurable_weight_approx (hd v) hδ
  choose weightC countC hWeightCMeas hc' using fun v => exists_measurable_weight_approx (hc v) hδ
  let π : ℝ → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) := fun μ => (fun v => weightD v μ, fun v => weightC v μ)
  have hπ : Measurable π := (Measurable.of_eval fun v => hWeightDMeas v).prodMk (Measurable.of_eval fun v => hWeightCMeas v)
  let γ : (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ → ℝ≥0 := fun i =>
    (π ⁻¹' {i}).indicator Real.toNNReal
  have hγ : ∀ i, isAdmissibleWeight p (γ i) := fun i => isAdmissibleWeight.id2.indicator3 (hπ (measurableSet_singleton i))
  have hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0 := by
    intro i j hij μ
    by_cases hμ : π μ = i
    · have hj : π μ ≠ j := hμ ▸ hij
      simp [γ, Set.indicator, hj]
    · simp [γ, Set.indicator, hμ]
  let S := (Fintype.piFinset fun v => Finset.range (nd v)) ×ˢ (Fintype.piFinset fun v => Finset.range (countC v))
  let a : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0 := fun v i => (i.1 v : ℝ≥0) * δ
  let b : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0 := fun v i => (i.2 v : ℝ≥0) * δ
  have hWeightOnS : ∀ (w : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0) v μ, π μ ∈ S →
      (∑ i ∈ S, w v i • γ i) μ = w v (π μ) * μ.toNNReal := by
    intro w v μ hS
    rw [Finset.sum_apply, Finset.sum_eq_single (π μ)]
    · simp [γ, Set.indicator]
    · intro i _ hi
      simp [γ, Set.indicator, Ne.symm hi]
    · exact fun h => absurd hS h
  refine ⟨fun v => ∑ i ∈ S, a v i • γ i, fun v => ∑ i ∈ S, b v i • γ i, fun v => admissible_sum γ hγ (a v) S,
    fun v => admissible_sum γ hγ (b v) S, ?_, fibre_interp_norm_sq_disjoint_sum B N s hy γ (fun i => π ⁻¹' {i}) (fun i => rfl) hγ hdisj a b S⟩
  intro v μ hμ
  have hS : π μ ∈ S := by
    simp only [S, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun v => (hd' v μ hμ).1, fun v => (hc' v μ hμ).1⟩
  have hμ0 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ (by linarith [hμ.1])
  beta_reduce
  rw [hWeightOnS a v μ hS, hWeightOnS b v μ hS]
  simp only [a, b, π, NNReal.coe_mul, NNReal.coe_natCast, hμ0]
  exact ⟨by rw [abs_sub_comm]; exact (hd' v μ hμ).2, by rw [abs_sub_comm]; exact (hc' v μ hμ).2⟩

end ZeroEstimates.Cone.PerturbedInterpolationNorm
