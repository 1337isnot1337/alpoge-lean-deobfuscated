/- Reading edition
Establishes additivity and congruence of the log inner product against torus conjugates,
and derives exact balance identities between upper and lower projective profiles on
measurable sets.
-/

module
public import P.AuxiliaryBounds.T.TowerCutDecomposition

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.CutDecomposition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

theorem log_inner_upper_add_lower (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p)
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsDecreasingProfile n (a v))
    (hc : ∀ v, IsDecreasingProfile n (c v)) (hac : ∀ v i, ∀ μ ∈ admissibleInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) (i : ℕ) :
    weightInner p (ZeroEstimates.cut2 p (upperProjectiveProfile N a c i)) (indicatorWeight U) + weightInner p (ZeroEstimates.cut2 p (lowerProjectiveProfile N a c i)) (indicatorWeight U) =
      ∑ v ∈ N, (weightInner p (ZeroEstimates.cut2 p (a v i)) (indicatorWeight U) + weightInner p (ZeroEstimates.cut2 p (c v i)) (indicatorWeight U)) := by
  have hA := isDecreasingProfile_upperMix hW ha hc hac (N := N)
  have hC := isDecreasingProfile_lowerMix hW ha hc hac (N := N)
  have hγ := admissible_torusConjugate hU hUI
  have hCutOutSumEq : ZeroEstimates.cut2 p (upperProjectiveProfile N a c i) + ZeroEstimates.cut2 p (lowerProjectiveProfile N a c i) =
      ∑ v ∈ N, (ZeroEstimates.cut2 p (a v i) + ZeroEstimates.cut2 p (c v i)) := by
    funext μ
    rw [Finset.sum_apply, Pi.add_apply]
    by_cases hμ : μ ∈ admissibleInterval p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.add_apply]
      exact_mod_cast upperMix_add_lowerMix ha hc hac i μ hμ
    · simp [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
  rw [logInner_comm, logInner_comm (ZeroEstimates.cut2 p (lowerProjectiveProfile N a c i)), ← weightInner_add_right (isAdmissibleWeight_cut_out (hA.1 i) ⟨hA.2.1.choose, hA.2.1.choose_spec i⟩)
    (isAdmissibleWeight_cut_out (hC.1 i) ⟨hC.2.1.choose, hC.2.1.choose_spec i⟩) hγ, hCutOutSumEq,
    logInner_finset_sum2 hγ _ (fun v => (isAdmissibleWeight_cut_out ((ha v).1 i) ⟨(ha v).2.1.choose, (ha v).2.1.choose_spec i⟩).add
      (isAdmissibleWeight_cut_out ((hc v).1 i) ⟨(hc v).2.1.choose, (hc v).2.1.choose_spec i⟩))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [weightInner_add_right (isAdmissibleWeight_cut_out ((ha v).1 i) ⟨(ha v).2.1.choose, (ha v).2.1.choose_spec i⟩)
    (isAdmissibleWeight_cut_out ((hc v).1 i) ⟨(hc v).2.1.choose, (hc v).2.1.choose_spec i⟩) hγ, logInner_comm, logInner_comm (indicatorWeight U)]

theorem log_inner_congr_pos {U : Set ℝ} {f f' : ℝ → ℝ≥0} (h : ∀ μ ∈ U, 0 < μ → f μ = f' μ) :
    weightInner p f (indicatorWeight U) = weightInner p f' (indicatorWeight U) := by
  unfold weightInner
  congr 1
  funext μ
  by_cases hμ : μ ∈ U
  · by_cases hpos : 0 < μ
    · rw [h μ hμ hpos]
    · have h0 : indicatorWeight U μ = 0 := by
        simp only [indicatorWeight, Set.indicator_of_mem hμ]
        exact Real.toNNReal_of_nonpos (not_lt.1 hpos)
      simp [h0]
  · have h0 : indicatorWeight U μ = 0 := by simp [indicatorWeight, hμ]
    simp [h0]

theorem log_inner_add_smul_conj {U : Set ℝ} (hU : MeasurableSet U) {f : ℝ → ℝ≥0} (hf : isAdmissibleWeight p f) (t : ℝ≥0) :
    weightInner p (f + t • indicatorWeight U) (indicatorWeight U) = weightInner p f (indicatorWeight U) + t * weightInner p (indicatorWeight U) (indicatorWeight U) := by
  have hγ : isAdmissibleWeight p (indicatorWeight U) := isAdmissibleWeight.id2.indicator3 hU
  rw [logInner_comm, weightInner_add_right hf (hγ.smul t) hγ, logInner_comm (indicatorWeight U) f]
  congr 1
  unfold weightInner
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

theorem log_inner_finset_sum {U : Set ℝ} (hU : MeasurableSet U) {ι : Type} {f : ι → ℝ → ℝ≥0}
    (hf : ∀ v, isAdmissibleWeight p (f v)) (s : Finset ι) :
    isAdmissibleWeight p (∑ v ∈ s, f v) ∧ weightInner p (∑ v ∈ s, f v) (indicatorWeight U) = ∑ v ∈ s, weightInner p (f v) (indicatorWeight U) := by
  classical
  have hγ : isAdmissibleWeight p (indicatorWeight U) := isAdmissibleWeight.id2.indicator3 hU
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by rw [Finset.sum_empty]; exact isAdmissibleWeight.const (p := p) 0, ?_⟩
    simp [weightInner]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨(hf j).add ih.1, ?_⟩
    rw [logInner_comm, weightInner_add_right (hf j) ih.1 hγ, logInner_comm, logInner_comm (indicatorWeight U), ih.2]

theorem log_inner_balance_identity {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {m : ℕ}
    {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, IsDecreasingProfile n (a v))
    (hc : ∀ v, IsDecreasingProfile n (c v)) (hac : ∀ v i, ∀ μ ∈ admissibleInterval p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (ω : OnePoint (ZMod p) → ℝ≥0) (hω : ∀ v ∈ N, ∀ μ ∈ U, a v m μ - c v m μ = ω v * μ.toNNReal)
    (hg : ∀ μ ∈ U, 0 < positiveWeightExcess N (a - c) m μ) :
    weightInner p (ZeroEstimates.cut2 p (upperProjectiveProfile N a c m)) (indicatorWeight U) + ∑ v ∈ N, weightInner p (ZeroEstimates.cut2 p (a v m)) (indicatorWeight U) +
            2 * weightInner p (indicatorWeight U) (indicatorWeight U) =
      weightInner p (ZeroEstimates.cut2 p (lowerProjectiveProfile N a c m)) (indicatorWeight U) + ∑ v ∈ N, weightInner p (ZeroEstimates.cut2 p (c v m)) (indicatorWeight U) +
        2 * (∑ v ∈ N, ((min (ω v) 1 : ℝ≥0) : ℝ)) * weightInner p (indicatorWeight U) (indicatorWeight U) := by
  classical
  set Θ : ℝ≥0 := ∑ v ∈ N, min (ω v) 1 with hΘ
  set Ω : ℝ≥0 := ∑ v ∈ N, ω v with hPos22
  have hSetMeasurable : MeasurableSet (admissibleInterval p) := measurableSet_admissibleWindow3
  have hcp : ∀ v, isAdmissibleWeight p (ZeroEstimates.cut2 p (c v m)) := fun v => by
    obtain ⟨hm', ⟨B, hB⟩, -, -⟩ := hc v
    exact isAdmissibleWeight.indicator3 ⟨hm' m, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB m μ⟩⟩ hSetMeasurable
  by_cases h0 : ∃ μ ∈ U, 0 < μ
  swap
  · push_neg at h0
    have hz : indicatorWeight U = 0 := funext fun μ => by
      by_cases hμ : μ ∈ U
      · simp [indicatorWeight, Set.indicator_of_mem hμ, Real.toNNReal_of_nonpos (h0 μ hμ)]
      · simp [indicatorWeight, hμ]
    simp [hz, weightInner]
  obtain ⟨μ₀, hMuZeroMem, hμ₀⟩ := h0
  have hAEqCAddWeight : ∀ μ ∈ U, 0 < μ → ∀ v ∈ N, a v m μ = c v m μ + ω v * μ.toNNReal := by
    intro μ hμ _ v hWitness
    have h := tsub_add_cancel_of_le (hac v m μ (hUI hμ)).1
    rw [hω v hWitness μ hμ] at h
    rw [← h, add_comm]
  have hDifferenceFormulaPos : ∀ μ ∈ U, 0 < μ →
      ((positiveWeightExcess N (a - c) m μ : ℝ≥0) : ℝ) = μ * (2 * (Θ : ℝ) - Ω - 2) ∧ 0 < 2 * (Θ : ℝ) - Ω - 2 := by
    intro μ hμ hpos
    have hX : (∑ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0))) - 2 * μ =
        μ * (2 * (Θ : ℝ) - Ω - 2) := by
      have hWitness : ∀ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0)) =
          2 * (((min (ω v) 1 : ℝ≥0) : ℝ) * μ) - (ω v : ℝ) * μ := by
        intro v hWitness
        have e : (((a - c) v m μ : ℝ≥0) : ℝ) = (ω v : ℝ) * μ := by
          simp only [Pi.sub_apply]
          rw [hω v hWitness μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hpos.le]
        rw [e, NNReal.coe_min, NNReal.coe_one, min_mul_of_nonneg _ _ hpos.le, one_mul]
      rw [Finset.sum_congr rfl hWitness, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
        hΘ, hPos22, NNReal.coe_sum, NNReal.coe_sum]
      ring
    have hg' := hg μ hμ
    unfold positiveWeightExcess at hg' ⊢
    rw [hX] at hg' ⊢
    have hMuMulCoeffPos : 0 < μ * (2 * (Θ : ℝ) - Ω - 2) := Real.toNNReal_pos.1 hg'
    exact ⟨Real.coe_toNNReal _ hMuMulCoeffPos.le, pos_of_mul_pos_right hMuMulCoeffPos hpos.le⟩
  have hpos := (hDifferenceFormulaPos μ₀ hMuZeroMem hμ₀).2
  have hThetaLeOmega : Θ ≤ Ω := Finset.sum_le_sum fun v _ => min_le_left _ _
  have hThetaCastLeOmega : (Θ : ℝ) ≤ Ω := by exact_mod_cast hThetaLeOmega
  have hOneLeTheta : 1 ≤ Θ := by
    have : (1 : ℝ) ≤ Θ := by linarith [(Ω : ℝ≥0).2]
    exact_mod_cast this
  have hThetaLeOmegaAddOne : Θ ≤ Ω + 1 := hThetaLeOmega.trans le_self_add
  have hS : ∀ μ ∈ U, 0 < μ → ((∑ v ∈ N, (a v m μ + c v m μ) : ℝ≥0) : ℝ) =
      2 * ((∑ v ∈ N, c v m μ : ℝ≥0) : ℝ) + Ω * μ := by
    intro μ hμ hp
    rw [Finset.sum_congr rfl fun v hWitness => by rw [hAEqCAddWeight μ hμ hp v hWitness]]
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Real.coe_toNNReal _ hp.le, hPos22,
      NNReal.coe_sum]
    ring
  have hCutOutFormula : ∀ μ ∈ U, 0 < μ → ZeroEstimates.cut2 p (upperProjectiveProfile N a c m) μ =
      (∑ v ∈ N, ZeroEstimates.cut2 p (c v m)) μ + ((Θ - 1) • indicatorWeight U) μ := by
    intro μ hμ hp
    have hMem51 := hUI hμ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [ZeroEstimates.cut2, upperProjectiveProfile, Set.indicator_of_mem hMem51, indicatorWeight, Set.indicator_of_mem hμ]
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_add, hS μ hμ hp, (hDifferenceFormulaPos μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub hOneLeTheta, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hCe : ∀ μ ∈ U, 0 < μ → ZeroEstimates.cut2 p (lowerProjectiveProfile N a c m) μ =
      (∑ v ∈ N, ZeroEstimates.cut2 p (c v m)) μ + ((Ω + 1 - Θ) • indicatorWeight U) μ := by
    intro μ hμ hp
    have hMem51 := hUI hμ
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [ZeroEstimates.cut2, lowerProjectiveProfile, Set.indicator_of_mem hMem51, indicatorWeight, Set.indicator_of_mem hμ]
    have hDifferenceLeSum : positiveWeightExcess N (a - c) m μ ≤ ∑ v ∈ N, (a v m μ + c v m μ) := by
      rw [← NNReal.coe_le_coe, hS μ hμ hp, (hDifferenceFormulaPos μ hμ hp).1]
      have : (0 : ℝ) ≤ ((∑ v ∈ N, c v m μ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      nlinarith
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_sub hDifferenceLeSum, hS μ hμ hp, (hDifferenceFormulaPos μ hμ hp).1, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_sub hThetaLeOmegaAddOne, Real.coe_toNNReal _ hp.le, NNReal.coe_sum]
    push_cast
    ring
  have hae : ∀ v ∈ N, weightInner p (ZeroEstimates.cut2 p (a v m)) (indicatorWeight U) = weightInner p (ZeroEstimates.cut2 p (c v m)) (indicatorWeight U) + ω v * weightInner p (indicatorWeight U) (indicatorWeight U) := by
    intro v hWitness
    rw [← log_inner_add_smul_conj hU (hcp v) (ω v)]
    refine log_inner_congr_pos fun μ hμ hp => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [ZeroEstimates.cut2, Set.indicator_of_mem (hUI hμ), indicatorWeight, Set.indicator_of_mem hμ]
    exact hAEqCAddWeight μ hμ hp v hWitness
  have hsum := log_inner_finset_sum (U := U) hU hcp N
  rw [log_inner_congr_pos (f' := (∑ v ∈ N, ZeroEstimates.cut2 p (c v m)) + (Θ - 1) • indicatorWeight U) hCutOutFormula,
    log_inner_congr_pos (f' := (∑ v ∈ N, ZeroEstimates.cut2 p (c v m)) + (Ω + 1 - Θ) • indicatorWeight U) hCe, log_inner_add_smul_conj hU hsum.1, log_inner_add_smul_conj hU hsum.1, hsum.2,
    Finset.sum_congr rfl hae, Finset.sum_add_distrib, ← Finset.sum_mul, NNReal.coe_sub hOneLeTheta,
    NNReal.coe_sub hThetaLeOmegaAddOne, NNReal.coe_add, hΘ, hPos22, NNReal.coe_sum, NNReal.coe_sum]
  push_cast
  ring

end ZeroEstimates.CutDecomposition
