/- Reading edition
Proves measurability and upper bounds for indicator-supported ramp functions, shows scaled
ramps by decreasing weights form decreasing profiles, evaluates piecewise range sums, and
proves left linearity of the blockwise Gram pairing.
-/

module
public import P.AuxiliaryBounds.A.AveragedFiltrationEstimates
public import P.AuxiliaryBounds.L.LocalPairingConeInequalities
public import P.AuxiliaryBounds.P.ProjectiveFramesAndLayeredDigitSums
public import P.AuxiliaryBounds.F.FrameGramBoundsForLayeredDigits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.RampProfiles
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

theorem measurable_supportedRamp {U : Set ℝ} (hU : MeasurableSet U) : Measurable (indicatorWeight U) :=
  measurable_real_toNNReal.indicator hU

theorem supportedRamp_le_upper {U : Set ℝ} {lo hi : ℝ} (hUSubsetIcc : U ⊆ Set.Icc lo hi) (μ : ℝ) : indicatorWeight U μ ≤ hi.toNNReal := by
  unfold indicatorWeight
  by_cases h : μ ∈ U
  · rw [Set.indicator_of_mem h]
    exact Real.toNNReal_le_toNNReal (hUSubsetIcc h).2
  · rw [Set.indicator_of_notMem h]
    positivity

theorem isDecreasingProfile_smul_ramp {U : Set ℝ} (hU : MeasurableSet U) {lo hi : ℝ} (hUSubsetIcc : U ⊆ Set.Icc lo hi)
    {f : ℕ → ℝ≥0} (hf1 : ∀ i, f i ≤ 1) (hAntitone8 : ∀ i, f (i + 1) ≤ f i) (hErrorNonneg19 : ∀ i, n ≤ i → f i = 0) :
    IsDecreasingProfile n fun i => f i • indicatorWeight U := by
  refine ⟨fun i => (measurable_supportedRamp hU).const_smul _, ⟨hi.toNNReal, fun i μ => ?_⟩, fun i μ => ?_,
    fun i hi' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc f i * indicatorWeight U μ ≤ 1 * indicatorWeight U μ := mul_le_mul_of_nonneg_right (hf1 i) (by positivity)
      _ ≤ hi.toNNReal := by rw [one_mul]; exact supportedRamp_le_upper hUSubsetIcc μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hAntitone8 i) (by positivity)
  · funext μ
    simp [hErrorNonneg19 i hi']

theorem sum_range_piecewise_eq {m n : ℕ} (hm : m < n) (F : ℕ → ℝ) (A B : ℝ)
    (hF : ∀ i, F i = if i < m then A else if i = m then B else 0) :
    ∑ i ∈ Finset.range n, F i = m * A + B := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge m n with h | h
    · rw [ih h, hF n]
      simp [show ¬n < m by omega, show n ≠ m by omega]
    · obtain rfl : m = n := by omega
      have hs : ∑ i ∈ Finset.range m, F i = m * A := by
        rw [Finset.sum_congr rfl (g := fun _ => A) fun i hi => by simp [hF i, Finset.mem_range.1 hi]]
        simp
      rw [hs, hF m]
      simp

omit [Fact p.Prime] in
theorem logInner_comm [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : weightInner p γ γ' = weightInner p γ' γ := by
  unfold weightInner
  simp only [mul_comm]

theorem admissible_cut_out {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (i : ℕ) : isAdmissibleWeight p (ZeroEstimates.cut2 p (a i)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨(ha.1 i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  unfold ZeroEstimates.cut2
  by_cases h : μ ∈ admissibleInterval p
  · rw [Set.indicator_of_mem h]; exact hB i μ
  · rw [Set.indicator_of_notMem h]; positivity

theorem blockMinGram_add_left {x y z : ℕ → ℝ → ℝ≥0} (hx : IsDecreasingProfile n x) (hy : IsDecreasingProfile n y) (hz : IsDecreasingProfile n z)
    (θ : ℝ≥0) : blockMinGram p n (θ • x + y) z = θ * blockMinGram p n x z + blockMinGram p n y z := by
  unfold blockMinGram
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : ZeroEstimates.cut2 p ((θ • x + y) i) = θ • ZeroEstimates.cut2 p (x i) + ZeroEstimates.cut2 p (y i) := by
    unfold ZeroEstimates.cut2
    funext μ
    by_cases h : μ ∈ admissibleInterval p <;> simp [h]
  have hThetaSmul : isAdmissibleWeight p (θ • ZeroEstimates.cut2 p (x i)) := by
    obtain ⟨h1, B, hB⟩ := admissible_cut_out (p := p) hx i
    refine ⟨h1.const_smul θ, θ * B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨μ, hμ, rfl⟩) (by positivity)
  rw [hc, logInner_comm, weightInner_add_right hThetaSmul (admissible_cut_out hy i) (admissible_cut_out hz i), logInner_comm,
    logInner_comm (ZeroEstimates.cut2 p (z i)) (ZeroEstimates.cut2 p (y i))]
  congr 1
  unfold weightInner
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

end ZeroEstimates.RampProfiles
