/- Reading edition
Establishes tower sandwich bounds, existence of frames, modulus lift bounds with nonempty
lift data, and evaluates the decreasing-profile sum as h times the profile weight.
-/

module
public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.G.GoodModuliForGridIntervals
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.B.BoundedStepLogarithmicBands
public import P.Zeta.L.LogFormSetupConstruction
public import P.Zeta.D.DyadicFrameExistence
public import P.Zeta.P.ParameterSetupFrames

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem tower_sandwich_bounds : ∀ c' : ℕ, ∃ threshold3 C₀ : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ}
    {M : ℕ} {z : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50), 1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η M →
    100 ≤ z → z ≤ bound12 → sc.n * Real.log sc.Y ≤ z → ZetaTheory.TowerSandwichBounds c' sc (ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (MatrixExpBound.topScaleIndex η)) Θ z :=
  ParameterSetup.exists_exponents_for_tower_sandwich

theorem exists_frame4 : ∀ c' : ℕ, ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ}
    {M : ℕ} {z : ℝ} {σ : Type} [Fintype σ] {P : σ → WeightSystem} {m N : ℕ} {e : σ → ℕ}
    (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50), 1 ≤ x → admissibleDefect ce c c' B x bound12 Θ sc h η M → m ≤ sc.n →
    (∀ α, (P α).withinBounds m 0 (MatrixExpBound.topScaleIndex η)) → (Fintype.card σ : ℝ) ≤ Θ →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    Θ ^ 20 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) →
    ∃ Ω : σ → ℕ, ZetaTheory.Frame c' sc (ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (MatrixExpBound.topScaleIndex η)) Θ z N (boundedStepFamily h η P) (fun α => 2 ^ e α) Ω :=
  ParameterSetup.exists_dyadic_frame_of_admissibleDefect

theorem moduli_bounds_and_lifts (hH : BandApproximantExists) : ∀ c' : ℕ, ∃ threshold3 C₀ : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ}
    {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {M : ℕ} {z : ℝ} {σ : Type} {P : σ → WeightSystem} {m : ℕ} {e : σ → ℕ},
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η M → m ≤ sc.n → (∀ α, (P α).withinBounds m 0 (MatrixExpBound.topScaleIndex η)) → z ≤ bound12 →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    (∀ α, ((2 ^ e α : ℕ) : ℝ) * (h * sc.T) ^ c' ≤ ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ) + z ≤ sc.T / 2) ∧
      ∀ α (Q : ℕ) [NeZero Q], 2 ^ (e α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (e α + 2 * sc.n) * 2 ^ e α →
        Nonempty (w.VanishingWeights sc Q (boundedStepFamily h η P α)) :=
  ParameterSetup.hundred_le_lam hH

theorem decreasing_sum_eq_wt {h η : ℝ} {P : WeightSystem} {m n : ℕ} (hh : 0 < h) (hη : 0 < η) (hm : m ≤ n)
    (hP : P.withinBounds m 0 (MatrixExpBound.topScaleIndex η)) : ZetaTheory.totalProfileMass n (P.toBoundedStep h η) = h * P.wt η m 0 (MatrixExpBound.topScaleIndex η) := by
  classical
  obtain ⟨-, -, hPBound, hsupp⟩ := hP
  have hMemIocIffCeil : ∀ μ : ℝ, 0 < μ → ∀ k : ℤ,
      μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) ↔ ⌈Real.log (μ / h) / η⌉ - 1 = k := by
    intro μ hμ k
    have hMuDivHPos : 0 < μ / h := div_pos hμ hh
    rw [Set.mem_Ioc, sub_eq_iff_eq_add, Int.ceil_eq_iff]
    have e1 : h * Real.exp (k * η) < μ ↔ (k : ℝ) < Real.log (μ / h) / η := by
      rw [lt_div_iff₀ hη, Real.lt_log_iff_exp_lt hMuDivHPos, lt_div_iff₀ hh, mul_comm h]
    have e2 : μ ≤ h * Real.exp ((k + 1) * η) ↔ Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
      rw [div_le_iff₀ hη, Real.log_le_iff_le_exp hMuDivHPos, div_le_iff₀ hh, mul_comm h]
    rw [e1, e2]
    push_cast
    constructor
    · rintro ⟨a, b⟩; exact ⟨by linarith, b⟩
    · rintro ⟨a, b⟩; exact ⟨by linarith, b⟩
  have hBoundedStepEqOn : ∀ j, Set.EqOn (fun μ => ((P.toBoundedStep h η j μ : ℝ≥0) : ℝ))
      (fun μ => ∑ k ∈ Finset.Ico 0 (MatrixExpBound.topScaleIndex η),
        (Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))).indicator (fun _ => (P j k : ℝ)) μ)
      (Set.Ioi 0) := by
    intro j μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    simp only [Set.indicator_apply, hMemIocIffCeil μ hμ']
    rw [Finset.sum_ite_eq]
    simp only [WeightSystem.toBoundedStep, if_pos hμ']
    split_ifs with hk
    · rfl
    · have h0 : P j (⌈Real.log (μ / h) / η⌉ - 1) = 0 := by
        by_contra hNonzero
        exact hk (Finset.mem_Ico.mpr (hsupp j _ hNonzero))
      simp [h0]
  have hBoundedStepIntegral : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), ((P.toBoundedStep h η j μ : ℝ≥0) : ℝ) =
      h * ∑ k ∈ Finset.Ico 0 (MatrixExpBound.topScaleIndex η), (P j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioi (hBoundedStepEqOn j), integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) ⊆ Set.Ioi 0 :=
        fun x hx => lt_trans (mul_pos hh (Real.exp_pos _)) hx.1
      have hle : h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hh.le
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub, setIntegral_const,
        Real.volume_real_Ioc, max_eq_left (by linarith), smul_eq_mul]
      ring
    · intro k _
      exact ((integrableOn_const (μ := MeasureTheory.volume) measure_Ioc_lt_top.ne).integrable_indicator
        measurableSet_Ioc).integrableOn
  unfold ZetaTheory.totalProfileMass WeightSystem.wt
  simp_rw [hBoundedStepIntegral]
  rw [Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ hm]
  rw [Finset.sum_eq_zero (s := Finset.Ico m n) (fun j hj => ?_), add_zero]
  have hMLeJ : m ≤ j := (Finset.mem_Ico.mp hj).1
  have hz : ∀ k, P j k = 0 := fun k => hPBound j k hMLeJ
  simp [hz]

end ZetaTheory.SieveParams.Sieve
