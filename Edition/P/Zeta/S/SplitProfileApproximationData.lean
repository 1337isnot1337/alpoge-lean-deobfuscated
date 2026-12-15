/- Reading edition
Defines scale assumptions and approximation structures for wide and capped profile
families, with rules for weakening parameters and raising the scale bound to a power.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.P.PeakWindowRampProfileDefinitions
public import P.Zeta.S.ShiftedSumCoordinateTransfer
public import P.Zeta.S.ScaleParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

structure admissibleDefect (ce c C₀ : ℕ) (B x bound12 Θ : ℝ) (sc : InfiniteDepthScaling) (h η : ℝ) (M : ℕ) : Prop where
  scale9 : ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h
  step : DefectVanishesOn.BandScaleBounds c Θ sc h η M
  hScaleLower5 : 100 ≤ bound12
  hScaleBoundLeTheta : bound12 ≤ Θ
  etaPos : 0 < η
  etaLe : η ≤ bound12 ^ (-(C₀ : ℝ))
  hSymm : sc.n * Real.log sc.Y ≤ bound12
  hT : Real.log (h * sc.T) ≤ bound12
  hLogHTLeN : c * Real.log (h * sc.T) ≤ sc.n

theorem admissibleDefect.mono {ce c c' C₀ C₀' : ℕ} {B x bound12 Θ : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} {M M' : ℕ} (hx : 1 ≤ x)
    (hc : c' ≤ c) (hC : C₀' ≤ C₀) (hM : M' ≤ M) (s : admissibleDefect ce c C₀ B x bound12 Θ sc h η M) :
    admissibleDefect ce c' C₀' B x bound12 Θ sc h η M' := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans s.scale9.hPowLeH
  have hOneLeHT4 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) s.step.ge
  have hOneLe : (1 : ℝ) ≤ bound12 := le_trans (by norm_num) s.hScaleLower5
  refine ⟨IndexSize.scaleParameters_mono hx hc s.scale9, { s.step with
      pow_le := (pow_le_pow_right₀ hΘ hc).trans s.step.pow_le
      names := (Nat.cast_le.mpr hM).trans s.step.names }, s.hScaleLower5, s.hScaleBoundLeTheta, s.etaPos, ?_, s.hSymm, s.hT, ?_⟩
  · refine s.etaLe.trans (Real.rpow_le_rpow_of_exponent_le hOneLe ?_)
    have : (C₀' : ℝ) ≤ C₀ := Nat.cast_le.mpr hC
    linarith
  · have : (c' : ℝ) ≤ c := Nat.cast_le.mpr hc
    nlinarith [s.hLogHTLeN]

theorem admissibleDefect.pow {ce c C₀ j : ℕ} {B x bound12 Θ : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} {M M' : ℕ} (hx : 1 ≤ x) (hj : 1 ≤ j)
    (hM : (M' : ℝ) ≤ Θ ^ j) (s : admissibleDefect ce (c * j) C₀ B x bound12 Θ sc h η M) :
    admissibleDefect ce c C₀ B x bound12 (Θ ^ j) sc h η M' := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans s.scale9.hPowLeH
  have hOneLeHT4 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) s.step.ge
  have hThetaLePow : Θ ≤ Θ ^ j := le_self_pow₀ hΘ (by omega)
  have hcj : c ≤ c * j := Nat.le_mul_of_pos_right c hj
  refine ⟨IndexSize.scaleParameters_mono hx hcj s.scale9, { s.step with
      ge := s.step.ge.trans hThetaLePow
      pow_le := by rw [← pow_mul, mul_comm]; exact s.step.pow_le
      names := hM
      eta := s.step.eta.trans hThetaLePow
      hSymm := s.step.hSymm.trans hThetaLePow
      hT := s.step.hT.trans hThetaLePow }, s.hScaleLower5, s.hScaleBoundLeTheta.trans hThetaLePow, s.etaPos, s.etaLe, s.hSymm, s.hT, ?_⟩
  have : (c : ℝ) ≤ ((c * j : ℕ) : ℝ) := Nat.cast_le.mpr hcj
  nlinarith [s.hLogHTLeN]

structure SplitMatrixApproximation (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ]
    (stepFamily : Φ × Fin (r + 1) → WeightSystem) (k₀ : ℤ) (e e₂ : ℕ) (D R o S Λ em lo U δ δ₁ : ℝ) where
  u : StructuralData w (Box fun _ : GridParameters Φ β r => 2 ^ e)
  rat : HasUniformPathApproximation u R D o
  mod : AsympMonotone u S Λ em
  abv : PrimePowerApproximation.UniformStackApproximation sc (fun x : GridParameters Φ β r => (liftedStepFamily (β := β) h η stepFamily x).toBoundedStep h η) u lo U δ
  upper : ∀ ζ : ∀ x : GridParameters Φ β r, CellStableFamily w sc (2 ^ e₂) ((excessWeightFamily (β := β) h η k₀ x).toBoundedStep h η), (∀ x, PrimePowerApproximation.CellApproximationBounds (ζ x)) →
    Le liftAdd u (StructuralData.stack fun x => (ζ x).toStructuralData) (δ₁ * Real.sqrt (Fintype.card (GridParameters Φ β r)))

structure CappedProfileApproximationData (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (θ : ℝ≥0)
    (K P : σ → WeightSystem) (e ex e₃ : ℕ) (D R o ε S Λ em lo U δ δ₁ : ℝ) where
  st : HasLocalProductExpansion w sc h η (Sum.elim (cappedWeights θ K) P) (Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex)) D R o ε
  mod : AsympMonotone st.y S Λ em
  admissibleMultiplicityFamilies : ∀ (moduli4 : σ → ℕ) [∀ i, NeZero (moduli4 i)], (∀ i, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ moduli4 i) →
    (∀ i, lo ≤ Real.log (moduli4 i) ∧ Real.log (moduli4 i) ≤ U) → ∀ J : ∀ i, w.VanishingWeights sc (moduli4 i) (boundedStepFamily h η P i),
      Le addRightCoordinates (StructuralData.stack fun i => (J i).toRationalApproximantFamily.toStructuralData) st.y (δ * Real.sqrt (Fintype.card σ))
  upper : ∀ baseParam2 : ∀ i, CellStableFamily w sc (2 ^ e₃) (boundedStepFamily h η P i), (∀ i, PrimePowerApproximation.CellApproximationBounds (baseParam2 i)) →
    Le shiftRightCoordinates st.y (StructuralData.stack fun i => (baseParam2 i).toStructuralData) (δ₁ * Real.sqrt (Fintype.card σ))

end ZetaTheory.SieveParams.Sieve
