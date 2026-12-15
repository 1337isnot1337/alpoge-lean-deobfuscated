/- Reading edition
Shows thresholding, restriction, modulus change and threshold lifting preserve the shifted
ordering with additive errors, and that a thresholded regular stack is close to a boxed
reference family.
-/

module

public import P.Zeta.T.ThresholdModulusLift
public import P.Zeta.M.ModulusTransferOfActionBounds
public import P.Zeta.W.WraparoundEventCounting
public import P.Zeta.T.ThresholdLiftReweightApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {q₁ q₁' : σ → ℕ} [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)]

def pairShift (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
    (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) :=
  (liftAdd a.1 d.1, liftAdd a.2 d.2)

theorem le_threshold (θ : ℝ≥0) (y : StructuralData w (∀ α, ZMod (q α))) (η : StructuralData w (∀ α, ZMod (q₁ α))) {δ : ℝ}
    (h : Le liftAdd y η δ) (hT : isAdmissible2 sc) :
    Le liftAdd (cutOutInWeight θ y) (cutOutInWeight θ η) (δ + lowDigitSum sc 3) := by
  have hTPos4 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have hLowDigitSum2 : 0 ≤ lowDigitSum sc 3 := by
    unfold lowDigitSum
    exact Real.rpow_nonneg hTPos4 _
  exact le_mono_error2 (le_smoothing h θ) (by linarith)

theorem decay_three_bounds (hT : isAdmissible2 sc) : 0 ≤ (sc.T ^ 9)⁻¹ ∧ (sc.T ^ 9)⁻¹ ≤ 1 ∧ 0 ≤ lowDigitSum sc 3 := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos4 : (0 : ℝ) ≤ sc.T := le_trans zero_le_one hOneLeT
  refine ⟨inv_nonneg.mpr (pow_nonneg hTPos4 9), inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT), ?_⟩
  unfold lowDigitSum
  exact Real.rpow_nonneg hTPos4 _

theorem le_restrict_restrict (y : StructuralData w (∀ α, ZMod (q α))) (η : StructuralData w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le liftAdd y η δ) (hLiftComparison : AsympMonotone y S Λ e) (hT : isAdmissible2 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (hQOneScale : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (hqOnePrimeScaleLeqOne : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le liftAdd (restrict2 1 q' y) (restrict2 1 q₁' η) (δ + e + Λ * hKBound6 ((sc.T ^ 9)⁻¹) S + lowDigitSum sc 3) := by
  obtain ⟨h0, h1, hLowDigitSum2⟩ := decay_three_bounds hT
  exact le_mono_error2 (ModulusTransfer3.le_restrict h hLiftComparison h0 h1
    (WraparoundCounting.card_wraparound_pairs_le2 (q := q) hT hσ hQOneScale hqOnePrimeScaleLeqOne)) (by linarith)

theorem le_changeModulus (θ : ℝ≥0) (y : StructuralData w (∀ α, ZMod (q α))) (η : StructuralData w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le liftAdd y η δ) (hLiftComparison : AsympMonotone y S Λ e) (hT : isAdmissible2 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (hQOneScale : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (hqOnePrimeScaleLeqOne : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le liftAdd (changeModulus θ q' y) (changeModulus θ q₁' η) (δ + e + Λ * hKBound6 ((sc.T ^ 9)⁻¹) S + lowDigitSum sc 3) := by
  obtain ⟨h0, h1, hLowDigitSum2⟩ := decay_three_bounds hT
  exact le_mono_error2 (ModulusTransfer3.le_changeModulus2 θ h hLiftComparison h0 h1
    (WraparoundCounting.card_wraparound_pairs_le_swap (q := q) hT hσ hQOneScale hqOnePrimeScaleLeqOne)) (by linarith)

theorem le_thresholdLift (θ : ℝ≥0) (y : StructuralData w (∀ α, ZMod (q α))) (η : StructuralData w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le liftAdd y η δ) (hLiftComparison : AsympMonotone y S Λ e) (hT : isAdmissible2 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (hQOneScale : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (hqOnePrimeScaleLeqOne : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le pairShift (thresholdLift θ q' y) (thresholdLift θ q₁' η) (δ + e + Λ * hKBound6 ((sc.T ^ 9)⁻¹) S + lowDigitSum sc 3) := by
  obtain ⟨h0, h1, hLowDigitSum2⟩ := decay_three_bounds hT
  exact le_mono_error2 (ModulusTransfer3.le_thresholdLift2 θ h hLiftComparison h0 h1
    (WraparoundCounting.card_wraparound_pairs_le_swap (q := q) hT hσ hQOneScale hqOnePrimeScaleLeqOne)) (by linarith)

theorem thresholdLift_reweight_approx {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ₀ : (sc.T)⁻¹ ≤ θ) (hθ : θ ≤ 1) (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, CellStableFamily w sc (q α) (a α)) (ζ' : ∀ α, CellStableFamily w sc (q' α) (a α)) (hζ : ∀ α, CellApproximationBounds (ζ α))
    (hζ' : ∀ α, CellApproximationBounds (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.VanishingWeights sc (Q α) (a α)) :
    ControlledApprox (thresholdLift θ q' (reweight θ id (StructuralData.stack fun α => (ζ α).toStructuralData)))
      (StructuralData.box (StructuralData.scaledPartitionFamily θ) (StructuralData.stack fun α => (ζ' α).toStructuralData)) (lowDigitSum sc 3 * √(Fintype.card σ)) :=
  ThresholdLiftApprox.thresholdLift_reweight_approx hθ₀ hθ hT hσ ζ ζ' hζ hζ' hq hQ hLogQBound4 _J

end ZetaTheory.PrimePowerApproximation
