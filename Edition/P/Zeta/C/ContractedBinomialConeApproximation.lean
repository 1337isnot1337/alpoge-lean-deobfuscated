/- Reading edition
Combines profile, cardinality, and modulus bounds to approximate a binomial cone point by
a contracted residue cone sum within 1/(2S).
-/

module

public import P.Zeta.J.JoinedDigitBinomialTransform
public import P.Zeta.B.BinomialLiftCorrectionBounds
public import P.Zeta.S.SingleStageBinomialContraction
public import P.Zeta.B.BinomialFrameComparison

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.BinomialDigitTransfer

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_contracted_binomial_cone_le {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0)
    (hA : HasUniformProfileBounds ω S n fun _ (ν : κ × Fin (r + 1) × w.D) => A ν.1 ν.2.1)
    (hcard : (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (hQMul2 : q₃ = q₂ * m) (hEventually17 : PrimePowersSmallRelativeToModulus ω S n q₂)
    (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m) (hQSpec9 : SizeParams ω S n fun _ : κ × Fin (r + 1) × w.D => q₃)
    (v : ℤ) (hWitness : 1 ≤ v ∧ v ≤ 3) (Z : κ × Fin (r + 1) → SampleDomain → ResidueVector w.D q₂)
    (U : κ × Fin (r + 1) → SampleDomain → ResidueVector w.D m) (hZU : Uniform2 (pair2 (fun o ν => Z ν o) fun o ν => U ν o))
    (expansion7 : SignedDigitExpansion) (hIsExpansion : expansion7.Is fun o ν => U ν o) (hoff : expansion7.isLocalOffBlock fun o ν => Z ν o) (ϱ : ℝ≥0)
    (hToNNRealLe : (ϱ : ℝ) ≤ S) (hGammaLe10 : ∀ P ∈ ω.S, ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ E' : κ × Fin (r + 1) × w.D → SampleDomain → ZMod ((P : ℕ) ^ n),
      ZeroEstimates.Bounds5 (tau2 S) E' (fun ν => AuxiliaryTheory.PrimeCoordinates.lift2 (joinedBinomialCoordinates w q₂ m q₃ v Z U ν)) ∧
      ∀ E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
        w.conjugatesNearResidues P n (tau2 S) E (fun ν => w.galoisIntegerLift 1 (Z ν)) →
        dist (ZetaTheory.GridApproximation.addScaledSignedDigits (w.A.res P) expansion7 ϱ (w.toBase5.coneSum2 P n (fun ν => A ν.1 ν.2.1) E'))
          (binomialConePoint w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ 1 / (2 * S) := by
  classical
  obtain ⟨hSt, hMiddleCondition, hLastCondition⟩ := hA
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  obtain ⟨F₀, Q, ψ, hConstructionSpec, hX, hH⟩ := Bounds5.binomial_lift_correction_estimate hreg hQMul2 hEventually17 hm hQSpec9 v hWitness Z U hZU hP
  refine ⟨_, hH, fun E hE => ?_⟩
  have h1 := SingleStageContraction.single_stage_binomial_dist_le hreg hQMul2 hMiddleCondition hEventually17 hQSpec9 v Z U hZU expansion7 hIsExpansion hoff hP F₀ Q hConstructionSpec hX A
    (hSt P hP).1 ϱ hToNNRealLe (hGammaLe10 P hP) ψ
  have h2 := WeightSystem.dist_frame_binomial_cone_le hreg hcard hEventually17 hP (hLastCondition P hP) Z F₀ Q U hConstructionSpec hX v A (hSt P hP).1 ϱ hToNNRealLe
    (hGammaLe10 P hP) E hE
  have hS0 : (0 : ℝ) < S := by linarith
  have hSNegFiveEqInv : S ^ (-5 : ℝ) = (S ^ 5)⁻¹ := by rw [Real.rpow_neg hS0.le]; norm_cast
  have hSNegThirteenEqInv : S ^ (-13 : ℝ) = (S ^ 13)⁻¹ := by rw [Real.rpow_neg hS0.le]; norm_cast
  have h4 : (14 : ℝ) ≤ S ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 4]
  have hInvThirteenLeFive : (S ^ 13)⁻¹ ≤ (S ^ 5)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hfin : 7 * (S ^ 5)⁻¹ ≤ 1 / (2 * S) := by
    rw [show S ^ 5 = S * S ^ 4 by ring, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 hS0.le]
  refine le_trans (dist_triangle _ _ _) (le_trans (add_le_add h1 h2) ?_)
  rw [hSNegFiveEqInv, hSNegThirteenEqInv]
  linarith

end ZetaTheory.GridApproximation.BinomialDigitTransfer
