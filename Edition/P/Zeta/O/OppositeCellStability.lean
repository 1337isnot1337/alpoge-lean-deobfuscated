/- Reading edition
Shows opposite-cell families are stable under changing moduli and are controlled by
sheared approximant families, with error involving the square root of the index set size.
-/

module
public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.C.CellStableGradedFamily
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.L.LevelInductionHypotheses
public import P.Zeta.S.ShearedFamilyNumericBound
public import P.Zeta.O.OppositeCellNormMatchesEnergy
public import P.Zeta.O.OppositeCellGramLowerBound
public import P.Zeta.O.OppositeCellProjectionFormula
public import P.Zeta.O.OppositeCellModulusIndependence
public import P.Zeta.O.OppositeCellControlledApproximation
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility

theorem oppositeCell_stable_under_modulus_change (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      (∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
        dist ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)) ⊞₂
            partitionValue w.A.toEquivariantModel B')
          ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z ⊞₂ partitionValue w.A.toEquivariantModel B') ≤ (sc.T ^ c₁)⁻¹) ∧
      (∀ Z : SampleDomain → Box N, Uniform2 Z →
        |norm2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) ^ 2 - totalSelfEnergy sc.n st| ≤ (sc.T ^ c₁)⁻¹) ∧
      (∀ Z : SampleDomain → Box N, Uniform2 Z → ∀ B : SignedDigitExpansion, B.Is Z → norm2 (B.top w.A.toEquivariantModel) ^ 2 ≤ sc.T ^ 2 →
        -(∑ α, totalWeight5 sc.n (st α)) - (sc.T ^ c₁)⁻¹ ≤
          pairing2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) (B.neg2 w.A.toEquivariantModel)) ∧
      (∀ Z : SampleDomain → Box N, Uniform2 Z →
        w.PathApproximation ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) (sc.G ^ 5) (sc.G ^ 5) (sc.T ^ c₁)⁻¹) ∧
      (∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], LevelInductionData c sc g e st m l L q₀ N Q' H →
        ∀ J' : ∀ α, w.VanishingWeights sc (Q' α) (st α),
          TransferCertificate.ControlledApprox (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N)
            (gradedComponent e (fun α => (J' α).toRationalApproximantFamily.toStructuralData) u N) (sc.T ^ c₁)⁻¹) := by
  obtain ⟨c1, h1⟩ := ShearedCellApprox.opposite_cell_gram_lower hS c₁
  obtain ⟨c2, h2⟩ := ShearedCellApprox.opposite_cell_norm_sq_near_energy hS c₁
  obtain ⟨cThree, h3⟩ := ShearedCellApprox.opposite_cell_gram_lower_bound hS c₁
  obtain ⟨cFour, h4⟩ := ShearedCellApprox.opposite_cell_path_approx hS c₁
  obtain ⟨cFive, h5⟩ := ShearedCellApprox.opposite_cell_indep_of_modulus hS c₁
  refine ⟨max c1 (max c2 (max cThree (max cFour cFive))), ?_⟩
  intro c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu
  exact ⟨h1 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h2 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h3 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h4 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu,
    h5 c (by omega) w sc g hR hG e st m l L q₀ N Q H hC J u hu⟩

theorem LevelInductionData.mono {c c' : ℕ} (hcc : c ≤ c') {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hR : ScaleConditions2 c' sc g)
    {Pl Rest σ : Type} [Fintype σ] {e : PairDecomposition Pl Rest σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    {H : ℝ} (h : LevelInductionData c' sc g e st m l L q₀ N Q H) : LevelInductionData c sc g e st m l L q₀ N Q H := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hOneLeBeta3 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT5) hR.2.2.2.1
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hTPowLe : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hOneLeT5 hcc
  have hBetaTPowMono : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hOneLeBetaT hcc
  have hH : 0 ≤ H := le_trans zero_le_one h.one_le_height_of_totalRadius_pos
  refine { h with
    alphaSizeBound := fun α => le_trans (mul_le_mul_of_nonneg_left hTPowLe (by positivity)) (h.alphaSizeBound α)
    alphaProductBound := fun α => le_trans (mul_le_mul_of_nonneg_left hTPowLe (Nat.cast_nonneg _)) (h.alphaProductBound α)
    alphaBound2 := fun α => ?_
    piBound := fun π => le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBetaTPowMono hH) zero_le_one) (Nat.cast_nonneg _)) (h.piBound π) }
  rcases le_total 0 (sc.Y ^ sc.n) with hY | hY
  · exact le_trans (mul_le_mul_of_nonneg_left hBetaTPowMono hY) (h.alphaBound2 α)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY (pow_nonneg (le_trans zero_le_one hOneLeBetaT) _))
      (Nat.cast_nonneg _)

theorem oppositeCell_controlled_by_shear (hS : BandApproximantExists) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (ζ : ∀ α, CellStableFamily w sc (N α) (st α)) (denominator3 : ℝ), 2 ≤ denominator3 →
      scaleGap e N (|u| * denominator3) 1 →
      TransferCertificate.ControlledApprox (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N) (shearedFamily e (fun α => (ζ α).toStructuralData) u)
        (√(Fintype.card σ) * (5 * √(10 * Real.log denominator3 / denominator3) + 10 / sc.T)) := by
  obtain ⟨c₀, h₀⟩ := ShearedCellApprox.opposite_cell_controlled_approx hS
  refine ⟨c₀, ?_⟩
  intro c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hOneLeBeta3 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT5) hR.2.2.2.1
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  exact h₀ w sc g (ScaleConditions2.mono hc hR) ((pow_le_pow_right₀ hOneLeBetaT hc).trans hG) e st m l L q₀ N Q H
    (hC.mono hc hR)

end ZetaTheory.IsAdmissibleZeta
