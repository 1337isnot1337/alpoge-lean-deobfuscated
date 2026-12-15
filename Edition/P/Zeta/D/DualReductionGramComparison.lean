/- Reading edition
Combines Gram pairing estimates to compare the distinguished pair of reduced points with
the pair obtained by replacing its second point, allowing a uniform error.
-/

module
public import P.Zeta.C.CapDataComparisonPair
public import P.Zeta.P.PointGramBoundByIteratedCoordinates
public import P.Zeta.G.GramBoundForEarlierFirstCap
public import P.Zeta.G.GramBoundForEarlierSecondCap
public import P.Zeta.G.GramLowerBoundFromFinitePointEstimates
public import P.Zeta.C.CapOrderAndPairingsAtInfinity
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.ZeroEstimates.I.IteratedFrobeniusFiltrationIdentities
public import P.ZeroEstimates.P.ProjectivePairingSwapEstimate
public import P.ZeroEstimates.L.LocalPairingIncrementBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_uniform_gram_comparison : ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (c : ℕ) (σ₀ : Type) [Fintype σ₀]
    [DecidableEq σ₀] (bound12 indexType2 : Type) [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] (N : ℕ) [NeZero N]
    (AlgNumbers : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (C : Type) [Fintype C] [DecidableEq C] (cp : PermutingSymmetry w.toExt)
    (p : Place2 L) (S : ImportedHeightTransferSite w.toLocalExpansionData cp p) (Q : CapDataPair w sc g c σ₀ bound12 indexType2 N AlgNumbers C S),
    pairing2 (S.reduce2 (Q.xs Q.D.c₀)) (S.reduce2 (Q.us Q.D.c₀)) ≤
      pairing2 (S.reduce2 (Q.xs Q.D.c₀)) (S.reduce2 Q.u') + K * Q.coords4 ^ K * (Q.eps3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
  obtain ⟨K₁, hK₁, h₁⟩ := point_gram_le_iterated_gram_add_error (L := L)
  obtain ⟨K₂, hK₂, h₂⟩ := gram_upper_of_first_cap_before_second (L := L)
  obtain ⟨K₃, hK₃, h₃⟩ := gram_upper_of_second_cap_before_first (L := L)
  refine ⟨K₁ + K₂ + K₃, by linarith, ?_⟩
  intro w sc g c σ₀ hOneLeITwo hAlphaAddThreeLeTwoPowITwo bound12 indexType2 hOneLeSecondConstant hScaledSecondConstantLeAux hSecondCubicLeBlockSize hSecondBlockDvdTwoPowLTwo N hScaledBlockLeTwoPowLTwo AlgNumbers hSecondScaledBlockLeDOne C hOneLeGammaTwo hGammaTwoLeTwoPowITwo cp p S Q
  have hj := h₁ w sc g c σ₀ bound12 indexType2 N AlgNumbers C cp p S Q
  set e : ℝ := (Q.eps3 + sc.T⁻¹) ^ ((1 : ℝ) / 8) with he
  have hT : 0 ≤ sc.T⁻¹ := inv_nonneg.2 (by linarith [sc.hundred_le_T])
  have he0 : 0 ≤ e := Real.rpow_nonneg (by linarith [Q.hThetaZeroNonneg]) _
  have hPowLeTotalPow : ∀ k : ℝ, k ≤ K₁ + K₂ + K₃ → Q.coords4 ^ k ≤ Q.coords4 ^ (K₁ + K₂ + K₃) := fun k hk =>
    Real.rpow_le_rpow_of_exponent_le Q.hOneLeScale6 hk
  have hTotalPowNonneg : 0 ≤ Q.coords4 ^ (K₁ + K₂ + K₃) := Real.rpow_nonneg (by linarith [Q.hOneLeScale6]) _
  have hb₁ : K₁ * Q.coords4 ^ K₁ * e ≤ K₁ * Q.coords4 ^ (K₁ + K₂ + K₃) * e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPowLeTotalPow _ (by linarith)) (by linarith)) he0
  have hs : pairing2 Q.frobeniusIteratedFiltration Q.secondIteratedCoord ≤ pairing2 (S.reduce2 (Q.xs Q.D.c₀)) (S.reduce2 Q.u') + (K₂ + K₃) * Q.coords4 ^ (K₁ + K₂ + K₃) * e := by
    rcases Q.pairwise_first_rows_independent with ha | ha
    · have h := h₂ w sc g c σ₀ bound12 indexType2 N AlgNumbers C cp p S Q ha
      have hb : K₂ * Q.coords4 ^ K₂ * e ≤ K₂ * Q.coords4 ^ (K₁ + K₂ + K₃) * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPowLeTotalPow _ (by linarith)) (by linarith)) he0
      have h3 : 0 ≤ K₃ * Q.coords4 ^ (K₁ + K₂ + K₃) * e := mul_nonneg (mul_nonneg (by linarith) hTotalPowNonneg) he0
      nlinarith
    · have h := h₃ w sc g c σ₀ bound12 indexType2 N AlgNumbers C cp p S Q ha
      have hb : K₃ * Q.coords4 ^ K₃ * e ≤ K₃ * Q.coords4 ^ (K₁ + K₂ + K₃) * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPowLeTotalPow _ (by linarith)) (by linarith)) he0
      have h2 : 0 ≤ K₂ * Q.coords4 ^ (K₁ + K₂ + K₃) * e := mul_nonneg (mul_nonneg (by linarith) hTotalPowNonneg) he0
      nlinarith
  nlinarith

end ZetaTheory.SmallDigitFold
