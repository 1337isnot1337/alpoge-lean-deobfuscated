/- Reading edition
Proves that for admissible level data and a signed digit expansion of bounded top norm,
the gram pairing of the opposite cell output is at least minus the total weight minus
T^(−c1). Warning: numbered names such as `totalWeight5`, `pairing2`, and `neg2` carry
no numeric value.
-/

module

public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.C.CellStableGradedFamily
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.L.LevelInductionHypotheses
public import P.Zeta.S.ShearedFamilyNumericBound
public import P.Zeta.G.GramLowerBoundAssembly

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearedCellApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem opposite_cell_gram_lower_bound (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : SampleDomain → Box N, Uniform2 Z → ∀ B : SignedDigitExpansion, B.Is Z → norm2 (B.top w.A.toEquivariantModel) ^ 2 ≤ sc.T ^ 2 →
        -(∑ α, totalWeight5 sc.n (st α)) - (sc.T ^ c₁)⁻¹ ≤
          pairing2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) (B.neg2 w.A.toEquivariantModel) := by
  obtain ⟨bound, hb⟩ := opposite_cell_gram_lower hS (c₁ + 2)
  refine ⟨max bound (c₁ + 6), ?_⟩
  intro c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu Z hZCond B hBCond _hB
  have hchain := GramLowerAssembly.opposite_cell_gram_lower_of_dist e st N Q J u Z hZCond B hBCond
    (fun B' hP => hb c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z hP)
    (fun B' hB' => GramLowerAssembly.entropy_add_le_T_sq hC hZCond hB')
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 < sc.e := sc.tPowInvPos
  have hcard := GramLowerAssembly.card_index_le_T hC
  set P : ℝ := sc.T ^ c₁ with hPDef
  have hP : 0 < P := by positivity
  have hPTPowLe : P * sc.T ^ 6 ≤ sc.T ^ c := by
    rw [hPDef, ← pow_add]
    exact pow_le_pow_right₀ hOneLeT (le_of_max_le_right hc)
  have hEPTPowLeOne : sc.e * (P * sc.T ^ 6) ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    calc sc.e * (P * sc.T ^ 6) ≤ sc.e * sc.T ^ c := mul_le_mul_of_nonneg_left hPTPowLe he0.le
      _ ≤ (sc.T ^ c)⁻¹ * sc.T ^ c := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hA : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (P * sc.T ^ 2) ≤ 1 := by
    have hCardMulHundredLe : (Fintype.card σ : ℝ) * 100 ≤ sc.T * sc.T := mul_le_mul hcard hT (by norm_num) hTPos.le
    have hnn : 0 ≤ sc.e * sc.T ^ 2 * (P * sc.T ^ 2) := by positivity
    calc (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (P * sc.T ^ 2)
        = ((Fintype.card σ : ℝ) * 100) * (sc.e * sc.T ^ 2 * (P * sc.T ^ 2)) := by ring
      _ ≤ (sc.T * sc.T) * (sc.e * sc.T ^ 2 * (P * sc.T ^ 2)) := mul_le_mul_of_nonneg_right hCardMulHundredLe hnn
      _ = sc.e * (P * sc.T ^ 6) := by ring
      _ ≤ 1 := hEPTPowLeOne
  have hA' : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) ≤ (2 * P)⁻¹ := by
    rw [show (2 * P)⁻¹ = 1 / (2 * P) by ring, le_div_iff₀ (by positivity)]
    have h2 : (2 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have hnn : 0 ≤ (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * P := by positivity
    calc (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (2 * P)
        = (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * P * 2 := by ring
      _ ≤ (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * P * sc.T ^ 2 := mul_le_mul_of_nonneg_left h2 hnn
      _ = (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) * (P * sc.T ^ 2) := by ring
      _ ≤ 1 := hA
  have hB' : sc.T * (sc.T ^ (c₁ + 2))⁻¹ ≤ (2 * P)⁻¹ := by
    have hTPowEqPMulTSq : sc.T ^ (c₁ + 2) = P * sc.T ^ 2 := by rw [hPDef, pow_add]
    rw [hTPowEqPMulTSq, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h3 : (2 * P)⁻¹ * (P * sc.T ^ 2) = sc.T ^ 2 / 2 := by field_simp <;> ring
    rw [h3]
    nlinarith
  have hsum : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T ^ 2) + sc.T * (sc.T ^ (c₁ + 2))⁻¹ ≤ P⁻¹ := by
    have h4 : (2 * P)⁻¹ + (2 * P)⁻¹ = P⁻¹ := by field_simp <;> ring
    linarith
  linarith

end ZetaTheory.IsAdmissibleZeta.ShearedCellApprox
