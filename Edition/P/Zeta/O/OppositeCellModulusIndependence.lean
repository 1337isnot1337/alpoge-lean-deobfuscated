/- Reading edition
Shows that opposite cells built from two admissible moduli Q and Q′ with the same
remaining data approximate each other in the controlled sense up to error T^(−c1).
-/

module

public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.C.CellStableGradedFamily
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.L.LevelInductionHypotheses
public import P.Zeta.R.RefinedScaleExistence
public import P.Zeta.S.ScaleChangeControl
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearedCellApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem opposite_cell_indep_of_modulus (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], LevelInductionData c sc g e st m l L q₀ N Q' H →
        ∀ J' : ∀ α, w.VanishingWeights sc (Q' α) (st α),
          TransferCertificate.ControlledApprox (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N)
            (gradedComponent e (fun α => (J' α).toRationalApproximantFamily.toStructuralData) u N) (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cN, hN⟩ := oppositeCell_scale_change_controlled hS c₁
  obtain ⟨auxiliaryOffset, hC⟩ := exists_refined_scale hS (cN + 1) (by omega)
  refine ⟨max cN auxiliaryOffset, fun c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hLevelSet J u hu Q' _ hQPrime J' => ?_⟩
  obtain ⟨sc₂, Q₂, hQ₂, J₂, hω, hn, hlo, hY, hT, he, hG₂, hτ, hR₂, hExp, hLogLt, hGapLe⟩ :=
    hC c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H hLevelSet
  have hR₂' : ScaleConditions2 cN sc₂ g := ZeroEstimates.ScaleConditions2.mono (by omega) hR₂
  have hle : ∀ (P : σ → ℕ) [∀ α, NeZero (P α)], LevelInductionData c sc g e st m l L q₀ N P H →
      ∀ α, (P α : ℝ) * sc.T ^ c ≤ Q₂ α := by
    intro P _ hP α
    have hpos : (0 : ℝ) < P α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (P α))
    have hPLeExp : (P α : ℝ) ≤ Real.exp (sc.T / 100) := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (hP.hLogQLe6 α)
    have hTPowNonneg : (0 : ℝ) ≤ sc.T ^ c := pow_nonneg (by linarith [sc.hundred_le_T]) c
    exact (mul_le_mul_of_nonneg_right hPLeExp hTPowNonneg).trans (hExp α)
  have h1 := hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hLevelSet J u hu sc₂ Q₂ J₂
    hω hn hlo hY hT he hG₂ hτ hR₂' (hle Q hLevelSet) hLogLt hGapLe
  have h2 := hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q' H hQPrime J' u hu sc₂ Q₂ J₂
    hω hn hlo hY hT he hG₂ hτ hR₂' (hle Q' hQPrime) hLogLt hGapLe
  intro X hX
  calc dist _ _ ≤ dist ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y X)
          ((gradedComponent e (fun α => (J₂ α).toRationalApproximantFamily.toStructuralData) u N).Y X) +
        dist ((gradedComponent e (fun α => (J' α).toRationalApproximantFamily.toStructuralData) u N).Y X)
          ((gradedComponent e (fun α => (J₂ α).toRationalApproximantFamily.toStructuralData) u N).Y X) := dist_triangle_right _ _ _
    _ ≤ (sc.T ^ c₁)⁻¹ / 2 + (sc.T ^ c₁)⁻¹ / 2 := add_le_add (h1 X hX) (h2 X hX)
    _ = (sc.T ^ c₁)⁻¹ := by ring

end ZetaTheory.IsAdmissibleZeta.ShearedCellApprox
