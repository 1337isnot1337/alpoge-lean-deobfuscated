/- Reading edition
Shows that the stack of approximants over σ satisfies the asymptotic monotonicity property
at scale S. The constants are 2 and 2L1√|σ|, provided the total log modulus is at most S.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.S.StackedLiftsApproximateApproximants

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem asympMonotone_stack_approximants {qs Qs : σ → ℕ} [∀ α, NeZero (qs α)] [∀ α, NeZero (Qs α)]
    {as : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (qs α : ℝ) * sc.T ^ 10 ≤ Qs α) (hLogQBound4 : ∀ α, Real.log (Qs α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (_J : ∀ α, w.VanishingWeights sc (Qs α) (as α)) {ζ : ∀ α, CellStableFamily w sc (qs α) (as α)} (hζ : ∀ α, CellApproximationBounds (ζ α))
    {S : ℝ} (hS : ∑ α, Real.log (Qs α) ≤ S) :
    AsympMonotone (StructuralData.stack fun α => (ζ α).toStructuralData) S 2 (2 * lowDigitSum sc 1 * √(Fintype.card σ)) := by
  have hR := restrict_stack_approx (w := w) (sc := sc) hQ hLogQBound4 hT hσ _J hζ
  have hM : AsympMonotone (restrict2 1 qs (StructuralData.stack fun α => (_J α).toRationalApproximantFamily.toStructuralData)) S 2 0 := by
    have h := asympMonotone_restrict (q' := qs) (1 : ℝ≥0) (StructuralData.stack fun α => (_J α).toRationalApproximantFamily.toStructuralData) (S := S)
      (by
        rw [Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Qs α))]
        exact hS)
    have h2 : (2 : ℝ) * ((1 : ℝ≥0) : ℝ) = 2 := by norm_num
    rwa [h2] at h
  intro X X' hX hX' τ hTauCondition hτ1 hpr
  have h1 := hR X hX
  have h2 := hR X' hX'
  have h3 := hM X X' hX hX' τ hTauCondition hτ1 hpr
  have t := dist_triangle4 ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X)
    ((restrict2 1 qs (StructuralData.stack fun α => (_J α).toRationalApproximantFamily.toStructuralData)).Y X)
    ((restrict2 1 qs (StructuralData.stack fun α => (_J α).toRationalApproximantFamily.toStructuralData)).Y X')
    ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X')
  rw [dist_comm] at h1
  linarith

end ZetaTheory.PrimePowerApproximation
