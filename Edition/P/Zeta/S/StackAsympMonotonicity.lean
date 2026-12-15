/- Reading edition
Proves that stacking N graded families that each satisfy asymptotic monotonicity with
parameters S, Λ, and e yields a stacked family with parameters S, N * Λ, and N * e.
-/

module
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.A.ApproximantComparisonAcrossPrimes
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.WideScaleTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem asymp_monotone_stack {N : ℕ} {Γ : Type} [Fintype Γ] {F : Fin N → StructuralData w Γ} {S Λ e : ℝ}
    (h : ∀ l, AsympMonotone (F l) S Λ e) : AsympMonotone (StructuralData.stack F) S (N * Λ) (N * e) := by
  intro X X' hX hX' τ hTauNonneg hτ1 hpr
  have hXCoordNondegenerate : ∀ l, Uniform2 fun o => X o l := fun l =>
    ((nondegenerate_family_iff (E := fun l o => X o l)).mp hX).1 l
  have hXPrimeCoordNondegenerate : ∀ l, Uniform2 fun o => X' o l := fun l =>
    ((nondegenerate_family_iff (E := fun l o => X' o l)).mp hX').1 l
  have hCoordMismatchLeTau : ∀ l, prob (fun o => X o l ≠ X' o l) ≤ τ := fun l =>
    le_trans (measureReal_mono fun o (ho : X o l ≠ X' o l) (hc : X o = X' o) => ho (congrFun hc l)) hpr
  have hl : ∀ l, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l) ≤ e + Λ * hKBound6 τ S :=
    fun l => h l _ _ (hXCoordNondegenerate l) (hXPrimeCoordNondegenerate l) τ hTauNonneg hτ1 (hCoordMismatchLeTau l)
  show dist (StructuralData.lowerProfile F X) (StructuralData.lowerProfile F X') ≤ N * e + N * Λ * hKBound6 τ S
  unfold StructuralData.lowerProfile
  refine (ApproximantComparison.dist_finset_box_sum_le4 _ _ _).trans ?_
  calc ∑ l ∈ Finset.univ, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l)
      ≤ ∑ _l : Fin N, (e + Λ * hKBound6 τ S) := Finset.sum_le_sum fun l _ => hl l
    _ = N * e + N * Λ * hKBound6 τ S := by simp; ring

end ZetaTheory.SieveParams.WideScaleTransfer
