/- Reading edition
Bounds the dimension of a shifted step submodule by (3∑s + 1) times the dimension of the
subobject three steps earlier, under the stated compatibility hypothesis.
-/

module
public import P.AuxiliaryBounds.V.VertexSymmetricPowerSubobjects
public import P.AuxiliaryBounds.F.FrobeniusScoreUnderIntegerMatrixMap
public import P.AuxiliaryBounds.S.StepSandwichJointDimension

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates
namespace IntegralControl
open ExpansionMatrix
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {k : ℕ}

theorem dim_shifted_le_mul_dim (hk : 1 ≤ k) (E : h.ExpansionData k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.StepSandwich E s W) (n : ℤ) :
    FiniteRankModel.size2 ((jointVertexSub E s n (2 * ∑ v, s v + 1)).blockSum
        (LocalModels.productSub fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ))) ≤
      ((3 * ∑ v, s v + 1 : ℕ) : ℝ) * FiniteRankModel.size2 (W (n - 3)) := by
  have hStepLeW : ∀ p : (Σ v, Fin (s v)),
      (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) ≤ W (n - 3) := by
    intro p
    have h1 : (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) ≤ (E.z p.1).step ((n : ℝ) * s p.1) := by
      refine (E.z p.1).anti ?_
      have hp : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.isLt
      push_cast
      linarith
    exact h1.trans ((hW.ge p.1 n).trans (hW.anti (by omega)))
  rw [FiniteRankModel.dim_sum, LocalModels.rank_sigmaTensor]
  have h1 := DimensionGrowth.dim_window_le E hW hk n
  have h2 : ∑ p : (Σ v, Fin (s v)), FiniteRankModel.size2 ((E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) ≤
      ∑ _p : (Σ v, Fin (s v)), FiniteRankModel.size2 (W (n - 3)) :=
    Finset.sum_le_sum fun p _ => FiniteRankModel.dim_mono (hStepLeW p)
  have h3 : ∑ _p : (Σ v, Fin (s v)), FiniteRankModel.size2 (W (n - 3)) = (∑ v, s v : ℕ) * FiniteRankModel.size2 (W (n - 3)) := by
    simp [Finset.sum_const, Fintype.card_sigma]
  push_cast at h1 h2 h3 ⊢
  linarith

end IntegralControl
end ZeroEstimates.Field
