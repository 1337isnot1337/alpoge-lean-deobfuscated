/- Reading edition
States that adding two weight families and combining their projective filtrations
preserves the interpolation witness conditions at distinct residue points.
-/

import P.NumberFields.R.RowInterpolationReductionStatements

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

def SaturatedFiltrationAdditivity : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ)
    (ξ : WittFrameCombination W n) (κ : ℝ) (ζ : PrimePowerCombination W n),
  WittFrameCombinationLaws ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
      [Fintype B]
    (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ)
    (s : ResidueClosureWittVectors p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : LocalModels.ProjectiveFiltration (LocalModels.FrobeniusData.iterateFrobenius2 (PrimeCoordinates.PrimeFieldClosure p) p) W.M),
    Uniform2 (fun ω α => Z α ω) → IsFrame2 w → Function.Injective (Sum.elim top bot) →
    Function.Injective (fun v => (N v : ZMod p)) →
    SaturatedRowWitness ξ κ Z w top bot N s a b₁ c₁ → SaturatedRowWitness ξ κ Z w top bot N s a b₂ c₂ →
    SaturatedRowWitness ξ κ Z w top bot N s a (b₁ + b₂) (c₁ ⊞₂ c₂)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
