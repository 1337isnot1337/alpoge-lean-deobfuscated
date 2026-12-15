/- Reading edition
Defines a graded family on residues modulo q whose outputs stay within 1/T after adding
any vanishing-weight lift at a larger modulus, for jointly nondegenerate inputs.
-/

module

public import P.Zeta.G.GradedFamilyConstructions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable (w : ZeroEstimates.Setup2)

structure CellStableFamily (sc : InfiniteDepthScaling) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends StructuralData w (ZMod q) where
  cell : ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 → ∀ J : w.VanishingWeights sc Q a,
    ∀ (B : SampleDomain → ZMod Q) (X : SampleDomain → ZMod q), Uniform2 (fun o => (B o, X o)) →
      dist (J.Y (shift2 B (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B) (Y X ⊞₂ partitionValue w.A.toEquivariantModel B) ≤ 1 / sc.T

end ZetaTheory
