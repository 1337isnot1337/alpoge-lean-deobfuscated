/- Reading edition
Defines a height functional combining archimedean and p-adic sizes of normalized
determinants, and states that a frame height bound is equivalent to bounding this
functional over all index choices.
-/

module
public import P.AdditionalResults.P.PublicDependencyExport
public import Mathlib.NumberTheory.Padics.PadicNorm

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.Frames2
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds

variable {Z σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

open Classical in
def determinantHeightFunctional (z : Z → ℚ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (I : σ → σ ⊕ ν) (b : Nat.Primes → σ → σ ⊕ ν) : ℝ :=
  Real.log |((tangentLogMinor x v I : ℚ) : ℝ)| +
    ∑ᶠ q : Nat.Primes, (Real.log ((padicNorm q (tangentLogMinor x v (b q)) : ℚ) : ℝ) -
      if (∀ j, z j ≠ 0 → padicNorm q (z j) = 1) ∧ ∃ s, padicNorm q (x (b q s)) ≠ 1 then Real.log (q : ℕ) else 0)

def frameHeightCharacterization : Prop := ∀ (Z σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (z : Z → ℚ)
  (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (E : ℝ), CorrectedPlaceLogSumBound z x v E ↔
    ∀ (I : σ → σ ⊕ ν) (b : Nat.Primes → σ → σ ⊕ ν), tangentLogMinor x v I ≠ 0 → (∀ q, tangentLogMinor x v (b q) ≠ 0) →
      determinantHeightFunctional z x v I b ≤ E

end ArithmeticCore.IntegralPointCounting2.Frames2
