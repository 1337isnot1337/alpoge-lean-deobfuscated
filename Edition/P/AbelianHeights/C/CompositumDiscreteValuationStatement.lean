/- Reading edition
Defines the proposition that a valuation on a compositum over a place above a given one is
discrete with a base uniformizer and integral elements have unit denominators in the
adjoined ring.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Dual.ExistsAbovePlace

open NumberField IsDedekindDomain Neron2
open scoped NNReal

def SmoothValuationExtension : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (u : Valuation L ℝ≥0), IsSmoothPlace2 L O →
  (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) → (∀ c, u c ≤ 1 ↔ w.valuation L c ≤ 1) →
    ∃ v : Valuation K ℝ≥0, (∀ x, v x ≤ 1 ↔ x ∈ O) ∧ ∀ c, v (algebraMap L K c) = u c

def CompositumValuationDiscrete : Prop := ∀ (L K L' K' : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field L']
  [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L))
  (w' : HeightOneSpectrum (𝓞 L')) (O : Subalgebra (𝓞 L) K) (v : Valuation K' ℝ≥0),
  IsSmoothPlace2 L O → (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) →
  IsCompositum2 (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') → IsAbovePlace2 w w' →
  (∀ x : K, v (algebraMap K K' x) ≤ 1 ↔ x ∈ O) →
  (∀ c : L', v (algebraMap L' K' c) ≤ 1 ↔ w'.valuation L' c ≤ 1) →
    ∃ r : 𝓞 L', v (algebraMap L' K' (r : L')) < 1 ∧
      (∀ x : K', x ≠ 0 → ∃ n : ℤ, v x = v (algebraMap L' K' (r : L')) ^ n) ∧
      ∀ x : K', v x ≤ 1 → ∃ y ∈ Algebra.adjoin (𝓞 L') (algebraMap K K' '' O),
        ∃ t ∈ Algebra.adjoin (𝓞 L') (algebraMap K K' '' O), v t = 1 ∧ x * t = y

end ArithmeticCore.AbelianHeights2.Dual.ExistsAbovePlace
