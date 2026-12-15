/- Reading edition
States that for E6 or E7 root data, a simple subalgebra not normalized by the Cartan and
meeting certain branch matrices has a trivial submodule of dimension at least four.
-/

import P.PureShimura.L.LieLatticeHodgeSpecifications

set_option autoImplicit false
namespace PureShimura2.BinaryPolynomial2
def ExceptionalCentralizerRankBound : Prop := Lie.ForAllSystems fun {𝔤 _ _ H _} b => ∀ 𝔲 : LieSubalgebra ℂ 𝔤, Lie.Is b.A CartanMatrix.E₆ ∨ Lie.Is b.A CartanMatrix.E₇ →
  Lie.IntegralChangeOfBasis H 𝔲 → LieAlgebra.IsSimple ℂ 𝔲 → (∃ μ ∈ Lie.realizedDominantWeights b 𝔲, μ ≠ 0) → ¬ H ≤ 𝔲.normalizer →
    4 ≤ Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ 𝔲 𝔤)
end PureShimura2.BinaryPolynomial2
