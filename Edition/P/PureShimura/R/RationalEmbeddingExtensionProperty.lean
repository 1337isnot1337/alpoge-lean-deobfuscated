/- Reading edition
Defines a property producing an integral Lie embedding into a larger algebra whose
commutant spans everything and preserves full weight data, and shows it implies residue
power lifting.
-/

import P.PureShimura.T.TopLevelFrameAndLiftSpecifications

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Top
open Matrix Lie

def rationalEmbeddingExtension : Prop := ∀ m (L' : LieLattice2 m), ∀ J' ∈ periodPoints2 L', ∀ E' r A (P' : RationalSlTwoFrame L' J' E' (r := r) A ⊤) E, IsSpecialPoint E' → IsSpecialPoint E → E' ≤ E →
  ∃ (n : ℕ) (L : LieLattice2 n) (φ : Matrix (Fin n) (Fin m) ℤ), CoordinateRankEmbedding L L' φ ∧ graphPoint φ *ᵥ J' ∈ periodPoints2 L ∧
    (⊤ ≤ Submodule.span ℚ {v | ∃ (ω : SquareMatrix n ℚ) (x : Vec2 m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
      v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
    ∃ P : RationalSlTwoFrame L (graphPoint φ *ᵥ J') E A ⊤, P.IsGaloisCompatible2 ∧ P.μ = P'.μ
theorem residuePowerLifting (h : rationalEmbeddingExtension) : ResiduePowerLifting := fun m L' J' a E' r A P' E b c d =>
  let ⟨n, L, φ, x, y, _, z⟩ := h m L' J' a E' r A P' E b c d
  ⟨n, L, φ, x, y, z⟩
end PureShimura2.Top
