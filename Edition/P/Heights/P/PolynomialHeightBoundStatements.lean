/- Reading edition
Defines four height bound propositions at the bound `(2 * finrank ℚ K) ^ ack 32 A.dim`:
a Lang–Silverman form, a small-generators form, a degree balance form, and regulator
bounds. Warning: `canonicalHeight8` is the canonical height field of the embedding
data, the suffix carries no meaning; `HeightGapAndSubgroupCount` also contains a counting bound
for points of bounded height in a subgroup.
-/

import P.Heights.A.AbelianVarietyHeightBoundStatements
set_option autoImplicit false

namespace CanonicalHeights2.Poly
open Module ArithmeticCore.AbelianHeights2

def UniformEmbeddingBound (T : ∀ {K : Ground2} [NumberField K] {A : AbelianVariety2 K} {m : ℕ}, ImportedEmbedding A m → ℕ → Prop) : Prop :=
  ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (m : ℕ) (c : ImportedEmbedding A m), T c ((2 * finrank ℚ K) ^ ack 32 A.dim)

def ImportedLangSilverman : Prop := UniformEmbeddingBound fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, IsContentGenerator {P} → ImportedBelow A (B * c.canonicalHeight8 P)

def heightBound_of_small_generators : Prop := UniformEmbeddingBound fun {_ _ A _} c B => A.dim ≠ 0 → ∀ t, IsContentGenerator {P | c.canonicalHeight8 P ≤ t} → ImportedBelow A (B * t)

def HeightGapAndSubgroupCount : Prop := UniformEmbeddingBound fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.canonicalHeight8 P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (RationalPoints A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.canonicalHeight8 P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)

def regulatorBounds : Prop := UniformEmbeddingBound fun {_ _ A _} c B => ∀ (r : ℕ) (P : Fin r → RationalPoints A), LinearIndependent ℤ P →
  1 ≤ (B * r) ^ r * c.reg2 P ∧ (A.dim ≠ 0 → IsContentGenerator (Set.range P) → ImportedBelow A ((B * r) ^ r * c.reg2 P))

end CanonicalHeights2.Poly
