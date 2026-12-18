/- Reading edition
Specifies that for k ≤ a², fixed 2·4ᵃ shifts on BinaryVector k and m, C route any
finite map in m steps so 4ᵃ∑(edge total)² and each 2ᵏ(final)² ≤ 1000∑(initial)² + C.
-/

module
public import Q.AdditionalResults.F.FiniteSubsetRanking

@[expose] public section

namespace Wiring2
open Finset TensorRestrictions FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section
variable [Val]

def ExistsBoundedCongestionRouting : Prop := ∀ a k, k ≤ a * a → ∃ (g : Fin (2 * 4 ^ a) → BinaryVector k) (m C : ℕ),
  ∀ (J : Type) [Fintype J] (loc : J → BinaryVector k), ∃ (pos : ℕ → J → BinaryVector k) (mv : ℕ → J → Option (Fin (2 * 4 ^ a))),
    pos 0 = loc ∧ (∀ i j, pos (i + 1) j = pos i j + (mv i j).elim 0 g) ∧
    4 ^ a * ∑ u, ∑ p, (∑ i : Fin m, #{j | pos i j = u ∧ mv i j = some p}) ^ 2 ≤
      1000 * ∑ u, #{j | loc j = u} ^ 2 + C ∧
    ∀ v, 2 ^ k * #{j | pos m j = v} ^ 2 ≤ 1000 * ∑ u, #{j | loc j = u} ^ 2 + C

end
end Wiring2
