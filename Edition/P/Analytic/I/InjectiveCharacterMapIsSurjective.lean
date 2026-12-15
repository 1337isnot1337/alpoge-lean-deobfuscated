/- Reading edition
Proves that an injective map from characters of a finite abelian group to characters of a
finite group of no larger order must be surjective, by cardinality.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.F.FiniteMonoidCharacterOrthogonality

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem surjective_of_injective_of_card_le {Q G : Type*} [CommGroup Q] [Finite Q] [Group G] [Finite G]
    (hab : ∀ a b : G, a * b = b * a) (θ : (G →* ℂˣ) → (Q →* ℂˣ)) (hθ : Function.Injective θ)
    (hcard : Nat.card Q ≤ Nat.card G) : Function.Surjective θ := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hab }
  have : Finite (Q →* ℂˣ) := Deduction2.RayNormReciprocity.ResidueRing.finite_complex_characters
  have hQ : Nat.card (Q →* ℂˣ) = Nat.card Q := Deduction2.RayNormReciprocity.ResidueRing.card_complex_characters
  have hG : Nat.card (G →* ℂˣ) = Nat.card G := Deduction2.RayNormReciprocity.ResidueRing.card_complex_characters
  have hle : Nat.card (G →* ℂˣ) ≤ Nat.card (Q →* ℂˣ) := Nat.card_le_card_of_injective θ hθ
  exact (hθ.bijective_of_nat_card_le (by omega)).2

end

end Deduction2.ZetaDivisibility.CoverStatement
