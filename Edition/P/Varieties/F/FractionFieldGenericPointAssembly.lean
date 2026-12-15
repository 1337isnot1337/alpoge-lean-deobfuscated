/- Reading edition
Combines the foundations, base change of generic points and existence of generic points to
produce a generic point in a fraction field for homogeneous polynomial systems.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.S.SplitIdealSpreadingOut

set_option autoImplicit false
namespace ProjectiveVarieties2.B
theorem fraction_field_generic_point : ImportedFoundations → GenericPointBaseChange → GenericPointExistence → FractionFieldGenericPoint := by
  intro o auxInput pb N n d A E J _ _ _ _ _ _ _ G hG
  have : CharZero E := charZero_of_injective_algebraMap (IsFractionRing.injective A E)
  obtain ⟨u, u0, hu⟩ := o.hGluingAux N n d 0 0 A E J G hG
  by_cases c : IsSmoothCanonical n d 0 0 (quarterMin (algebraMap A E) G) → (hom_isSaturated (gen (quarterMin (algebraMap E (AlgebraicClosure E)) (quarterMin (algebraMap A E) G)))).IsPrime
  · exact ⟨u, u0, fun L _ φ p _ g => ⟨hu L φ p g.1, pb N n d E J _ (hu L φ p g.1) (c (hu L φ p g.1))⟩⟩
  obtain ⟨f, hfSpec⟩ := Classical.not_imp.1 c
  obtain ⟨f1, f2, -⟩ := ((o.gen N E J _).2.2.2 _ (algebraMap E (AlgebraicClosure E))).2.2.2 n d 0 0 f
  obtain ⟨v, v0, hvSpec⟩ := ValuationExistence.holdsGenerically_reducible (ValuationExistence.split_of_not_prime ((o.gen N _ J _).2.1 (fun _ => d) f1).2.1
    (fun q h => o.radical N _ _ J _ f2 q _ (RingHom.id _) h) hfSpec)
  refine ⟨v, v0, fun L _ φ p _ g => ?_⟩
  obtain ⟨g1, R, _, _, x, g2, -, hG2, -⟩ := g
  obtain ⟨⟨R', _, _, j, l⟩, k⟩ := (auxInput N d L R J _ x g1.1 g2).2.2.2 _ (algebraMap L (AlgebraicClosure L))
  exact (ValuationExistence.not_reducible_of_generic_point (k R' j hG2 l).1.1.2 (hvSpec L φ p)).elim
end ProjectiveVarieties2.B
