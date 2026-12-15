/- Reading edition
Shows that if every ideal of a family is birational to one of finitely many ideals, then
representatives can be chosen inside the family without increasing the number of classes.
-/

import P.Varieties.H.HeightIngredientInterfaces
import P.Varieties.P.ProjectiveCoordinateNormalization
import P.Varieties.F.FunctionFieldTransportUnderIsomorphism

noncomputable section

open MvPolynomial SmoothHypersurfaces2 ProjectiveVarieties2.BirationalCase2 ProjectiveVarieties2.FieldCase2 ProjectiveVarieties2.GeneralTypeCase2 DerivationHeights.Frame2.J

namespace ProjectiveVarieties2.G

theorem exists_representatives_in_family : GeometricInputs → BirationalRepresentativeSelection := by
  intro _ N K _ 𝓘 T h
  classical
  have ex : ∀ J : Ideal (Poly2 N K), ∃ J', (∃ I ∈ 𝓘, Birational2 K I J) → J' ∈ 𝓘 ∧ Birational2 K J' J := fun J => by
    by_cases q : ∃ I ∈ 𝓘, Birational2 K I J
    · exact q.imp fun _ k _ => k
    · exact ⟨J, fun k => (q k).elim⟩
  choose c hc using ex
  refine ⟨T.image c, Finset.card_image_le, fun I m => ?_⟩
  obtain ⟨J, t, b⟩ := h I m
  obtain ⟨k, R₂, _, _, y, y', g, g'⟩ := hc J ⟨I, m, b⟩
  obtain ⟨R, _, _, x, x', f, f'⟩ := b
  obtain ⟨φ⟩ := B.NumberFieldPoints.nonempty_algEquiv_of_isFunctionField f' g'
  rw [FunctionFieldTransport.map_algebraMap_self_eq] at f g
  exact ⟨c J, Finset.mem_image_of_mem c t, k, R₂, _, _, _, y, FunctionFieldTransport.isFunctionField_algEquiv φ f, g⟩

end ProjectiveVarieties2.G
