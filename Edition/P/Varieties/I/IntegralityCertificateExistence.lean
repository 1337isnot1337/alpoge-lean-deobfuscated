/- Reading edition
Shows from the imported foundations, using the main reduction for point morphisms, that
integrality certificate data exist for every choice of dimension, codimension, degree and
index type.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.U.UniversalCoefficientForms

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties2.B

theorem integrality_certificates_exist : ImportedFoundations → IntegralityCertificatesExist := fun o N c d J _ => by
  obtain ⟨T, a, B, e, b, h⟩ := UniversalFamily.exists_finite_minor_bound o.toDirectionsIncluded.toFormLaws N c d J
  have v : ∀ {A : Type} [CommRing A] (G : J → Poly2 N A) (w : UniversalFamily.U J N d), coeffEval2 G (rename (fun u => (u.1, u.2.1)) w) = UniversalFamily.toFamily2 d G w := fun G w => eval₂_rename _ _ _ _
  refine ⟨⟨T.card, fun l => rename (fun u => (u.1, u.2.1)) (T.equivFin.symm l).1, fun L _ O G g => (a L O G g).trans (and_congr_right' ?_), B, e, b, fun l G R g r u x m n => ?_⟩⟩
  · simp only [v]
    exact T.equivFin.symm.surjective.exists
  rw [v]
  exact h _ G R g r u x m n

end ProjectiveVarieties2.B
