/- Reading edition
Shows that a Szpiro-type inequality with given exponents implies finiteness of equivalence
classes of polynomial forms of fixed shape over a number field, by bounding coefficients
in terms of the field degree.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Hypersurfaces.F.FinitenessOfBoundedHomogeneousForms

set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties2

theorem second_companion_of_szpiro : ∀ a b, Szpiro2 a b → EquivalentFormFiniteness a b := by
  intro a b h N n d K _ _ S
  obtain ⟨c, h⟩ := h N n d (Module.finrank ℚ K)
  have hf : {f : MvPolynomial (Fin N) K | f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤
      c * (1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(NumberField.discr K : ℝ)|)}.Finite :=
    SmoothHypersurfaces2.BoundedHomogeneousForms.fin (SmoothHypersurfaces2.BoundedHomogeneousForms.finite_log_height_le _)
  refine ⟨(hf.finite_subsets.image fun G => hom_isSaturated (Ideal.span G)).toFinset, fun I hI hl hg => ?_⟩
  obtain ⟨g, G, h1, h2⟩ := h K rfl S I hI hl hg
  refine ⟨g, (Set.Finite.mem_toFinset _).2 ⟨G, h2, ?_⟩⟩
  ext f
  exact (h1 f).symm

end ProjectiveVarieties2
