/- Reading edition
Shows that a monotone property of number field points holding generically with some
constant holds uniformly over all number fields with one constant, using Noetherian
specialization covers.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Hypersurfaces.F.FiniteNoetherianSpecializationCovers

set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties2

theorem generic_to_uniform_constant : GenericToUniformConstant := by
  intro ι _ Q mono h
  obtain ⟨S, s1, s2, hSProp⟩ := SmoothHypersurfaces2.NoetherianSpecializationCovers.exists_finite_specialization_cover (Φ := fun P u => ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (y : ι → F),
    (∀ R ∈ P, aeval y R = 0) → aeval y u ≠ 0 → Q c F y) fun K _ _ x t => (h K x t).imp fun u ⟨c, a, b⟩ => ⟨a, c, b⟩
  choose! c hc using s2
  obtain ⟨c', b⟩ := (s1.image c).bddAbove
  refine ⟨c', fun F _ _ y => ?_⟩
  obtain ⟨q, m, a, a'⟩ := hSProp F y
  exact mono _ _ (b ⟨q, m, rfl⟩) F y (hc q m F y a a')

end ProjectiveVarieties2
