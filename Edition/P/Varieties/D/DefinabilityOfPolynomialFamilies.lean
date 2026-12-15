/- Reading edition
Shows the definability toolkit implies that generated subfields and polynomial families
with bounded total degree are uniformly definable over parameter families.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.F.FormulaClosureForPolynomialFamilies

set_option autoImplicit false
namespace ProjectiveVarieties2.E
open Complexes.IndexedDefinability Weighted3

theorem polynomial_definability_holds : DefinabilityToolkit → CoefficientLaws := fun o =>
  ⟨fun _ _ _ _ t => ⟨fun _ h => local_expansion_insert_zero_range o.toGaloisBasis t h, fun _ _ _ hDataZ h hb =>
      ⟨isFormula_coeff_mem o.toGaloisBasis t hDataZ h, isFormula_and2 o.toGaloisBasis (isFormula_totalDegree_le o.toGaloisBasis t h hb) (isFormula_coeff_mem o.toGaloisBasis t hDataZ h), hom o.toGaloisBasis t h hb, isFormula_eq_zero2 o.toGaloisBasis t h⟩⟩,
    fun _ _ _ _ t _ _ hN hH _ _ _ hDataZ hb hf => isFormula_bounded_representation o.toGaloisBasis (sort_fin2 o.toGaloisBasis hN) t hb hH hDataZ hf,
    fun _ _ _ _ t _ _ _ hN hb h => isFormula_exists_bounded_family o.toGaloisBasis (sort_fin2 o.toGaloisBasis hN) t hb h⟩

end ProjectiveVarieties2.E
