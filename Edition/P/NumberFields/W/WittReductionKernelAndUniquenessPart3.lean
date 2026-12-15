/- Reading edition
Combines exclusion of the prime from the squared reduction kernel with uniqueness of Witt
ring homomorphisms determined by their zeroth coefficients.
-/

import P.NumberFields.P.PrimeOutsideSquaredWittReductionKernelPart3
import P.NumberFields.W.WittMapsDeterminedByResiduesPart3

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Polynomial

theorem witt_reduction_properties : WittResidueKernelAndUniqueness := fun _ _ _ P =>
  ⟨fun τ => prime_not_mem_reduction_ker_sq P τ, fun τ τ' h => witt_hom_ext_of_coeff_zero P τ τ' h⟩

end ArithmeticCore.NumberFields
