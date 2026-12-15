/- Reading edition
Proves the recurrence threshold reduction by combining delta quadratic growth, the global
volume inequality and further bounds through the mean degree axiom.
-/

import P.Arithmetic.H.HeightInequalityFramework

namespace ArithmeticCore.ValuedFunctionFields.Height

open scoped Classical

theorem positivity_of_height_bounds : HeightPositivityCriterion := by
  intro ad mu up sg hAuxInput L Ω F _ _ _ _ _ _ t ht hg C
  obtain ⟨h0, hh⟩ := sg L Ω F t ht hg C
  refine ⟨h0, (ad.mean L Ω t ht).linear2.nonneg _ (mu L Ω F t ht hg C).1 fun b => ?_, hAuxInput L Ω F t ht hg C,
    fun n hn q hq h => by simpa using up L Ω F t ht hg C 0 hh n hn q hq h⟩
  refine Real.sInf_nonneg ?_
  rintro s ⟨S, M, hM, -, rfl⟩
  refine div_nonneg (Finset.sum_nonneg fun β _ => ?_) zero_le_two
  exact neg_nonneg.2 (Real.log_nonpos (NNReal.coe_nonneg _) (by exact_mod_cast (hM.par β).1.2.2))

end ArithmeticCore.ValuedFunctionFields.Height
