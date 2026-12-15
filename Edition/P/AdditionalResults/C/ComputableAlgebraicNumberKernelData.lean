/- Reading edition
Constructs local kernel data with computable formula satisfaction assuming a primitive
encoding and computable addition and multiplication of algebraic numbers.
-/

import P.AdditionalResults.C.ComputableSatisfactionTranslation
import P.AdditionalResults.C.ComputablePresentationOfAlgebraicNumbers

theorem AbelianVarietyArithmetic.exists_computable_kernel_data [Primcodable AbelianVarietyArithmetic.AlgNumbers] (add : Computable₂ fun a b : AbelianVarietyArithmetic.AlgNumbers => a + b)
    (mul : Computable₂ fun a b : AbelianVarietyArithmetic.AlgNumbers => a * b) : ∃ e, AbelianVarietyArithmetic.EffectiveEmbedding e := by
  have : Computable2.tailComplementSum.ComputableArith := ⟨add, mul⟩
  obtain ⟨e, he⟩ := Computable2.exists_effective_form Computable2.padic_sentences_decidable Computable2.listConjugacy_decidable
  exact ⟨e, Computable2.Vojta.to_computable_arithmetic_data (by first | exact he | exact ⟨add, mul, Computable2.listConjugacy_decidable, he⟩)⟩
