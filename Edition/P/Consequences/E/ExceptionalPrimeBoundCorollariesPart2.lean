/- Reading edition
Combines exceptional-prime and height bounds into explicit thresholds beyond which a
prime-level property of elliptic curves holds, and beyond which a prime-degree condition
between two curves forces the second conclusion.
-/

module
public import P.Consequences.M.ModularCorollaryAssemblyChainPart3

@[expose] public section

namespace ArithmeticResults

theorem property_of_large_prime_of_exceptional_bound (c γ : ℕ) (hO : ExceptionalPrimePolynomialBound c γ) :
    LargePrimeGaloisImageBound c γ :=
  exceptional_j_prime_bound c γ hO j_height_bound_of_abc_field single_curve_height_bound

theorem isogeny_conclusion_of_large_prime (c γ : ℕ) (hO : ExceptionalPrimePolynomialBound c γ)
    (hE : TorsionPrimePolynomialBound c γ) : LargePrimeCurvePairImplication c γ :=
  combined_exceptional_bound c γ hO hE logRadical_j_div_1728_bound j_height_bound_of_abc_field
    single_curve_height_bound two_curve_height_bound isogeny_criterion_large_prime
    relation_of_isogeny_condition

end ArithmeticResults
