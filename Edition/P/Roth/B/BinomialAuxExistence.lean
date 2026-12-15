/- Reading edition
Combines the binomial Witt index count comparison with the general index-count criterion
to establish existence of the binomial auxiliary polynomial.
-/

module
public import P.Roth.A.AuxiliaryPolynomialDimensionCount

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2

theorem binomial_aux_exists_of_count (hC : binomialWittCountComparison) : BinomialTailAuxiliaryCriterion := fun n d e ν hn he hν hc =>
  aux_exists_of_index_count n d e ν fun p _ => hC p n d e ν hn he hν hc

end ArithmeticCore.Roth2
