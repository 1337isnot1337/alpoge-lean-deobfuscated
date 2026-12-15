import RationalAbc.Factorization
import RationalAbc.Cutoff
import RationalAbc.LogGap
import RationalAbc.PrimeSelection
import RationalAbc.Auxiliary
import RationalAbc.Elimination.Support
import RationalAbc.Elimination.PolynomialDependence

/-!
# Rational abc and the logarithmic gap

Reading edition of project 11, P.M95433 lines 21–27 and P.M51623 lines 23–37.
The numerical cutoff is explicit. The remaining mathematical work is to
specialize the two predicates and prove the three hypotheses below.

The same inequality for large c yields two results. In the first, j depends
only on the requested exponent. In the second, j depends on c itself.
-/

namespace RationalAbcReading

/-- Both estimates use exactly the same function of j. -/
theorem abc_and_logGap_of_prime_selection (V : PrimeVanishing) {cert : Certificate}
    (build : CertificateFromBalance cert)
    (deduce : LogBoundFromCertificate cert (PrimeSelection V))
    (uniform : UniformFiniteBound (PrimeSelection V) (heightEnvelope explicitGrowth)) :
    AbcInequality ∧ LogGap 12 78 := by
  have above := logRadicalAbove_of_prime_selection V build deduce
    (heightEnvelope explicitGrowth) uniform
  exact ⟨abc_of_threshold_family _ above cutoff_bound,
    logGap_of_threshold_family _ above cutoff_bound⟩

end RationalAbcReading
