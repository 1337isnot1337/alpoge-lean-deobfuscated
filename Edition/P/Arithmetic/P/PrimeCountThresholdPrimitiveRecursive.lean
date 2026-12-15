/- Reading edition
Proves that the explicit threshold function built from (3600k)² is primitive recursive,
using primitive recursiveness of natural number exponentiation, and deduces that it is
computable.
-/

module
public import P.Arithmetic.F.FibonacciPrimeDensityThresholds
public import Mathlib.Computability.Primrec.Basic

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

namespace fibPrimeThresholdComputable

theorem primrec_nat_pow7 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrec_prime_count_threshold : Primrec fibPrimeCountThreshold := by
  unfold fibPrimeCountThreshold fibIndexDensityThreshold fibQuotientConstant
  have hsq : Primrec fun k : ℕ => (3600 * k) ^ 2 :=
    primrec_nat_pow7.comp (Primrec.nat_mul.comp (Primrec.const 3600) Primrec.id) (Primrec.const 2)
  have hPrimrec : Primrec fun k : ℕ => 27 * (48 * (3600 * k) ^ 2 + 101) + 2 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 27)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 48) hsq) (Primrec.const 101)))
      (Primrec.const 2)
  exact primrec_nat_pow7.comp (Primrec.const 2) hPrimrec

end fibPrimeThresholdComputable

open fibPrimeThresholdComputable in
public theorem computable_prime_count_threshold : fibPrimeThresholdComputable :=
  primrec_prime_count_threshold.to_comp

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
