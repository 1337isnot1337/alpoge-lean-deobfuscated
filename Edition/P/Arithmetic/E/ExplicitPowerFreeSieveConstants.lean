/- Reading edition
Defines explicit natural number bounds for reduced discriminants, modular root counts and
polynomial value divisors, then combines them into a sieve error constant.
-/

module
public import P.Arithmetic.P.PowerFreeValuesAndRadicalBounds

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial

def factorialPowerBound2 (r H : ℕ) : ℕ := (2 * r).factorial * (r * H + 1) ^ (2 * r)

def rootCountFactor (r H k : ℕ) : ℕ := (factorialPowerBound2 r H * H) ^ k

def iteratedPowerBound (r M : ℕ) : ℕ := (r + 1) ^ ((r + 1) ^ M)

def valueDivisorFactor (r H N : ℕ) : ℕ := iteratedPowerBound 2 (4 * r * N) * ((r + 1) * (H + 1))

def sieveErrorConstant (r H k N Cb : ℕ) : ℕ :=
  r + valueDivisorFactor r H N * (Cb + 5 * (rootCountFactor r H 2 * iteratedPowerBound r 100)) +
    5 * (rootCountFactor r H k * iteratedPowerBound r 100)

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
