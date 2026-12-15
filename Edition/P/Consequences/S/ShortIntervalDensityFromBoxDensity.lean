/- Reading edition
Combines a box density sieve reduction with a univariate transfer and a tail bound to
obtain short interval density for power-free polynomial values.
-/

module
public import P.Consequences.P.PowerFreeValueDensityReductions

public section

namespace ArithmeticResults

theorem short_interval_density_of_box_density : ShortIntervalDensityOfBoxDensity := by
  intro hStep hIff4 htail f hf k hk
  exact (hIff4 f).2 k (by omega) (hStep 1 _ k hk ((hIff4 f).1 (htail f hf)))

end ArithmeticResults
