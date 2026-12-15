/- Reading edition
Defines the updated polynomial bound after coordinate elimination as the maximum of the
previous bound and an explicit power of the exceptional parameter.
-/

module
public import P.Consequences.U.UniformProjectiveHeightHypotheses
public import P.Vojta.E.EffectiveFieldReductionStatements
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

namespace ArithmeticResults.GeneratedCotangent2.Vojta

def eliminationBound (m m' : ℕ) : ℕ := max m ((m' + 1) ^ (m' + 1))

def eliminationStep (w : ℕ → ℕ) (m : ℕ) : ℕ := eliminationBound m (w m)

end ArithmeticResults.GeneratedCotangent2.Vojta
