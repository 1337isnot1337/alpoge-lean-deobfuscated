/- Reading edition
Defines a numerical factor combining g raised to itself, a linear term and the integral
coordinate height factor.
-/

import P.ExplicitBounds.S.SubfieldEmbeddingsAndCounting
import P.ExplicitBounds.I.IntegralCoordinateTransferDefinitions

section

noncomputable section

namespace ArithBounds.CountingFieldsBounds2.GeneratorHeightConstants

def generatorHeightFactor (g : ℕ) : ℕ := g ^ g * (g + 1) + 2 * g + IntegralCoordinateTransfer.coordinateHeightFactor g

end ArithBounds.CountingFieldsBounds2.GeneratorHeightConstants

end

end
