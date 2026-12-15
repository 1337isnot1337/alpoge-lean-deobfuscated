/- Reading edition
Defines the implication from a field generation hypothesis and a recursive projective
height estimate to the exceptional locus or bounded height alternative.
-/

import P.UniformPoints.E.EffectivePointBoundStatements
import P.Arithmetic.L.LogarithmicHeightBoundStatements

set_option autoImplicit false
namespace UniformPoints2.Y
def HeightDichotomyFromRecursion : Prop := CertificateWiring.generalTypeRatiosGenerate → ArithmeticCore.ProjectiveHeights2.recursiveStep → ExceptionalOrBoundedHeight
end UniformPoints2.Y
