/- Reading edition
Proves existence of weight k Eisenstein forms on Γ(p) indexed by vectors mod p whose
q-expansion coefficients transform under Galois by scaling the second index, via
arithmetic variant results.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates
import P.Arithmetic.L.LevelNEisensteinSeriesModularForm
import P.Arithmetic.C.CongruenceZetaBernoulliValues
import P.Arithmetic.L.LipschitzFormulaForCongruenceRows
import P.Arithmetic.C.CongruenceEisensteinQExpansion
import P.Arithmetic.G.GaloisActionOnEisensteinCoefficients
import P.Arithmetic.E.EisensteinQExpansionCoefficients

@[expose] public section

namespace ArithmeticResults

theorem eisenstein_forms_galois_action : EisensteinFormsWithGaloisAction :=
  ArithmeticCore.ExtendedVars.RationalPlaces.eisenstein_forms_galois_coeffs ArithmeticCore.ExtendedVars.RationalPlaces.congruence_eisenstein_is_modular
    (ArithmeticCore.ExtendedVars.RationalPlaces.congruence_eisenstein_qExpansion ArithmeticCore.ExtendedVars.RationalPlaces.congruence_zeta_bernoulli ArithmeticCore.ExtendedVars.RationalPlaces.prime_level_transformation_property)
    ArithmeticCore.ExtendedVars.RationalPlaces.galois_action_eisenstein_coeff

end ArithmeticResults
