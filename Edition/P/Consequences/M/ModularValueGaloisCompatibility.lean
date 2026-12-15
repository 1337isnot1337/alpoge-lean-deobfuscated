/- Reading edition
States that Galois conjugation of values of modular forms on Γ(N) is compatible with a
permutation of the forms and an SL2(ℤ) slash action, obtained by instantiating arithmetic
variant results.
-/

module
public import P.Arithmetic.S.SlashLiftCocycleAndOrbits
public import P.Arithmetic.C.CosetProductInvariantElements
public import P.Arithmetic.S.SlashActionOnGeneratedAlgebra
public import P.Arithmetic.W.WeightedLiftOfLevelOneForms
public import P.Arithmetic.L.LevelOneEisensteinGeneration
public import P.Arithmetic.I.InvariantPolynomialComponents
public import P.Arithmetic.G.GaloisConjugationOfModularRelations
public import P.Arithmetic.G.GaloisConjugateModularRelations

@[expose] public section

namespace ArithmeticResults

theorem modular_value_galois_compatibility : ModularValueGaloisCompatibility :=
  ArithmeticCore.ExtendedVars.HasNormalizerImage.galois_point_relation ArithmeticCore.ExtendedVars.HasNormalizerImage.coset_product_invariance ArithmeticCore.ExtendedVars.HasNormalizerImage.adjoin_stable_under_slash
    (ArithmeticCore.ExtendedVars.HasNormalizerImage.invariant_eq_eisenstein_polynomial ArithmeticCore.ExtendedVars.HasNormalizerImage.levelOne_eisenstein_generation
      ArithmeticCore.ExtendedVars.HasNormalizerImage.invariant_in_levelOne_span)
    (ArithmeticCore.ExtendedVars.HasNormalizerImage.galois_conjugate_relations ArithmeticCore.ExtendedVars.HasNormalizerImage.galois_conjugate_relation)

end ArithmeticResults
