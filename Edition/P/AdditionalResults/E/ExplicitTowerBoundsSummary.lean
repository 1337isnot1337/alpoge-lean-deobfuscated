/- Reading edition
States a combined theorem assembling the initial-chain zero bound, algebraic-extension
zero bound, Galois annihilator height bound, scheme-class derivation, and complex degree
closure rules into one conjunction.
-/

import P.AdditionalResults.R.RealCoordinatesForComplexMatrices

theorem GrowthBounds.RegularZeroBounds.all : GrowthBounds.InitialChainZeroBound ∧ GrowthBounds.AlgebraicExtensionZeroBound ∧ GrowthBounds.GaloisAnnihilatorHeightBound ∧ GrowthBounds.SchemeClassFromZeroBound ∧ GrowthBounds.ComplexDegreeClosureRules :=
  ⟨GrowthBounds.RegularZeroBounds.initial_chain_zero_bound, GrowthBounds.RegularZeroBounds.algebraic_extension_zero_bound, GrowthBounds.RegularZeroBounds.galois_annihilator_height_bound, GrowthBounds.RegularZeroBounds.scheme_class_from_zero_bound, GrowthBounds.RegularZeroBounds.complex_degree_closure_rules⟩
