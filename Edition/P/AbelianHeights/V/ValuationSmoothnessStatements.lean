/- Reading edition
States propositions asserting smoothness of Gauss valuation rings over number rings,
essential finiteness and étaleness of unramified separable valuation extensions, and
residue separability from simple polynomial roots.
-/

module
public import P.AbelianHeights.H.HeightProofStatementsAndReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.chartOfGaussValuation

open NumberField IsDedekindDomain IsLocalRing

def GaussValuationRingSmooth : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring K) (T : Fin g → K), AlgebraicIndependent L T →
  integralAtPlace w T O → (∀ x : K, ∃ c : L, O.valuation x = O.valuation (algebraMap L K c)) →
  ∀ S : Subalgebra (𝓞 L) (IntermediateField.adjoin L (Set.range T)), (∀ x, x ∈ S ↔ (x : K) ∈ O) →
    IsNoetherianRing S ∧ Algebra.EssFiniteType (𝓞 L) S ∧ Algebra.FormallySmooth (𝓞 L) S ∧
      ∀ t : Fin g → S, (∀ i, (((t i : IntermediateField.adjoin L (Set.range T))) : K) = T i) →
        Submodule.span S (Set.range fun i => KaehlerDifferential.D (𝓞 L) S (t i)) = ⊤

def UnramifiedValuationEtale : Prop := ∀ (V O F K : Type) [CommRing V] [IsDomain V] [ValuationRing V]
  [IsNoetherianRing V] [CommRing O] [IsDomain O] [ValuationRing O] [Field F] [Field K] [Algebra V O]
  [Algebra V F] [Algebra O K] [Algebra F K] [Algebra V K] [IsScalarTower V F K] [IsScalarTower V O K]
  [IsFractionRing V F] [IsFractionRing O K] [FiniteDimensional F K] [Algebra.IsSeparable F K]
  [IsLocalHom (algebraMap V O)], (maximalIdeal V).map (algebraMap V O) = maximalIdeal O →
    Algebra.IsSeparable (ResidueField V) (ResidueField O) →
      Algebra.EssFiniteType V O ∧ Algebra.FormallyEtale V O

def ResidueSeparableOfSimpleRoots : Prop := ∀ (V O : Type) [CommRing V] [IsLocalRing V] [CommRing O] [IsLocalRing O]
  [Algebra V O] [IsLocalHom (algebraMap V O)],
  (∀ x : O, ∃ q : Polynomial V, Polynomial.aeval x q ∈ maximalIdeal O ∧
    IsUnit (Polynomial.aeval x (Polynomial.derivative q))) →
  Algebra.IsSeparable (ResidueField V) (ResidueField O)

end ArithmeticCore.AbelianHeights2.Neron2.chartOfGaussValuation
