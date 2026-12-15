/- Reading edition
States five propositions. These are Artinian smooth local algebras being fields, smooth
valuation subalgebras staying smooth after compositum, smooth algebras over Dedekind rings
having valuation primes, a place characterization, and preservation of algebraic
independence.
-/

module
public import P.AbelianHeights.H.HeightProofStatementsAndReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.chartBaseChangeStable

open NumberField IsDedekindDomain

def ArtinianSmoothLocalIsField : Prop :=
  ∀ (k C : Type) [Field k] [PerfectField k] [CommRing C] [Algebra k C] [IsLocalRing C] [IsArtinianRing C],
    Algebra.EssFiniteType k C → Algebra.FormallySmooth k C → IsField C

def SmoothAdjoinBaseChange : Prop :=
  ∀ (L K L' K' : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field L'] [NumberField L']
    [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L))
    (w' : HeightOneSpectrum (𝓞 L')) (O : Subalgebra (𝓞 L) K),
    Algebra.FormallySmooth (𝓞 L) O → Algebra.EssFiniteType (𝓞 L) O →
    (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) →
    IsCompositum2 (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') →
    IsAbovePlace2 w w' →
      Algebra.FormallySmooth (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O)) ∧
      Algebra.EssFiniteType (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O)) ∧
      w'.asIdeal.map (algebraMap (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O))) ≠ ⊤

def SmoothFiberPrimeValuation : Prop :=
  ArtinianSmoothLocalIsField → ∀ (R F : Type) [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
    (A : Subalgebra R F) (Q : Ideal R), Function.Injective (algebraMap R F) → Q.IsMaximal → Q ≠ ⊥ →
    Finite (R ⧸ Q) →
    Algebra.FormallySmooth R A → Algebra.EssFiniteType R A → Q.map (algebraMap R A) ≠ ⊤ →
      ∃ P : Ideal A, ∃ _ : P.IsPrime, P.comap (algebraMap R A) = Q ∧ ValuationRing (Localization.AtPrime P)

def PlaceValuationSubringIff : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (V : ValuationSubring L),
    (∀ r : 𝓞 L, (r : L) ∈ V) → (∀ r ∈ w.asIdeal, ∀ x ∈ V, (r : L) * x ≠ 1) →
      ∀ c : L, c ∈ V ↔ w.valuation L c ≤ 1

def CompositumPreservesAlgIndep : Prop :=
  ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
    [Algebra L L'] {ι : Type} (T : ι → K),
    IsCompositum2 (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') →
      AlgebraicIndependent L T → AlgebraicIndependent L' (algebraMap K K' ∘ T)

end ArithmeticCore.AbelianHeights2.Neron2.chartBaseChangeStable
