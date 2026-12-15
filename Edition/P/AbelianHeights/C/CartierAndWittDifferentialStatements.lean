/- Reading edition
Defines reductions relating separating transcendence bases to p-power expansions,
differential bases and Cartier operators, alongside Witt coordinate identities and
exactness statements for quotient spaces.
-/

module
public import P.AbelianHeights.W.WittCoordinatesAndDifferentialQuotients

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial KaehlerDifferential

def RationalFunctionPBasis : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), AlgebraicIndependent k x →
    IntermediateField.adjoin k (Set.range x) = ⊤ → Function.Bijective (pBasisExpansion p x)

def PBasisUnderSeparableExtension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E L : Type) [Field E] [Field L] [Algebra E L] [CharP E p]
    [Algebra.IsSeparable E L] (g : ℕ) (x : Fin g → E),
    Function.Bijective (pBasisExpansion p x) →
    Function.Bijective (pBasisExpansion p fun j => algebraMap E L (x j))

def SeparatingBasisGivesPBasis : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), IsSeparatingTranscendenceBasis k x →
    Function.Bijective (pBasisExpansion p x)

def PBasisFromSeparableTransfer : Prop := RationalFunctionPBasis → PBasisUnderSeparableExtension → SeparatingBasisGivesPBasis

def RationalFunctionDifferentialBasis : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K),
    AlgebraicIndependent k x → IntermediateField.adjoin k (Set.range x) = ⊤ →
    LinearIndependent K (fun j => D k K (x j)) ∧
      Submodule.span K (Set.range fun j => D k K (x j)) = ⊤

def DifferentialBasisSeparableTransfer : Prop :=
  ∀ (k E L : Type) [Field k] [Field E] [Field L] [Algebra k E] [Algebra E L] [Algebra k L]
    [IsScalarTower k E L] [Algebra.IsSeparable E L] (g : ℕ) (y : Fin g → E),
    LinearIndependent E (fun j => D k E (y j)) →
    Submodule.span E (Set.range fun j => D k E (y j)) = ⊤ →
    LinearIndependent L (fun j => D k L (algebraMap E L (y j))) ∧
      Submodule.span L (Set.range fun j => D k L (algebraMap E L (y j))) = ⊤

def SeparatingBasisDifferentials : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K),
    IsSeparatingTranscendenceBasis k x → LinearIndependent K (fun j => D k K (x j)) ∧
      Submodule.span K (Set.range fun j => D k K (x j)) = ⊤

def DifferentialsFromSeparableTransfer : Prop := RationalFunctionDifferentialBasis → DifferentialBasisSeparableTransfer → SeparatingBasisDifferentials

def CartierBinomialDifferentialIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [CommRing k] [CommRing K] [Algebra k K] (f g : K), (f + g) ^ (p - 1) • D k K (f + g) =
      f ^ (p - 1) • D k K f + g ^ (p - 1) • D k K g +
        D k K (∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : K) * f ^ i * g ^ (p - i))

def DifferentialKernelIsPowers : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), IsSeparatingTranscendenceBasis k x →
    ∀ f : K, D k K f = 0 ↔ ∃ h : K, h ^ p = f

def DifferentialKernelFromBases : Prop := SeparatingBasisGivesPBasis → SeparatingBasisDifferentials → DifferentialKernelIsPowers

def CartierOperatorExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), IsSeparatingTranscendenceBasis k x →
    ∃ C : Ω[K⁄k] →+ Ω[K⁄k], IsCartierOperator k K p C ∧
      ∀ (j : Fin g) (a : Fin g → ℕ), (∀ i, a i < p) → ∀ c : K,
        C ((c ^ p * ∏ i, x i ^ a i) • D k K (x j)) =
          if a = Pi.single j (p - 1) then c • D k K (x j) else 0

def CartierOperatorFromBases : Prop :=
  SeparatingBasisGivesPBasis → SeparatingBasisDifferentials → CartierBinomialDifferentialIdentity → CartierOperatorExistence

def WittZeroCoordinateIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] (F : MvPolynomial σ (WittVector p k)),
    wittCoordinatePolynomial p k F 0 = renameToZerothCoordinate k (wittConstantCoeffReduction p k F)

def WittFirstCoordinatePartialIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] [CharP k p]
    (F : MvPolynomial σ (WittVector p k)) (j : σ),
    pderiv (j, 1) (wittCoordinatePolynomial p k F 1) = renameToZerothCoordinate k (pderiv j (wittConstantCoeffReduction p k F)) ^ p

def CorrectedWittPartialIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] [CharP k p]
    (F : MvPolynomial σ (WittVector p k)) (j : σ),
    correctedWittPartial p k j (wittCoordinatePolynomial p k F 1) =
      -(wittCoordinatePolynomial p k F 0) ^ (p - 1) * pderiv (j, 0) (wittCoordinatePolynomial p k F 0)

def WittQuotientExactSequence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ κ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)),
    IsRegularPresentation p k ξ G →
    Function.Injective (scalarToWittQuotient p k ξ G) ∧
    LinearMap.range (scalarToWittQuotient p k ξ G) = LinearMap.ker (wittGradientProjection p k ξ G) ∧
    Function.Surjective (wittGradientProjection p k ξ G) ∧
    Module.finrank K (WittGradientQuotient p k ξ G) = Module.finrank K Ω[K⁄k] ∧
    ∃ φ : Ω[K⁄k] →+ WittGradientQuotient p k ξ G, Function.Injective φ ∧
      (∀ (f : K) (ω : Ω[K⁄k]), φ (f • ω) = f ^ p • φ ω) ∧
      Submodule.span K (Set.range φ) = ⊤ ∧
      ∀ F : MvPolynomial σ (WittVector p k),
        wittGradientProjection p k ξ G (wittPolynomialClass p k ξ G F) = φ (D k K (evalWittReduction p k ξ F))

def WittExactnessFromPartialIdentity : Prop := WittFirstCoordinatePartialIdentity → WittQuotientExactSequence

def WittClassCompatibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ κ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)),
    IsRegularPresentation p k ξ G → ∀ (g : ℕ) (F' : Fin g → MvPolynomial σ (WittVector p k)),
    LinearIndependent K (fun j => D k K (evalWittReduction p k ξ (F' j))) →
    Submodule.span K (Set.range fun j => D k K (evalWittReduction p k ξ (F' j))) = ⊤ →
    LinearIndependent K
        (Fin.cons (scalarToWittQuotient p k ξ G 1) (fun j => wittPolynomialClass p k ξ G (F' j)) : Fin (g + 1) → _) ∧
      Submodule.span K (Set.range
        (Fin.cons (scalarToWittQuotient p k ξ G 1) (fun j => wittPolynomialClass p k ξ G (F' j)) : Fin (g + 1) → _)) = ⊤ ∧
      ∀ (F : MvPolynomial σ (WittVector p k)) (c : Fin g → K),
        D k K (evalWittReduction p k ξ F) = ∑ j, c j • D k K (evalWittReduction p k ξ (F' j)) →
        wittPolynomialClass p k ξ G F - ∑ j, c j ^ p • wittPolynomialClass p k ξ G (F' j) ∈ LinearMap.range (scalarToWittQuotient p k ξ G)

def WittExactSequenceImpliesRootPowerExpansion : Prop := WittQuotientExactSequence → WittClassCompatibility

def WittPairDifferentialIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)),
    correctedWittDifferential p k ξ (wittFirstCoordinateLinearization p k ξ F) =
      (-(evalWittReduction p k ξ F ^ (p - 1) • D k K (evalWittReduction p k ξ F)), 0)

def WittDifferentialFromCoordinates : Prop :=
  WittZeroCoordinateIdentity → WittFirstCoordinatePartialIdentity → CorrectedWittPartialIdentity → WittPairDifferentialIdentity

def CartierOnWittPowerSums : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (C : Ω[K⁄k] →+ Ω[K⁄k]), IsCartierOperator k K p C →
    ∀ (ξ : σ → K) (n : ℕ) (u : Fin n → K) (V : Fin n → MvPolynomial σ (WittVector p k)),
      (correctedWittDifferential p k ξ (∑ i, u i ^ p • wittFirstCoordinateLinearization p k ξ (V i))).2 = 0 ∧
      C (correctedWittDifferential p k ξ (∑ i, u i ^ p • wittFirstCoordinateLinearization p k ξ (V i))).1 =
        -∑ i, u i • D k K (evalWittReduction p k ξ (V i))

def CartierSumsFromWittDifferential : Prop := WittPairDifferentialIdentity → CartierOnWittPowerSums

def CartierWittDifferentialStatements : Prop :=
  DifferentialKernelIsPowers ∧ CartierOperatorExistence ∧ WittZeroCoordinateIdentity ∧ WittFirstCoordinatePartialIdentity ∧
    CorrectedWittPartialIdentity ∧ WittQuotientExactSequence ∧ WittClassCompatibility ∧ WittPairDifferentialIdentity ∧ CartierOnWittPowerSums

end ArithmeticCore.AbelianHeights2
