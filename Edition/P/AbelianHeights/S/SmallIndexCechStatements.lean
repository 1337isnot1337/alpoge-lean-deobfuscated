/- Reading edition
Restates the Čech differential bound, contracting homotopy identity, homotopy bound and
acyclicity propositions with index type in the lowest universe, plus the corresponding
assembly implications.
-/

module
public import P.AbelianHeights.C.CechComplexStatementCatalog

@[expose] public section

noncomputable section

universe u

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open GradedFreeComplex

def CechDiffBoundsSmall : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B] (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → LaurentRing ι B),
    (IsCochainSupported n c → IsCochainSupported (n + 1) (cechDiff c)) ∧
    (isCochainHomogeneous μ c → isCochainHomogeneous μ (cechDiff c))

def HomotopyIdentitySmall : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B]
    (vertex : (ι → ℤ) → ι) (c : Finset ι → κ → LaurentRing ι B),
    cechDiff (cechHomotopy vertex c) + cechHomotopy vertex (cechDiff c) = c

def HomotopyBoundsSmall : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B] (i₀ : ι) (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → LaurentRing ι B),
    IsCochainSupported n c → isCochainHomogeneous μ c →
    (∀ J l, ∀ a ∈ (c J l).coeff.support, ∃ i, 0 ≤ a i) →
    IsCochainSupported (n - 1) (cechHomotopy (firstNonnegIndex i₀) c) ∧
      isCochainHomogeneous μ (cechHomotopy (firstNonnegIndex i₀) c)

def CechAcyclicitySmall : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B] (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → LaurentRing ι B),
    IsCochainSupported n c → isCochainHomogeneous μ c → cechDiff c = 0 →
    (n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) →
    ∃ b, IsCochainSupported (n - 1) b ∧ isCochainHomogeneous μ b ∧ cechDiff b = c

def CechAcyclicityFromHomotopySmall : Prop :=
  HomotopyIdentitySmall.{u} → HomotopyBoundsSmall.{u} → CechAcyclicitySmall.{u}

def DoubleComplexDescentAssemblySmall : Prop :=
  CechDiffSquareZero.{u} → CechDiffBoundsSmall.{u} → ComplexDiffPreservesBounds.{u} → ComplexDiffCompatibility.{u} →
    CochainHomogeneousLift.{u} → CochainExactness.{u} → CechAcyclicitySmall.{u} → DoubleComplexDescent.{u}

end ArithmeticCore.AbelianHeights2.AlgebraicTools
