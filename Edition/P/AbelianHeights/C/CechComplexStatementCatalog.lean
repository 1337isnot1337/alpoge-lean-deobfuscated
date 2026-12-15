/- Reading edition
States the propositions of the argument, including Čech differential identities,
contracting homotopy bounds, double complex descent, eventual Čech vanishing, base change
of exactness and graded resolution existence.
-/

module
public import P.AbelianHeights.L.LaurentCechComplexSetup
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

noncomputable section

universe u

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open MvPolynomial TensorProduct GradedFreeComplex

def CechDiffSquareZero : Prop :=
  ∀ (ι : Type u) [LinearOrder ι] (M : Type u) [AddCommGroup M] (c : Finset ι → M),
    cechDiff (cechDiff c) = 0

def CechDiffPreservesBounds : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → LaurentRing ι B),
    (IsCochainSupported n c → IsCochainSupported (n + 1) (cechDiff c)) ∧
    (isCochainHomogeneous μ c → isCochainHomogeneous μ (cechDiff c))

def ComplexDiffPreservesBounds : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : GradedFreeComplex ι B)
    (j n : ℕ) (m : ℤ) (c : Finset ι → Fin (C.rank (j + 1)) → LaurentRing ι B),
    (IsCochainSupported n c → IsCochainSupported n (C.resolutionDiff j c)) ∧
    (isCochainHomogeneous (C.degreeShift (j + 1) m) c →
      isCochainHomogeneous (C.degreeShift j m) (C.resolutionDiff j c))

def ComplexDiffCompatibility : Prop :=
  ∀ (ι B : Type u) [LinearOrder ι] [CommRing B] (C : GradedFreeComplex ι B) (j : ℕ),
    (∀ c : Finset ι → Fin (C.rank (j + 1)) → LaurentRing ι B,
      C.resolutionDiff j (cechDiff c) = cechDiff (C.resolutionDiff j c)) ∧
    (∀ c : Finset ι → Fin (C.rank (j + 2)) → LaurentRing ι B, C.resolutionDiff j (C.resolutionDiff (j + 1) c) = 0) ∧
    (∀ c c' : Finset ι → Fin (C.rank (j + 1)) → LaurentRing ι B,
      C.resolutionDiff j (c + c') = C.resolutionDiff j c + C.resolutionDiff j c')

def HomotopyIdentity : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (vertex : (ι → ℤ) → ι)
    (c : Finset ι → κ → LaurentRing ι B),
    cechDiff (cechHomotopy vertex c) + cechHomotopy vertex (cechDiff c) = c

def HomotopyPreservesBounds : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (i₀ : ι) (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → LaurentRing ι B),
    IsCochainSupported n c → isCochainHomogeneous μ c →
    (∀ J l, ∀ a ∈ (c J l).coeff.support, ∃ i, 0 ≤ a i) →
    IsCochainSupported (n - 1) (cechHomotopy (firstNonnegIndex i₀) c) ∧
      isCochainHomogeneous μ (cechHomotopy (firstNonnegIndex i₀) c)

def CechAcyclicity : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B] (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → LaurentRing ι B),
    IsCochainSupported n c → isCochainHomogeneous μ c → cechDiff c = 0 →
    (n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) →
    ∃ b, IsCochainSupported (n - 1) b ∧ isCochainHomogeneous μ b ∧ cechDiff b = c

def CechAcyclicityFromHomotopy : Prop :=
  HomotopyIdentity.{u} → HomotopyPreservesBounds.{u} → CechAcyclicity.{u}

def HomogeneousSupportedLift : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B) (j : ℕ)
    (J : Finset ι) (m : ℤ) (u : Fin (C.rank (j + 1)) → LaurentRing ι B),
    (∀ l, NonnegExponentsOutside J (u l)) →
    (∀ k, hasTotalDegree (C.degreeShift j m k) (((C.diff j).map (toLaurent2 ι B)).mulVec u k)) →
    ∃ u' : Fin (C.rank (j + 1)) → LaurentRing ι B, (∀ l, NonnegExponentsOutside J (u' l)) ∧
      (∀ l, hasTotalDegree (C.degreeShift (j + 1) m l) (u' l)) ∧
      ((C.diff j).map (toLaurent2 ι B)).mulVec u' = ((C.diff j).map (toLaurent2 ι B)).mulVec u

def SupportedExactness : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B) (j : ℕ) (d₀ : ℤ),
    C.isExactAbove j d₀ → ∀ (J : Finset ι), J.Nonempty → ∀ (m : ℤ)
    (w : Fin (C.rank (j + 1)) → LaurentRing ι B), (∀ l, NonnegExponentsOutside J (w l)) →
    (∀ l, hasTotalDegree (C.degreeShift (j + 1) m l) (w l)) →
    ((C.diff j).map (toLaurent2 ι B)).mulVec w = 0 →
    ∃ u : Fin (C.rank (j + 2)) → LaurentRing ι B, (∀ l, NonnegExponentsOutside J (u l)) ∧
      ((C.diff (j + 1)).map (toLaurent2 ι B)).mulVec u = w

def CochainHomogeneousLift : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : GradedFreeComplex ι B)
    (j n : ℕ) (m : ℤ) (e : Finset ι → Fin (C.rank (j + 1)) → LaurentRing ι B),
    IsCochainSupported n e → isCochainHomogeneous (C.degreeShift j m) (C.resolutionDiff j e) →
    ∃ e', IsCochainSupported n e' ∧ isCochainHomogeneous (C.degreeShift (j + 1) m) e' ∧
      C.resolutionDiff j e' = C.resolutionDiff j e

def CochainLiftFromPointwise : Prop := HomogeneousSupportedLift.{u} → CochainHomogeneousLift.{u}

def CochainExactness : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : GradedFreeComplex ι B)
    (j : ℕ) (d₀ : ℤ), C.isExactAbove j d₀ → ∀ (n : ℕ) (m : ℤ)
    (w : Finset ι → Fin (C.rank (j + 1)) → LaurentRing ι B), 1 ≤ n → IsCochainSupported n w →
    isCochainHomogeneous (C.degreeShift (j + 1) m) w → C.resolutionDiff j w = 0 →
    ∃ u, IsCochainSupported n u ∧ isCochainHomogeneous (C.degreeShift (j + 2) m) u ∧ C.resolutionDiff (j + 1) u = w

def CochainExactnessFromSupported : Prop :=
  SupportedExactness.{u} → HomogeneousSupportedLift.{u} → CochainExactness.{u}

def DoubleComplexDescent : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B) (q n : ℕ) (m d₀ : ℤ), n + 1 ≤ Fintype.card ι →
    (n + 2 ≤ Fintype.card ι → C.isExactAbove q d₀) →
    C.hasCechLift (q + 1) (n + 1) m → C.hasCechLift q n m

def DoubleComplexDescentAssembly : Prop :=
  CechDiffSquareZero.{u} → CechDiffPreservesBounds.{u} → ComplexDiffPreservesBounds.{u} → ComplexDiffCompatibility.{u} →
    CochainHomogeneousLift.{u} → CochainExactness.{u} → CechAcyclicity.{u} → DoubleComplexDescent.{u}

def CechVanishingBelowCard : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B) (n : ℕ) (m d₀ : ℤ), n ≤ Fintype.card ι →
    (∀ j, j + n + 2 ≤ Fintype.card ι → C.isExactAbove j d₀) →
    (∀ l, C.twist (Fintype.card ι - n) l < m + Fintype.card ι) →
    C.hasCechLift 0 n m

def EventualCechVanishing : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B) (d₀ : ℤ),
    (∀ j, j + 2 ≤ Fintype.card ι → C.isExactAbove j d₀) →
    ∃ n₀ : ℤ, ∀ m, n₀ ≤ m → ∀ n ≤ Fintype.card ι, C.hasCechLift 0 n m

def UniformCechVanishingBaseChange : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B), ∃ n₀ : ℤ, ∀ (B' : Type u) [CommRing B'] (φ : B →+* B') (d₀ : ℤ),
    (∀ j, j + 2 ≤ Fintype.card ι → (C.baseChange2 φ).isExactAbove j d₀) →
    ∀ m, n₀ ≤ m → ∀ n ≤ Fintype.card ι, (C.baseChange2 φ).hasCechLift 0 n m

def GradedPieceFreeFinite : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B) (j : ℕ) (d : ℤ),
    Module.Free B (C.gradedPiece j d) ∧ Module.Finite B (C.gradedPiece j d)

def GradedPieceBaseChange : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (C : GradedFreeComplex ι B)
    (j : ℕ) (d : ℤ), ∃ e : B' ⊗[B] C.gradedPiece j d ≃ₗ[B'] (C.baseChange2 (algebraMap B B')).gradedPiece j d,
    ∀ (x : C.gradedPiece j d) (l : Fin (C.rank j)),
      (e (1 ⊗ₜ x)).1 l = MvPolynomial.map (algebraMap B B') (x.1 l)

def GradedExactnessCriterion : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B) (j : ℕ),
    (∀ d, ∀ v ∈ C.gradedPiece (j + 1) d, (C.diff j).mulVec v ∈ C.gradedPiece j d) ∧
    ∀ d₀, C.isExactAbove j d₀ ↔ ∀ d, d₀ ≤ d → ∀ v ∈ C.gradedPiece (j + 1) d, (C.diff j).mulVec v = 0 →
      ∃ u ∈ C.gradedPiece (j + 2) d, (C.diff (j + 1)).mulVec u = v

def FlatCokernelExactBaseChange : Prop :=
  ∀ (B P Q R : Type u) [CommRing B] [AddCommGroup P] [Module B P] [AddCommGroup Q] [Module B Q]
    [AddCommGroup R] [Module B R] (f : P →ₗ[B] Q) (g : Q →ₗ[B] R),
    LinearMap.range f = LinearMap.ker g → Module.Flat B Q → Module.Flat B R →
    Module.Flat B (R ⧸ LinearMap.range g) →
    Module.Flat B (Q ⧸ LinearMap.range f) ∧
      ∀ (B' : Type u) [CommRing B'] [Algebra B B'],
        LinearMap.range (f.baseChange B') = LinearMap.ker (g.baseChange B')

def ExactnessBaseChangeOfFlat : Prop :=
  ∀ (ι B B' : Type u) [Fintype ι] [CommRing B] [CommRing B'] [Algebra B B']
    (C : GradedFreeComplex ι B) (d₀ : ℤ) (k : ℕ), (∀ j < k, C.isExactAbove j d₀) →
    (∀ d, d₀ ≤ d → Module.Flat B (C.blockOfSubmodules d)) →
    ∀ j < k, (C.baseChange2 (algebraMap B B')).isExactAbove j d₀

def FlatExactnessChain : Prop :=
  GradedPieceFreeFinite.{u} → GradedPieceBaseChange.{u} → GradedExactnessCriterion.{u} → FlatCokernelExactBaseChange.{u} →
    ExactnessBaseChangeOfFlat.{u}

def ExactnessFlatBaseChange : Prop :=
  ∀ (ι B B' : Type u) [Fintype ι] [CommRing B] [CommRing B'] [Algebra B B'] [Module.Flat B B']
    (C : GradedFreeComplex ι B) (j : ℕ) (d₀ : ℤ), C.isExactAbove j d₀ →
    (C.baseChange2 (algebraMap B B')).isExactAbove j d₀

def FlatBaseChangeAssembly : Prop :=
  GradedPieceBaseChange.{u} → GradedExactnessCriterion.{u} → ExactnessFlatBaseChange.{u}

def ExactnessModNonzerodivisor : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B) (x : B) (d₀ : ℤ) (k : ℕ),
    x ∈ nonZeroDivisors B → (∀ d, d₀ ≤ d → ∀ y : C.blockOfSubmodules d, x • y = 0 → y = 0) →
    (∀ j < k, C.isExactAbove j d₀) →
    ∀ j < k, (C.baseChange2 (Ideal.Quotient.mk (Ideal.span {x}))).isExactAbove j d₀

def CokernelBaseChangeIso : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (C : GradedFreeComplex ι B)
    (d : ℤ), Nonempty ((C.baseChange2 (algebraMap B B')).blockOfSubmodules d ≃ₗ[B'] B' ⊗[B] C.blockOfSubmodules d)

def CokernelBaseChangeAssembly : Prop :=
  GradedPieceBaseChange.{u} → GradedExactnessCriterion.{u} → CokernelBaseChangeIso.{u}

def FlatCokernelProjective : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (C : GradedFreeComplex ι B)
    (d : ℤ), Module.Flat B (C.blockOfSubmodules d) →
    Module.Projective B (C.blockOfSubmodules d) ∧ Module.Finite B (C.blockOfSubmodules d)

def ProjectiveFromFreePieces : Prop := GradedPieceFreeFinite.{u} → FlatCokernelProjective.{u}

def HomogeneousSyzygyExists : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (a b : ℕ)
    (D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)) (ta : Fin a → ℤ) (tb : Fin b → ℤ),
    (∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n) →
    ∃ (c : ℕ) (coeffs9 : Fin c → ℤ) (D' : Matrix (Fin b) (Fin c) (MvPolynomial ι B)),
      (∀ k l, D' k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = coeffs9 l - tb k ∧ (D' k l).IsHomogeneous n) ∧
      D * D' = 0 ∧ ∀ v, D.mulVec v = 0 → ∃ u, D'.mulVec u = v

def GradedResolutionExists : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (a b : ℕ)
    (D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)) (ta : Fin a → ℤ) (tb : Fin b → ℤ),
    (∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n) →
    ∃ (C : GradedFreeComplex ι B) (h₀ : C.rank 0 = a) (h₁ : C.rank 1 = b),
      (∀ k, C.twist 0 k = ta (Fin.cast h₀ k)) ∧ (∀ l, C.twist 1 l = tb (Fin.cast h₁ l)) ∧
      (∀ k l, C.diff 0 k l = D (Fin.cast h₀ k) (Fin.cast h₁ l)) ∧ ∀ j d₀, C.isExactAbove j d₀

def ResolutionFromSyzygies : Prop := HomogeneousSyzygyExists.{u} → GradedResolutionExists.{u}

end ArithmeticCore.AbelianHeights2.AlgebraicTools
