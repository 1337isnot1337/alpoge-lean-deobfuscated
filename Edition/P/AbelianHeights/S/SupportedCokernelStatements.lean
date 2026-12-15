/- Reading edition
Defines supported homogeneous Laurent vector submodules and their cokernels, and states
propositions on flatness of bounded exact sequences, of supported cokernels, and eventual
flatness of graded cokernels.
-/

module
public import P.AbelianHeights.S.SmallIndexCechStatements
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

noncomputable section

universe u

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open MvPolynomial GradedFreeComplex

variable {ι : Type*} {B : Type*} [CommRing B] [Fintype ι]

def GradedFreeComplex.supportedGradedPiece (C : GradedFreeComplex ι B) (j : ℕ) (J : Finset ι) (d : ℤ) :
    Submodule B (Fin (C.rank j) → LaurentRing ι B) where
  carrier := {v | ∀ l, NonnegExponentsOutside J (v l) ∧ hasTotalDegree (d - C.twist j l) (v l)}
  zero_mem' l := ⟨fun a ha => by simp at ha, fun a ha => by simp at ha⟩
  add_mem' {v w} hWitness hw l := by
    constructor
    · intro a ha i hi
      have ha' := Finsupp.support_add ha
      rcases Finset.mem_union.1 ha' with h | h
      · exact (hWitness l).1 a h i hi
      · exact (hw l).1 a h i hi
    · intro a ha
      have ha' := Finsupp.support_add ha
      rcases Finset.mem_union.1 ha' with h | h
      · exact (hWitness l).2 a h
      · exact (hw l).2 a h
  smul_mem' r v hWitness l := by
    constructor
    · intro a ha i hi
      exact (hWitness l).1 a (Finsupp.support_smul ha) i hi
    · intro a ha
      exact (hWitness l).2 a (Finsupp.support_smul ha)

abbrev GradedFreeComplex.SupportedGradedCokernel (C : GradedFreeComplex ι B) (J : Finset ι) (d : ℤ) :
    Type _ :=
  C.supportedGradedPiece 0 J d ⧸ (Submodule.map
    ((Matrix.mulVecLin ((C.diff 0).map (toLaurent2 ι B))).restrictScalars B)
    (C.supportedGradedPiece 1 J d)).comap (C.supportedGradedPiece 0 J d).subtype

def FlatZeroOfBoundedExact : Prop :=
  ∀ (B : Type u) [CommRing B] (X : ℕ → Type u) [∀ p, AddCommGroup (X p)] [∀ p, Module B (X p)]
    (f : ∀ p, X p →ₗ[B] X (p + 1)) (r : ℕ), Function.Injective (f 0) →
    (∀ p, LinearMap.range (f p) = LinearMap.ker (f (p + 1))) →
    (∀ p, r < p → Subsingleton (X p)) → (∀ p, 1 ≤ p → Module.Flat B (X p)) →
    Module.Flat B (X 0)

def SupportedCokernelFlat : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : GradedFreeComplex ι B)
    (𝔞 : Ideal (MvPolynomial ι B)), (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∀ (J : Finset ι), J.Nonempty → ∀ d, Module.Flat B (C.SupportedGradedCokernel J d)

def CokernelFlatFromCharts : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B) (m : ℤ), (∀ n ≤ Fintype.card ι, C.hasCechLift 0 n m) →
    (∀ (J : Finset ι), J.Nonempty → Module.Flat B (C.SupportedGradedCokernel J m)) →
    Module.Flat B (C.blockOfSubmodules m)

def ChartGluingImplication : Prop := FlatZeroOfBoundedExact.{u} → CokernelFlatFromCharts.{u}

def EventuallyFlatCokernel : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : GradedFreeComplex ι B) (𝔞 : Ideal (MvPolynomial ι B)) (d₀ : ℤ),
    (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    (∀ j, j + 2 ≤ Fintype.card ι → C.isExactAbove j d₀) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∃ n₁ : ℤ, ∀ d, n₁ ≤ d → Module.Flat B (C.blockOfSubmodules d)

end ArithmeticCore.AbelianHeights2.AlgebraicTools
