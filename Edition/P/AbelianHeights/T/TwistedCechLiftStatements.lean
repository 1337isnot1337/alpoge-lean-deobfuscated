/- Reading edition
Defines a twisted Čech differential using powers of commuting operators, multiplication by
variables on tensored quotients and graded images, then states existence of graded
resolutions and the transfer of lifting properties under base change.
-/

module
public import P.AbelianHeights.S.SupportedCokernelStatements
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

noncomputable section

universe u

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open MvPolynomial TensorProduct GradedFreeComplex

section Bounds21

variable {B C M : Type*} [CommRing B] [LinearOrder C] [AddCommGroup M] [Module B M]

def twistedCechDiff (y : C → Module.End B M) (N : ℕ) (c : Finset C → M) (J : Finset C) : M :=
  ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (y j ^ N) (c (J.erase j))

def opProduct (y : C → Module.End B M) (I : Finset C) : Module.End B M :=
  ((I.sort (· ≤ ·)).map y).prod

def CechCocycleIsCoboundary (y : C → Module.End B M) (ℳ : ℕ → Submodule B M) (q m : ℕ) : Prop :=
  ∀ (N : ℕ) (c : Finset C → M), (∀ I, I.card = q → c I ∈ ℳ (m + q * N)) →
    (∀ J, J.card = q + 1 → ∃ N', (opProduct y J ^ N') (twistedCechDiff y N c J) = 0) →
    ∃ (N' : ℕ) (b : Finset C → M), (∀ I, I.card + 1 = q → b I ∈ ℳ (m + I.card * (N + N'))) ∧
      ∀ I, I.card = q → (opProduct y I ^ N') (c I) = twistedCechDiff y (N + N') b I

end Bounds21

def mulVarTensor {C B : Type*} [CommRing B] (𝔞 : Ideal (MvPolynomial C B)) (P : Type*)
    [AddCommGroup P] [Module B P] (c : C) : Module.End B ((MvPolynomial C B ⧸ 𝔞) ⊗[B] P) :=
  (LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))).rTensor P

def gradedImageTensor {C B : Type*} [CommRing B] (𝔞 : Ideal (MvPolynomial C B)) (P : Type*)
    [AddCommGroup P] [Module B P] (m : ℕ) : Submodule B ((MvPolynomial C B ⧸ 𝔞) ⊗[B] P) :=
  LinearMap.range (((Ideal.Quotient.mkₐ B 𝔞).toLinearMap ∘ₗ
    (homogeneousSubmodule C B m).subtype).rTensor P)

def EventualCechLiftOfFlat : Prop :=
  ∀ (B C : Type) [CommRing B] [IsNoetherianRing B] [Fintype C] [LinearOrder C]
    (𝔞 : Ideal (MvPolynomial C B)), (∀ G ∈ 𝔞, ∀ m, homogeneousComponent m G ∈ 𝔞) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∃ n₀ : ℕ, ∀ (B' ν : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ ≤ m →
      CechCocycleIsCoboundary (mulVarTensor 𝔞 (ν →₀ B')) (gradedImageTensor 𝔞 (ν →₀ B')) q m

def ExistsGradedResolution : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (𝔞 : Ideal (MvPolynomial ι B)),
    (∀ G ∈ 𝔞, ∀ m, homogeneousComponent m G ∈ 𝔞) →
    ∃ C : GradedFreeComplex ι B, C.rank 0 = 1 ∧ (∀ k, C.twist 0 k = 0) ∧
      (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) ∧
      ∀ j d₀, C.isExactAbove j d₀

def ResolutionExistenceReduction : Prop := GradedResolutionExists.{u} → ExistsGradedResolution.{u}

def PresentationBaseChange : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] (φ : B →+* B') (C : GradedFreeComplex ι B)
    (𝔞 : Ideal (MvPolynomial ι B)),
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    ∀ v : Fin (C.rank 0) → MvPolynomial ι B',
      (∃ u, ((C.baseChange2 φ).diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞.map (MvPolynomial.map φ)

def CechLiftFromResolution : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : GradedFreeComplex ι B)
    (𝔞 : Ideal (MvPolynomial ι B)), C.rank 0 = 1 → (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    ∀ q m : ℕ, C.hasCechLift 0 q m →
      CechCocycleIsCoboundary (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c)))
        (fun m => LinearMap.range ((Ideal.Quotient.mkₐ B 𝔞).toLinearMap ∘ₗ
          (homogeneousSubmodule ι B m).subtype)) q m

def CechLiftTensorTransfer : Prop :=
  ∀ (ι B B' ν : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] [CommRing B'] [Algebra B B']
    (𝔞 : Ideal (MvPolynomial ι B)) (q m : ℕ),
    CechCocycleIsCoboundary (fun c => LinearMap.mulLeft B'
        (Ideal.Quotient.mk (𝔞.map (MvPolynomial.map (algebraMap B B'))) (X c)))
      (fun m => LinearMap.range
        ((Ideal.Quotient.mkₐ B' (𝔞.map (MvPolynomial.map (algebraMap B B')))).toLinearMap ∘ₗ
          (homogeneousSubmodule ι B' m).subtype)) q m →
    CechCocycleIsCoboundary (mulVarTensor 𝔞 (ν →₀ B')) (gradedImageTensor 𝔞 (ν →₀ B')) q m

def CechLiftEmptyVariables : Prop :=
  ∀ (ι B B' ν : Type u) [LinearOrder ι] [IsEmpty ι] [CommRing B] [CommRing B'] [Algebra B B']
    (𝔞 : Ideal (MvPolynomial ι B)) (q m : ℕ), 1 ≤ m →
    CechCocycleIsCoboundary (mulVarTensor 𝔞 (ν →₀ B')) (gradedImageTensor 𝔞 (ν →₀ B')) q m

end ArithmeticCore.AbelianHeights2.AlgebraicTools
