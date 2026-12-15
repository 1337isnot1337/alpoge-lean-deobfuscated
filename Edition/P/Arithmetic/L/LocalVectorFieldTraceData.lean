/- Reading edition
Defines twisted Laurent coefficients, Lie derivative action on n-differentials, pole
conditions on derivations, reduced data on nodal curve components, integrality conditions
and rational slope approximation for valuations.
-/

import P.Arithmetic.T.TateTraceAndLaurentCoordinates
import P.Arithmetic.F.FrameDerivationAtUniformizer
import P.Arithmetic.S.SemistableModelAxiomPackage

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open Module
open scoped NNReal Classical

section PlaneCurveData
variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F) {r : ℕ}

def differentialCoeff (n : ℤ) (z : F) (P : Place5 k F) (i : ℤ) (q : F) : k := P.laurentCoeff z i (q / X.D z ^ n)

def weightedLieDerivative (n : ℤ) (a : Derivation ℤ F F) (q : F) : F := a q + n * X.D (a X.x) * q

def scaledDerivation2 (f : F) : Derivation ℤ F F := f • X.D.restrictScalars ℤ

def DerivationLocalBound (a : Derivation ℤ F F) (D : Finset (Place5 k F)) (z : Place5 k F → F) (N : ℕ) : Prop :=
  (∀ P ∈ D, P.order3 (z P) = 1 ∧ P.OrderAtLeast3 (1 - N) (a (z P))) ∧ ∀ P ∉ D, P.OrderAtLeast3 0 (a P.uniformizer5)

def IsPrincipalPartFamily (n : ℤ) (P : Place5 k F) (z : F) (e : ℕ → F) : Prop :=
  ∀ j : ℕ, e j ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧ ∀ i, differentialCoeff X n z P (negativeSucc i) (e j) = if i = j then 1 else 0

def IsLocalTraceValue (n : ℤ) (a : Derivation ℤ F F) (D : Finset (Place5 k F)) (z : Place5 k F → F) (N : ℕ)
    (e : Place5 k F → ℕ → F) (q : Fin r → F) (τ : k) : Prop :=
  IsTraceDecomposition (fun P => differentialCoeff X n (z P) P) (weightedLieDerivative X n a) n (fun P => P.laurentCoeff (z P) 1 (a (z P))) D N e q τ

def HasWitness (n : ℤ) (a : Derivation ℤ F F) (D : Finset (Place5 k F)) (z : Place5 k F → F) (N : ℕ) (q : Fin r → F)
    (τ : k) : Prop := ∃ e, (∀ P ∈ D, IsPrincipalPartFamily X n P (z P) (e P)) ∧ IsLocalTraceValue X n a D z N e q τ

end PlaneCurveData

section GluingAndGenusBound
variable {L ι : Type} [Field L] (S : NodalConfiguration L) {r : ℕ}

def reducedLieAction (n : ℤ) (f q : ∀ i, S.K i) : ∀ i, S.K i := fun i => weightedLieDerivative (S.X i) n (scaledDerivation2 (S.X i) (f i)) (q i)

def reducedPolarCoeff (n : ℤ) (z : ∀ β : S.ComponentPlace, S.K β.1) (β : S.ComponentPlace) (i : ℤ) (q : ∀ i, S.K i) : L :=
  differentialCoeff (S.X β.1) n (z β) β.2 i (q β.1)

def linearParameterCoeff (f : ∀ i, S.K i) (z : ∀ β : S.ComponentPlace, S.K β.1) (β : S.ComponentPlace) : L := β.2.laurentCoeff (z β) 1 (f β.1 * (S.X β.1).D (z β))

def IsSeparatingComponentCover (π : ι → S.ComponentPlace) (D : Finset ι) : Prop :=
  Set.InjOn π D ∧ (∀ x ∈ D, π x ∉ S.nodeSupport2) ∧ ∀ i, ∃ x ∈ D, (π x).1 = i

def ReducedPoleConditions (f : ∀ i, S.K i) (π : ι → S.ComponentPlace) (D : Finset ι) (z : ∀ β : S.ComponentPlace, S.K β.1) (N : ℕ) : Prop :=
  ∀ β : S.ComponentPlace, β.2.order3 (z β) = 1 ∧
    β.2.OrderAtLeast3 (if β ∈ D.image π then 1 - N else if β ∈ S.nodeSupport2 then 1 else 0) (f β.1 * (S.X β.1).D (z β))

def IsReducedDualBasis (n : ℤ) (β : S.ComponentPlace) (z : ∀ β : S.ComponentPlace, S.K β.1) (e : ℕ → ∀ i, S.K i) : Prop :=
  ∀ j : ℕ, e j ∈ S.gluedDifferentials n (Pi.single β.1 (Finsupp.single β.2 ((j : ℤ) + 1))) ∧
    ∀ i, reducedPolarCoeff S n z β (negativeSucc i) (e j) = if i = j then 1 else 0

def IsReducedTraceValue (n : ℤ) (f : ∀ i, S.K i) (π : ι → S.ComponentPlace) (D : Finset ι) (z : ∀ β : S.ComponentPlace, S.K β.1) (N : ℕ)
    (e : ι → ℕ → ∀ i, S.K i) (q : Fin r → ∀ i, S.K i) (τ : L) : Prop :=
  IsTraceDecomposition (fun x => reducedPolarCoeff S n z (π x)) (reducedLieAction S n f) n (fun x => linearParameterCoeff S f z (π x)) D N e q τ

end GluingAndGenusBound

section Model
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S)

def centeredParameter2 (x : Place5 Ω F) : F := M.par (M.sp x) - algebraMap Ω F (x.val (M.par (M.sp x)))

def reducedParameter (β : S.ComponentPlace) : S.K β.1 := M.red β.1 (M.par β)

def reducedVectorCoeff (a : Derivation ℤ F F) (i : S.ι) : S.K i := M.red i (a (M.z i))

def IsNodeSmoothing (β : S.ComponentPlace) (c : Ω) : Prop := M.par β * M.par (S.other4 β) = algebraMap Ω F c

def IsLogBounded (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) : Prop := ∀ c, b (d c) ≤ b c

variable (L) in
def Flat (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) : Prop := ∀ c : L, b (d (algebraMap L Ω c)) < 1

structure Integral (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F) (D : Finset (Place5 Ω F))
    (N : ℕ) : Prop where
  log : IsLogBounded b d
  lift : ExtendsDerivation d a
  marks : IsSeparatingComponentCover S M.sp D
  finite_poles2 : DerivationLocalBound a D (centeredParameter2 M) N
  size : ∀ i, M.v i (a (M.z i)) ≤ 1

def LocalCondition2 (b : Valuation Ω ℝ≥0) (c : Ω) (l : L) : Prop := b (c - algebraMap L Ω l) < 1

def IsSlopeApprox {t : Ω} (b : NormalizedPlace L t) (τ : Ω) (ρ : ℚ) : Prop := (size2 (b.1 t) = -1 → b.1 (-t * τ - ρ) < 1) ∧
  ∀ c : L, size2 (b.1 (t - algebraMap L Ω c)) = 1 → b.1 ((t - algebraMap L Ω c) * τ - ρ) < 1

end Model

def forAllCurveFunctionFields (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F], Frame k F → Prop) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F), p k F X

end ArithmeticCore.ValuedFunctionFields.Conjugation
