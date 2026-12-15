/- Reading edition
Defines a recursive growth hierarchy, bounded algebraic relations, generated fields,
relative degrees, and valuation models with algebraically independent coordinates and
prescribed residues.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.B.BoundedDynamicalOrbitIntersections
import P.AdditionalResults.A.AlgebraicNumbersRationalFunctionCurve
import P.AdditionalResults.B.BoundedPolynomialAlgebraicStatements
set_option autoImplicit false
open IntermediateField ArithmeticBackground SupportingFramework SupplementaryContext EffectiveAlgebra.Vojta
open Fintype (card)
open scoped Classical
noncomputable section
namespace BoundConditions

@[irreducible] def A : ℕ → ℕ → ℕ
  | 0 => fun x => SupplementaryConsequences.T 99 x
  | j + 1 => fun x => (A j)^[x + 99] x
def IsExceptionalNumber (g : ℕ) (a : AlgNumbers) : Prop := Exceptional2 g fun _ : Unit => a
def exceptionalField (g : ℕ) : IntermediateField ℚ AlgNumbers := adjoin ℚ {a | IsExceptionalNumber g a}
def BoundedAlgebraicPresentation {Ω τ : Type} [Field Ω] [Fintype τ] (y : τ → Ω) (g : ℕ) (u : Ω) : Prop := card τ ≤ g ∧ AlgOfSize2 g y u
def relativeAlgebraicClosureOfSet {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (s : Set Ω) : IntermediateField AlgNumbers Ω :=
  (algebraicClosure (adjoin AlgNumbers s) Ω).restrictScalars AlgNumbers
def degree4 (K : Type) {Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (u v : Ω) : ℕ := (minpoly K⟮u⟯ v).natDegree

structure SpecializationData (Ω τ : Type) [Field Ω] [Algebra AlgNumbers Ω] (G : ℕ) where
  y : τ → Ω
  ind : AlgebraicIndependent AlgNumbers y
  O : ValuationSubring Ω
  constantLift : ∀ c, algebraMap AlgNumbers Ω c ∈ O
  val : Ω → AlgNumbers
  spec : ∀ u c, O.valuation (u - algebraMap AlgNumbers Ω c) < 1 → val u = c
  pt : ∀ t, O.valuation (y t - algebraMap AlgNumbers Ω (val (y t))) < 1
  gen : ¬ Exceptional2 G fun t => val (y t)
def On2 (P : ∀ (Ω τ : Type) [Field Ω] [Algebra AlgNumbers Ω] [Fintype τ] (G : ℕ), SpecializationData Ω τ G → Prop) : Prop :=
  ∀ (Ω τ : Type) [Field Ω] [Algebra AlgNumbers Ω] [IsAlgClosed Ω] [Fintype τ] (G : ℕ) (M : SpecializationData Ω τ G), P Ω τ G M

section
variable {Ω τ : Type} [Field Ω] [Algebra AlgNumbers Ω] [Fintype τ] {G : ℕ} (M : SpecializationData Ω τ G)
def SpecializationData.HasSpecialization (u : Ω) : Prop := M.O.valuation (u - algebraMap AlgNumbers Ω (M.val u)) < 1
def SpecializationData.ht (u : Ω) : ℝ := affineHeight3 (M.val u)
end

end BoundConditions
