import P.M71008
import P.M52671
import P.M58801

/-!
# The vanishing test in prime selection

Project 11, P.M56484. To read the part used for rational abc, start with
`PrimeSelectionBound` and follow `nullFiltration` back to `relationSpace`.
The selection statement asks for one prime p > k avoiding M at which every
polynomial in the final submodule vanishes at the integer Witt point.

The first half records a separate language of lattice expressions and rules
used to prove the bound. The last definition gives the number-field version.
These are definitions and propositions. This module does not prove that a
suitable prime exists.
-/

open scoped NNReal BigOperators
open MvPolynomial
noncomputable section
namespace RationalAbcReading.Original.Vanishing

open w357961.w560388 renaming
  w689164 → LatticeExpression,
  w850890 → dimensionGain
open w357961.w560388.w689164 renaming
  v350108 → joinExpressions,
  v783589 → everyAtom
open w357961.w560388.w779380 renaming
  w756867 → atomCount
open w357961.w080701 renaming
  w702044 → ResidueClosure
open w357961.w560388.w846893 renaming
  w461399 → TruncatedDual,
  w181772 → truncatedAnnihilator,
  w084218 → translatedWeightAbove,
  w664217 → integerWittPoint,
  w502878 → indicatorWeight,
  w240864 → weightBelow,
  w300491 → WittFamily,
  v129527 → WittCoordinatePolynomial,
  w360719 → weightAtLeast,
  w271546 → weightAtMost,
  ev → evalWitt,
  w317477 → wittVariables,
  w199037 → frobeniusLift

-- Project 11 · P.M56484 · lines 13–26
def integerLogHeight (x : ℤ) : ℝ := Real.log (max 1 |(x : ℝ)|)

-- A point constraint singles out a point, coordinates and a threshold.
-- A weight constraint uses a nonnegative weight for each coordinate.
inductive Constraint (ι V : Type)
  | atPoint (z : V) (T : Finset ι) (θ : ℝ)
  | weightCut (ω : ι → ℝ≥0) (γ : ℝ)

namespace Constraint
variable {ι V : Type}

def withinBounds (k : ℕ) : Constraint ι V → Prop
  | .atPoint _ T θ => T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ k
  | .weightCut ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ k

def supportedOn (A : Set V) : Constraint ι V → Prop
  | .atPoint z _ _ => z ∈ A
  | .weightCut _ _ => True
end Constraint

-- Project 11 · P.M56484 · lines 28–35
-- Both constraints give subspaces in the dual of the polynomials of
-- weight below N. The first uses a translation to the chosen point.
section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)

def constraintSpace : Constraint ι V → Submodule (ResidueClosure p) (TruncatedDual p dep (ResidueClosure p) N)
  | .atPoint z T θ => truncatedAnnihilator p dep _ N
      (translatedWeightAbove dep _ (integerWittPoint p _ (y z)) (indicatorWeight T) (θ * N))
  | .weightCut ω γ => truncatedAnnihilator p dep _ N (weightBelow p dep _ (fun l => (ω l : ℝ)) (γ * N))

-- Normalize dim(A + B) − dim B by the dimension of the whole dual.
-- The order matters because this measures how much A adds to B.
def relativeDimensionGain (x x' : LatticeExpression (Constraint ι V)) : ℝ :=
  dimensionGain (x.eval (constraintSpace p dep N y)) (x'.eval (constraintSpace p dep N y)) /
    Module.finrank (ResidueClosure p) (TruncatedDual p dep (ResidueClosure p) N)
end

-- Project 11 · P.M56484 · lines 37–50
structure RulePiece (ι V : Type) where
  ϖ : ι
  g : ℝ
  P : LatticeExpression (Constraint ι V)

structure Rule (ι V : Type) where
  z : V
  T : Finset ι
  θ : ℝ
  ω : ι → ℝ≥0
  γ : ℝ
  pieces : List (RulePiece ι V)

-- The rule starts with a point constraint. Its target joins the weight cut
-- with one intersection for each piece. The point o is the chosen origin.
def Rule.source {ι V : Type} (r : Rule ι V) : LatticeExpression (Constraint ι V) := .atom (.atPoint r.z r.T r.θ)

def Rule.target {ι V : Type} (o : V) (r : Rule ι V) : LatticeExpression (Constraint ι V) :=
  joinExpressions (.atom (.weightCut r.ω r.γ)) (r.pieces.map fun f => f.P ⊓ .atom (.atPoint o {f.ϖ} (f.g + r.θ)))

-- Project 11 · P.M56484 · lines 52–76
structure RuleSystem : Type 1 where
  ι : Type
  V : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  k : ℕ
  n : ℕ
  dep : ι → ℕ
  τ : ι → ℝ≥0
  o : V
  small : Set V
  rules : List (Rule ι V)

attribute [instance] RuleSystem.fin RuleSystem.dec

namespace RuleSystem
variable (T : RuleSystem)

-- The same budget k controls the dimensions, thresholds and total number
-- of atoms in the targets of the rules.
structure Admissible : Prop where
  card : Fintype.card T.ι ≤ T.k ∧ T.n ≤ T.k ∧ 0 < T.k
  ne : Nonempty T.ι
  dep : ∀ l, 0 < T.dep l ∧ T.dep l ≤ T.n
  tau : ∀ l, 2 / (T.k : ℝ) ≤ T.τ l ∧ (T.τ l : ℝ) ≤ 2 - 1 / T.k
  zero : T.o ∈ T.small
  size : (T.rules.map fun r => atomCount (r.target T.o)).sum ≤ T.k
  rule : ∀ r ∈ T.rules,
    everyAtom (Constraint.withinBounds T.k) r.source ∧
    everyAtom (fun a => Constraint.withinBounds T.k a ∧ Constraint.supportedOn T.small a) (r.target T.o) ∧
    ∀ f ∈ r.pieces, T.dep f.ϖ = 1 ∧ 0 ≤ f.g
end RuleSystem

-- Project 11 · P.M56484 · lines 78–87
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)

-- Substitute the relations into polynomials of weight between 1 and k.
def relationSpace (r : WittFamily p κ (WittCoordinatePolynomial K fun _ : ι => n)) :
    Submodule K (WittCoordinatePolynomial K fun _ : ι => n) :=
  (weightAtLeast p (fun _ : κ => n) K 1 1 ⊓ weightAtMost p (fun _ : κ => n) K 1 k).map
    (evalWitt K (fun _ : κ => n) r).toLinearMap

-- Start with the zero space. At step j take the sum with a space cut out
-- by two upper weight bounds and one membership test for every f.
-- Each test allows multiples of U j f, relations and earlier elements,
-- with multipliers of weight at most k.
def nullFiltration (r : WittFamily p κ (WittCoordinatePolynomial K fun _ : ι => n))
    (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → WittCoordinatePolynomial K fun _ : ι => n) :
    ℕ → Submodule K (WittCoordinatePolynomial K fun _ : ι => n)
  | 0 => ⊥
  | j + 1 => nullFiltration r τ γ U j ⊔ weightAtMost p _ K 1 k ⊓ weightAtMost p _ K τ (γ j) ⊓
      ⨅ f, (Submodule.span K {U j f} ⊔ relationSpace p K n k r ⊔ nullFiltration r τ γ U j) * weightAtMost p _ K 1 k
end

-- Project 11 · P.M56484 · lines 88–101
def PolynomialBound {ι : Type} (k Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) : Prop :=
  F.totalDegree ≤ k ∧ ∀ a, Q * integerLogHeight (F.coeff a) ≤ J

-- The polynomials ρ vanish at z. At each stage, the values of the factors
-- u are positive and pairwise coprime. Their weighted logarithms must
-- clear the threshold γ j by at least 1/k.
def PrimeSelectionBound (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, integerLogHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ i, PolynomialBound k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, PolynomialBound k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        integerLogHeight (eval z (u j f)) ≤ J / 4) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (integerLogHeight (eval z (u j f)) / J)) →
    M ≠ 0 → integerLogHeight M ≤ k * J →
    -- A single prime must work for all polynomials in the terminal space.
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ nullFiltration p (ResidueClosure p) n k
        (fun i => aeval (wittVariables p (fun _ : ι => n) (ResidueClosure p)) (ρ i)) τ γ
        (fun j f => frobeniusLift p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        evalWitt (ResidueClosure p) (fun _ : ι => n) (integerWittPoint p (ResidueClosure p) z) F = 0

-- Project 11 · P.M56484 · lines 103–119
-- Over a field of degree d the point has d Witt images per coordinate.
-- Their product must agree with the norm on every algebraic integer.
open NumberField in
def NumberFieldPrimeSelectionBound (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ integerLogHeight (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (integerLogHeight (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → integerLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResidueClosure p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResidueClosure p))) ∧
      ∀ G ∈ nullFiltration (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResidueClosure p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => wittVariables p (fun _ : ι × Fin d => n) (ResidueClosure p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, frobeniusLift p _ _ (X (u j, i))) ^ g j) s,
        evalWitt (ResidueClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end RationalAbcReading.Original.Vanishing

end
