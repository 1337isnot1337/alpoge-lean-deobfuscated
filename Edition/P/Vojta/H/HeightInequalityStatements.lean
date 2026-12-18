/- Reading edition
States as propositions the root height bound, polynomial map height bound, subadditivity
and coordinate comparison of heights, Northcott finiteness for bounded height, and height
comparison of generators over a principal open.
Warnings: `NorthcottFinite2` and the namespace `Bounded2` have meaningless numeric
suffixes. The subadditivity statement is `NormalizedPointStatement`.
-/

module
public import P.AdditionalResults.P.PrincipalOpenSpecializationModels

@[expose] public section

namespace ArithmeticCore.V.Bounded2

open StatementData NumberField Height MvPolynomial Module

def RootHeightStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (α : F), p ≠ 0 → p.eval α = 0 →
    logHeight₁ α ≤ logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) + finrank ℚ F * Real.log 2

def PolynomialMapHeightBound : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → MvPolynomial ι ℚ) (D : ℕ), (∀ j, (a j).totalDegree ≤ D) →
    ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (r : ι → F),
      logHeight (fun j => aeval r (a j)) ≤ D * logHeight (fun o : Option ι => o.elim 1 r) + c * finrank ℚ F

def NormalizedPointStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {n : ℕ} (y : Fin (n + 1) → F), y 0 = 1 →
    logHeight y ≤ ∑ i, logHeight₁ (y i)

def CoordHeightLeHeight : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {n : ℕ} (y : Fin (n + 1) → F), y 0 = 1 →
    ∀ i, logHeight₁ (y i) ≤ logHeight y

def NorthcottFinite2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (B : ℝ),
    {y : Fin (n + 1) → F | y 0 = 1 ∧ logHeight y ≤ B}.Finite

def HeightComparisonOnOpen : Prop :=
  ∀ (P : Pair) {N : ℕ} (f : Fin (N + 1) → P.K), f 0 ≠ 0 →
    Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun i : Fin N => f i.succ / f 0)) P.K →
    ∃ (g : MvPolynomial (Fin (P.M + 1)) ℚ) (hf : ∀ i, f i ∈ P.adjoinCoordinatesAndInv g) (c c' : ℝ), aeval P.x g ≠ 0 ∧ 0 < c ∧
      ∀ (F : Type) [Field F] [NumberField F] (φ : P.adjoinCoordinatesAndInv g →ₐ[ℚ] F),
        logHeight (fun i => φ ⟨P.x i, P.coordinate_mem_space g i⟩) ≤
          c * logHeight (fun i => φ ⟨f i, hf i⟩) + c' * finrank ℚ F

end ArithmeticCore.V.Bounded2
