/- Reading edition
Defines a field-theoretic general type condition and formulates conjectures about marked
dynamical systems, their fields of moduli, and bounded-degree subfields.
-/

import P.AdditionalResults.C.CriticalHeightMorphismConjectures

set_option autoImplicit false
noncomputable section
namespace GT
open MvPolynomial Coordinates4 DynamicalHeights

section forms2
variable (k K : Type) [Field k] [Field K] [Algebra k K]
variable {k K} in
def Regular2 {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m
def GeneralType2 : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ Regular2 D m g ∧ ∀ i, Regular2 D m (g * z i)
end forms2

section specializationPoints
variable {Ω : Type} [Field Ω] {N d n : ℕ}
def ProjectivelyEquivalent (x y : Fin (N + 1) → Ω) : Prop := ∃ c : Ω, c ≠ 0 ∧ x = c • y
abbrev CoordinateFamily (N d n : ℕ) (Ω : Type) : Type := CoeffIndex3 N d ⊕ Fin n × Fin (N + 1) → Ω
def CoordinateFamily.f (p : CoordinateFamily N d n Ω) : CoeffIndex3 N d → Ω := fun i => p (.inl i)
def CoordinateFamily.γ (p : CoordinateFamily N d n Ω) (v : Fin n) : Fin (N + 1) → Ω := fun i => p (.inr (v, i))
def specializationPoints (N d : ℕ) (Ω : Type) [Field Ω] (Φ : Fin n → Fin n) : Set (CoordinateFamily N d n Ω) :=
  {p | p.f ∈ nondegenerateMaps N d Ω ∧ (∀ v, p.γ v ≠ 0) ∧ (∀ v w, ProjectivelyEquivalent (p.γ v) (p.γ w) → v = w) ∧ ∀ v, ProjectivelyEquivalent (map_mem2 p.f (p.γ v)) (p.γ (Φ v))}
def isAut_unipotent_real (Φ : Fin n → Fin n) : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {α | ∀ v, α (Φ v) = Φ (α v)}
def ConjugateUpToRelabeling (A : Subgroup (Equiv.Perm (Fin n))) (p q : CoordinateFamily N d n Ω) : Prop :=
  ∃ α ∈ A, ∃ g : (Fin (N + 1) → Ω) ≃ₗ[Ω] (Fin (N + 1) → Ω),
    (∀ x, map_mem2 q.f (g x) = g (map_mem2 p.f x)) ∧ ∀ v, ProjectivelyEquivalent (q.γ v) (g (p.γ (α v)))
variable (k : Type) [Field k] [Algebra k Ω]
def exists_independent_annihilator_tuple (A : Subgroup (Equiv.Perm (Fin n))) (p : CoordinateFamily N d n Ω) : IntermediateField k Ω :=
  IntermediateField.fixedField (Subgroup.closure {σ : Ω ≃ₐ[k] Ω | ConjugateUpToRelabeling A p (σ ∘ p)})
def IsGenericPoint4 (Φ : Fin n → Fin n) (p : CoordinateFamily N d n Ω) : Prop :=
  p ∈ specializationPoints N d Ω Φ ∧ ∀ P, aeval p P = 0 ↔ ∀ q ∈ specializationPoints N d k Φ, eval q P = 0
def GeneralTypeOfManySmallOrbits (C μ : ℕ) (f : CoeffIndex3 N d → Ω) : Prop :=
  ∀ (n : ℕ) (Φ : Fin n → Fin n), ∀ A ≤ isAut_unipotent_real Φ, C ≤ {v : Fin n | (MulAction.orbit A v).ncard ≤ μ}.ncard →
    ∀ p ∈ specializationPoints N d Ω Φ, p.f = f → ∀ K ≤ exists_independent_annihilator_tuple k A p, K.relfinrank (exists_independent_annihilator_tuple k A p) ∈ Set.Icc 1 μ → GeneralType2 k K
end specializationPoints

def ForAllAlgClosedCharZeroExtensions (p : ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], Prop) : Prop :=
  ∀ (k Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω], p k Ω

def PortraitIrreducibilityAndGenericity : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d n : ℕ) (Φ : Fin n → Fin n), 1 ≤ N → 2 ≤ d →
  (specializationPoints N d k Φ).Nonempty → Irred2 (specializationPoints N d k Φ) (specializationPoints N d k Φ) ∧
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (p : CoordinateFamily N d n Ω), IsGenericPoint4 k Φ p ∧ AlgebraicIndependent k p.f
def MarkedModuliGeneralTypeAndDimension : Prop := ∀ N d, 1 ≤ N → 2 ≤ d → ∃ C, ForAllAlgClosedCharZeroExtensions fun k Ω _ _ _ => ∀ n ≥ C, ∀ (Φ : Fin n → Fin n) (p : CoordinateFamily N d n Ω),
  IsGenericPoint4 k Φ p → GeneralType2 k (exists_independent_annihilator_tuple k ⊥ p) ∧ Algebra.trdeg k (exists_independent_annihilator_tuple k ⊥ p) + (N + 1) ^ 2 = Fintype.card (CoeffIndex3 N d)
def LargeNonGeneralTypeUnmarkedModuli : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d C : ℕ), 1 ≤ N → 2 ≤ d →
  ∃ n ≥ C, ∃ (Φ : Fin n → Fin n) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (p : CoordinateFamily N d n Ω),
    IsGenericPoint4 k Φ p ∧ (exists_independent_annihilator_tuple k (isAut_unipotent_real Φ) p).FG ∧ ¬ GeneralType2 k (exists_independent_annihilator_tuple k (isAut_unipotent_real Φ) p)
def Hyperbolic2 : Prop := ∀ N d μ, 1 ≤ N → 2 ≤ d → ∃ (C : ℕ) (Ψ : MvPolynomial (CoeffIndex3 N d) ℤ), Ψ ≠ 0 ∧
  ForAllAlgClosedCharZeroExtensions fun k Ω _ _ _ => ∀ f : CoeffIndex3 N d → Ω, aeval f Ψ ≠ 0 → GeneralTypeOfManySmallOrbits k C μ f
def ProjectiveLineOutsideQuarticException : Prop := ∀ d μ, 2 ≤ d → ∃ C, ForAllAlgClosedCharZeroExtensions fun k Ω _ _ _ => ∀ f : CoeffIndex3 1 d → Ω, ¬ isLattesLike f → GeneralTypeOfManySmallOrbits k C μ f
def UniformBoundConjecture : Prop := ∀ d μ, 2 ≤ d → ∃ C, ForAllAlgClosedCharZeroExtensions fun k Ω _ _ _ => ∀ f : CoeffIndex3 1 d → Ω, GeneralTypeOfManySmallOrbits k C μ f
def HyperellipticGeneralTypeCriterion : Prop := ForAllAlgClosedCharZeroExtensions fun k Ω _ _ _ => ∀ (q : Polynomial k) (x y : Ω), Squarefree q → Transcendental k x →
  y ^ 2 = Polynomial.aeval x q → (GeneralType2 k (IntermediateField.adjoin k {x, y}) ↔ 5 ≤ q.natDegree)

def Quantitative2 : Prop := PortraitIrreducibilityAndGenericity ∧ MarkedModuliGeneralTypeAndDimension ∧ LargeNonGeneralTypeUnmarkedModuli ∧ Hyperbolic2 ∧ ProjectiveLineOutsideQuarticException

end GT
