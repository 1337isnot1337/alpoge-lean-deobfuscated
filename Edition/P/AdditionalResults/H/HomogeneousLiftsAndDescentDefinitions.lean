/- Reading edition
Defines nondegenerate homogeneous self-maps, coefficient support in subfields, conjugate
descent, lifts to transcendental extensions, and the propositions about periodic points
and Galois-compatible coordinates.
-/

import P.AdditionalResults.P.PolarizedDynamicalSystemDefinitions
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.ThetaHeights
open MvPolynomial IntermediateField Matrix BoundContext
noncomputable section

variable {k ι τ Ω : Type} [Field k] [Fintype ι] [DecidableEq ι] [Field Ω] [Algebra k Ω]

structure HomogeneousSelfMap (d : ℕ) (F : ι → MvPolynomial ι k) : Prop where
  two : 2 ≤ d
  hom : ∀ i, (F i).IsHomogeneous d
  hSolutions : ∀ y : ι → k, (∀ i, eval y (F i) = 0) → y = 0
def weightedCopies (F : ι → MvPolynomial ι k) (y : ι → k) : ι → k := fun i => eval y (F i)
def Support2 (k₀ : Subfield k) (P : MvPolynomial τ k) : Prop := ∀ α, P.coeff α ∈ k₀
def IsRelAlgClosed2 (k₀ : Subfield k) : Prop := ∀ c : k, IsAlgebraic k₀ c → c ∈ k₀
def ConjugateDefinedOver (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) : Prop := ∃ (g : Matrix ι ι k) (G : ι → MvPolynomial ι k),
  g.det ≠ 0 ∧ HomogeneousSelfMap d G ∧ (∀ i, Support2 k₀ (G i)) ∧ ∀ y, weightedCopies F (g *ᵥ y) = g *ᵥ weightedCopies G y
def SpecializationProperty (k₀ : Subfield k) (w : τ → Ω) : Prop := ∀ P Q : MvPolynomial τ k, aeval w P = 0 → aeval w Q ≠ 0 →
  ∃ a : τ → k, (∀ i, a i ∈ k₀) ∧ eval a P = 0 ∧ eval a Q ≠ 0
structure Lift (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) : Prop where
  ind : AlgebraicIndependent k x
  alg : ∀ a : Ω, IsAlgebraic (adjoin k (Set.range x)) a
  app : ∀ i, φ (x i) = aeval x (F i)
def CancelsOnSteps (k : Type) [Field k] [Algebra k Ω] (v : τ → Ω) (ψ : Ω → Ω) : Prop := ∀ i, ∃ (j : τ) (c : k), ψ (v i) = c • v j

def PeriodicPointsDense : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [Fintype ι] (d : ℕ) (F : ι → MvPolynomial ι k), HomogeneousSelfMap d F →
  ∀ q : MvPolynomial ι k, q ≠ 0 → ∃ y a b, b < a ∧ (weightedCopies F)^[a] y = (weightedCopies F)^[b] y ∧ eval y q ≠ 0
def LiftDescentStatement : Prop := ∀ (k ι τ Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field Ω]
  [IsAlgClosed Ω] [Algebra k Ω] (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) (v : τ → Ω),
  IsRelAlgClosed2 k₀ → HomogeneousSelfMap d F → Lift F x φ → (∀ r ∈ embed2 x, IsAlgebraic (adjoin k (Set.range v)) r) → SpecializationProperty k₀ (Sum.elim v (φ ∘ v)) →
  ConjugateDefinedOver k₀ d F
def TranscendentalOrbitStatement : Prop := ∀ (k ι τ Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field Ω]
  [IsAlgClosed Ω] [Algebra k Ω] (k₀ : Subfield k) (d : ℕ) (F : ι → MvPolynomial ι k) (x : ι → Ω) (φ : Ω →ₐ[k] Ω) (v : τ → Ω),
  IsRelAlgClosed2 k₀ → HomogeneousSelfMap d F → Lift F x φ → (∀ r ∈ embed2 x, IsAlgebraic (adjoin k (Set.range v)) r) → SpecializationProperty k₀ v → CancelsOnSteps k v φ →
  translateWitt k (Set.range v) ≤ 2 → (∃ s : Fin 3 → τ, (∀ i, v (s i) ≠ 0) ∧ ∀ (n : Fin 3 → ℤ) (c : k),
    ∏ i, v (s i) ^ n i = algebraMap k Ω c → n = 0) →
  ConjugateDefinedOver k₀ d F ∨ ∃ u ∈ adjoin k (Set.range v), Transcendental k u ∧ IsAlgebraic k⟮u⟯ (φ u) ∧ ∀ (ψ : Ω ≃+* Ω) (otherProfile : k ≃+* k),
    (∀ c, ψ (algebraMap k Ω c) = algebraMap k Ω (otherProfile c)) → CancelsOnSteps k v ψ → IsAlgebraic k⟮u⟯ (ψ u)
def PrimeDivisorDescent : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] (k₀ : Subfield k) (q : MvPolynomial ι k),
  IsRelAlgClosed2 k₀ → Prime q → ((∃ r, r ≠ 0 ∧ Support2 k₀ r ∧ q ∣ r) ∨ ∃ d F, HomogeneousSelfMap d F ∧ (∀ i, Support2 k₀ (F i)) ∧ q ∣ bind₁ F q) →
  ∃ c : k, c ≠ 0 ∧ Support2 k₀ (c • q)
def IterateDescentStatement : Prop := ∀ (k ι : Type) [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] (k₀ : Subfield k)
  (d e l : ℕ) (F G : ι → MvPolynomial ι k), IsRelAlgClosed2 k₀ → HomogeneousSelfMap d F → 0 < l → weightedCopies G = (weightedCopies F)^[l] → ConjugateDefinedOver k₀ e G → ConjugateDefinedOver k₀ d F

end
end SupplementaryConditions.ThetaHeights
