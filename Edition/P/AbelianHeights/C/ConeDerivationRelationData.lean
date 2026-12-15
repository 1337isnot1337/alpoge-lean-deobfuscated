/- Reading edition
Defines derivation data on a cone with Cramer, symmetry and flatness identities,
coefficient heights and determinant constructions, and characteristic p linear relation
systems whose validity and independence give exchange and growth conditions.
-/

module
public import P.AbelianHeights.E.EffectiveThetaConeAndFrameBounds
public import P.AbelianHeights.T.TwistedPDerivations
public import P.Arithmetic.E.EffectivePolynomialAlgebraFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module Fintype Matrix

structure ConePolynomialData (𝒞 : Cone) (g : ℕ) where
  E : Type
  [fintype : Fintype E]
  [decEq : DecidableEq E]
  D : (Fin g → E) → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ
  R : 𝒞.θ → E → E → 𝒞.θ → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ
  U : 𝒞.A → MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ

attribute [instance] ConePolynomialData.fintype ConePolynomialData.decEq

def coefficientLogHeight {σ F : Type} [Field F] [NumberField F] (ψ : MvPolynomial σ F) : ℝ :=
  logHeight fun m : ψ.support => ψ.coeff m

def HomogeneousSubstitutionHeightLowerBound {E F : Type} [Fintype E] [Field F] [NumberField F] {g : ℕ} (H : E → Fin g → F) (D : ℕ) (A : ℝ) : Prop :=
  ∀ Ψ : MvPolynomial (Fin (4 * g ^ 4) × Fin g) F, Ψ ≠ 0 → Ψ.IsHomogeneous D → A ≤ coefficientLogHeight
    (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ : MvPolynomial (Fin (4 * g ^ 4) × E) F)

def auxiliaryValue2 {θ τ F : Type} [Fintype τ] [DecidableEq τ] [CommRing F] (y : θ → F) (v : τ → θ → F) (I : Option τ → θ) : F :=
  (Matrix.of fun s t : Option τ => s.elim y v (I t)).det

def minorDet {E κ F : Type} [CommRing F] {k : ℕ} (N : E → κ → F) (col : Fin k → κ) (row : Fin k → E) : F :=
  (Matrix.of fun i j => N (row i) (col j)).det

def IsConeDerivation (p : ℕ) {ι S : Type} [CommRing S] (I : Ideal (MvPolynomial ι ℤ)) (x : ι → S)
    (δ : MvPolynomial ι ℤ → S) : Prop :=
  SlotRelation.IsPDerivation p (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom 1 δ ∧ ∀ G ∈ I, δ G = 0

namespace ConePolynomialData
variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialData 𝒞 g) {S : Type} [CommRing S]

def InOpenLocus (x : 𝒞.θ ⊕ 𝒞.η → S) : Prop := (∀ G ∈ 𝒞.I, aeval x G = 0) ∧ ∃ α, IsUnit (aeval x (𝓗.U α))

variable (𝒞) in
def IsConeTangent (x v : 𝒞.θ ⊕ 𝒞.η → S) : Prop := ∀ G ∈ 𝒞.I, ∑ l, v l * aeval x (pderiv l G) = 0

def relationPairing (x : 𝒞.θ ⊕ 𝒞.η → S) (a : 𝒞.θ) (v : 𝒞.θ ⊕ 𝒞.η → S) (e e' : 𝓗.E) : S :=
  ∑ c, aeval x (𝓗.R a e e' c) * v (.inl c)

def coordinate8 (x : 𝒞.θ ⊕ 𝒞.η → S) (E₀ : Fin g → 𝓗.E) (e : 𝓗.E) (j : Fin g) : S :=
  aeval x (𝓗.D (Function.update E₀ j e))

structure Sized2 (s : ℕ) : Prop where
  baseLe3 : card (𝒞.θ ⊕ 𝒞.η) + card 𝒞.Φ + card 𝓗.E + g + 𝒞.k₁ ≤ s
  forms2 : (∀ f, Bounded2 s (𝒞.W f)) ∧ (∀ E, Bounded2 s (𝓗.D E)) ∧ (∀ a e e' c, Bounded2 s (𝓗.R a e e' c)) ∧
    ∀ α, Bounded2 s (𝓗.U α)
  generated : Specialization12.BoundedGeneratorsAfterInvertingFactorial s 𝒞.I
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ UnivariateCoefficientBound s q ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I

def BoxEstimates : Prop := ∀ (F : Type) [Field F] [CharZero F] (x : 𝒞.θ ⊕ 𝒞.η → F), 𝓗.InOpenLocus x →
  (∀ E₀ E, aeval x (𝓗.D E₀) ^ g * aeval x (𝓗.D E) =
    aeval x (𝓗.D E₀) * (Matrix.of fun i j => 𝓗.coordinate8 x E₀ (E i) j).det) ∧
  (∀ E₀ i j, i ≠ j → 𝓗.coordinate8 x E₀ (E₀ i) j = 0) ∧ (∀ a e e', 𝓗.relationPairing x a x e e' = 0) ∧
  ∀ v, IsConeTangent 𝒞 x v → ∀ a e e', 𝓗.relationPairing x a v e e' = 𝓗.relationPairing x a v e' e ∧
    (∀ b, x (.inl b) ^ 2 * 𝓗.relationPairing x a v e e' = x (.inl a) ^ 2 * 𝓗.relationPairing x b v e e') ∧
    ∀ E₀, aeval x (𝓗.D E₀) * 𝓗.relationPairing x a v e e' = ∑ j, 𝓗.coordinate8 x E₀ e j * 𝓗.relationPairing x a v (E₀ j) e'

structure LinearRelationSystem (k : Type) [Field k] where
  Label : Type
  const : Label → 𝒞.Φ → 𝓗.E → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k
  lin : Label → 𝒞.Φ → 𝓗.E → 𝒞.θ → MvPolynomial (𝒞.θ ⊕ 𝒞.η) k

variable {𝓗} {k : Type} [Field k] (P : 𝓗.LinearRelationSystem k) [Algebra k S]

def LinearRelationSystem.value2 (x : 𝒞.θ ⊕ 𝒞.η → S) (ξ : 𝒞.θ → S) (l : P.Label) (f : 𝒞.Φ) (e : 𝓗.E) : S :=
  aeval x (P.const l f e) + ∑ c, aeval x (P.lin l f e c) * ξ c

structure LinearRelationSystem.ValidAt (p : ℕ) (x : 𝒞.θ ⊕ 𝒞.η → S) : Prop where
  euler : ∀ l f e, ∑ c, aeval x (P.lin l f e c) * x (.inl c) ^ p = 0
  cross : ∀ δ, IsConeDerivation p 𝒞.I x δ → ∀ l f f' e, aeval x (𝒞.W f') ^ p * P.value2 x (fun c => δ (X (.inl c))) l f e =
    aeval x (𝒞.W f) ^ p * P.value2 x (fun c => δ (X (.inl c))) l f' e
  cramer : ∀ ξ l f e E₀, aeval x (𝓗.D E₀) ^ p * P.value2 x ξ l f e =
    ∑ j, 𝓗.coordinate8 x E₀ e j ^ p * P.value2 x ξ l f (E₀ j)
  flat : ∀ v, IsConeTangent 𝒞 x v → ∀ a f E₀, IsUnit (x (.inl a) * aeval x (𝒞.W f * 𝓗.D E₀)) → ∀ z : 𝓗.E → S,
    (∀ e', ∑ e, z e * 𝓗.relationPairing x a v e e' = 0) → ∀ l, ∑ e, ∑ c, z e ^ p * aeval x (P.lin l f e c) * v (.inl c) ^ p = 0

variable (𝓗)

def HasWeightedFrobeniusRelations (b p₀ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∃ P : 𝓗.LinearRelationSystem (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p),
  (∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.lossWeight (p * (𝒞.k₁ + 1) + b) ∧
    ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.lossWeight (p * 𝒞.k₁ + b)) ∧
  (∀ (S : Type) [CommRing S] [Algebra (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) S] (x : 𝒞.θ ⊕ 𝒞.η → S), 𝓗.InOpenLocus x → P.ValidAt p x) ∧
  ∀ x : 𝒞.θ ⊕ 𝒞.η → AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p, 𝓗.InOpenLocus x → ∀ f E₀, aeval x (𝒞.W f * 𝓗.D E₀) ≠ 0 → ∀ ξ,
    LinearIndependent (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) fun j l => P.value2 x ξ l f (E₀ j)

structure Good (N s : ℕ) {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (y : 𝒞.θ → L) (x : 𝒞.θ ⊕ 𝒞.η → L') (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) : Prop where
  degree : finrank ℚ L' ≤ s
  base : ∀ a, x (.inl a) = algebraMap L L' (y a)
  one : y a₀ = 1
  isOpen : 𝓗.InOpenLocus x
  ne_zero : aeval x (𝓗.D E₀) ≠ 0 ∧ ∃ f, aeval x (𝒞.W f) ≠ 0
  injective : ∀ v, IsConeTangent 𝒞 x v → v (.inl a₀) = 0 → (∀ e e', 𝓗.relationPairing x a₀ v e e' = 0) → ∀ c, v (.inl c) = 0
  frames : (𝒞.k₁ - 1 / (N + 1 : ℝ)) * logHeight (x ∘ .inl) ≤ logHeight (fun f => aeval x (𝒞.W f)) + s * finrank ℚ L'
  hHeightIneq : (g + 2 - 1 / (N + 1 : ℝ)) * logHeight (x ∘ .inl) ≤
    logHeight (fun E => aeval x (𝓗.D E)) + s * finrank ℚ L'
  positive : ∀ D ≤ 2 * g ^ 3,
    HomogeneousSubstitutionHeightLowerBound (𝓗.coordinate8 x E₀) D ((D - 1 / (N + 1 : ℝ)) * logHeight (x ∘ .inl) - s * finrank ℚ L')
  hHeight12 : logHeight (fun q : 𝒞.θ × 𝓗.E × 𝓗.E × 𝒞.θ => aeval x (𝓗.R q.1 q.2.1 q.2.2.1 q.2.2.2)) ≤
    3 * logHeight (x ∘ .inl) + s * finrank ℚ L'
  discriminant : Real.log |(discr L' : ℝ)| ≤ s * (Real.log |(discr L : ℝ)| + logHeight y + 1)

end ConePolynomialData
end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
