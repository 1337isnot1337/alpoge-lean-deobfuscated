/- Reading edition
Defines growth functions, iterated amplification, bounded polynomial relations and regular
systems, and formulates closure properties and computability requirements for effective
estimates.
-/

import Mathlib

section

namespace ArithmeticCore.V.Vojta
open MvPolynomial

def Good (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b

def diagonal3 (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def Lift (G G' : ℕ → ℕ) : Prop := Good G ∧ ∀ b, G^[99] b ≤ G' b

def IteratedLift (i : ℕ) (G G' : ℕ → ℕ) : Prop := Good G ∧ ∀ b, diagonal3^[i] G b ≤ G' b

def HoldsAbove (G : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G' : ℕ → ℕ, (∀ b, G b ≤ G' b) → P G'

def Bounded2 (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def UnivariateCoefficientBound (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, Bounded2 g (q.coeff k)

def HasSmallPolynomialRelation (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Bounded2 e H ∧ aeval t H = 0

def AlgOfSize2 (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  HasSmallPolynomialRelation g fun o : Option τ => o.elim x y

def QuotOfSize2 (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, Bounded2 g a ∧ Bounded2 g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

def IsRegularSystemAt {ι R F : Type} [Fintype ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι) (ρ : ι → MvPolynomial ι R)
    (x : ι → F) : Prop :=
  (∀ i ∉ T, aeval x (ρ i) = 0) ∧ ∀ v : ι → F, (∀ l ∈ T, v l = 0) →
    (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0

def Specialises2 {τ K F : Type} [CommRing K] [CommRing F] (w : τ → K) (w' : τ → F) : Prop :=
  ∀ f : MvPolynomial τ ℤ, aeval w f = 0 → aeval w' f = 0

def GrowthClosureProperties : Prop := ∀ G, Good G → (∀ b, b < G b) ∧ (∀ i, Good G^[i + 1]) ∧ Good (diagonal3 G) ∧
  (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
  (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧
    2 ^ x ≤ G^[i + 1] b ∧ x.factorial ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧ (∀ b, 10 ^ 9 ≤ G^[3] b) ∧
  (∀ (b n : ℕ) (x : ℕ → ℕ), n ≤ G^[97] b → x 0 ≤ G^[99] b → (∀ j < n, x (j + 1) ≤ G^[99] (x j)) →
    G^[99] (x n) ≤ diagonal3 G b) ∧
  (∀ i j, i < j → Lift G^[99 ^ i] G^[99 ^ j]) ∧ (∀ i ≤ 99, ∀ b, G^[99 ^ i] b ≤ diagonal3 G b) ∧
  (∀ i j, IteratedLift i G (diagonal3^[i + j] G)) ∧ ∀ i G', IteratedLift (i + 1) G G' → Lift G G' ∧ IteratedLift i (diagonal3 G) G'

def GrowthAmplificationComputable : Prop := ∀ G : ℕ → ℕ, Computable G → Computable (diagonal3 G)

def PolynomialBoundProperties : Prop := ∀ (σ τ : Type) (g g' : ℕ) (P Q : MvPolynomial σ ℤ),
  (g ≤ g' → Bounded2 g P → Bounded2 g' P) ∧ Bounded2 g (0 : MvPolynomial σ ℤ) ∧ (∀ i : σ, Bounded2 1 (X i : MvPolynomial σ ℤ)) ∧
  (∀ m : ℤ, m.natAbs ≤ 2 ^ g → Bounded2 g (C m : MvPolynomial σ ℤ)) ∧ (Bounded2 g P → Bounded2 g (-P)) ∧
  (Bounded2 g P → Bounded2 g Q → Bounded2 (g + 1) (P + Q)) ∧ (Bounded2 g P → Bounded2 g' Q → Bounded2 (g + g') (P * Q)) ∧
  (Bounded2 g P → ∀ k, Bounded2 (k * g) (P ^ k)) ∧ (Bounded2 g P → ∀ i, Bounded2 (2 * g) (pderiv i P)) ∧
  (Bounded2 g P → ∀ f : σ → τ, Bounded2 g (rename f P)) ∧ (Bounded2 g P → P.support.card ≤ 2 ^ g) ∧
  (Bounded2 g P → ∀ f : σ → MvPolynomial τ ℤ, (∀ i, Bounded2 g' (f i)) → Bounded2 (g + g * g') (aeval f P)) ∧
  (∀ (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, Bounded2 g (f i)) →
    Bounded2 (g + s.card) (∑ i ∈ s, f i) ∧ Bounded2 (s.card * g) (∏ i ∈ s, f i)) ∧
  (∀ [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ)), (∀ i j, Bounded2 g (M i j)) →
    Bounded2 (Fintype.card τ * (g + Fintype.card τ)) M.det) ∧
  (∀ R : MvPolynomial (σ ⊕ τ) ℤ, Bounded2 g R → ∀ a, Bounded2 g ((sumAlgEquiv ℤ σ τ R).coeff a)) ∧
  (∀ R : MvPolynomial (Option σ) ℤ, Bounded2 g R → UnivariateCoefficientBound g (optionEquivLeft ℤ σ R)) ∧
  ∀ R : MvPolynomial (Option σ) ℤ, UnivariateCoefficientBound g (optionEquivLeft ℤ σ R) → Bounded2 (2 * g + 1) R

end ArithmeticCore.V.Vojta
