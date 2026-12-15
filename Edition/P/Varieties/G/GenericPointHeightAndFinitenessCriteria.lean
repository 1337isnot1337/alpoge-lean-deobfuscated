/- Reading edition
Defines specializations of generic points, good-reduction conditions at valuation rings,
height-bound and finiteness properties for transcendental coordinates, and dyadic matrix
groups whose Zariski density drives orbit finiteness statements.
-/

import P.Varieties.R.ReductionAndImportedFoundations

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces2 IntermediateField ProjectiveVarieties2.B

namespace ProjectiveVarieties2.D

section Defs
variable {E K ι μ : Type} [Field E] [CharZero E] [Field K] [CharZero K] {s p : ℕ}

def IsSpecialization2 (x : ι → E) (y : ι → K) : Prop := ∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0

def Good (ψ : Fin s → MvPolynomial ι ℚ) (O : ValuationSubring K) (y : ι → K) : Prop :=
  (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1

def evalIsHomOn (B : Subalgebra ℚ E) (ev : E → K) : Prop := ∃ φ : B →+* K, ∀ u : B, ev u = φ u

def CoversOrPoles (B : Subalgebra ℚ E) (ev : E → K) (T : Finset E) : Prop := ∀ g ∈ T, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0

def IsAlgebraicOverAdjoin (τ : Fin p → E) (z : E) : Prop := IsAlgebraic (adjoin ℚ (Set.range τ)) z

def HasLogHeightBound (x : ι → E) (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → E) : Prop := ∀ r : ℕ, ∃ (T₀ T₁ : Finset E) (c : ℝ),
  (∀ z ∈ T₀, IsAlgebraicOverAdjoin τ z) ∧ ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (B₀ : Subalgebra ℚ E) (embedding8 : E → F),
    finrank ℚ F ≤ r → 0 < M → (T₀ : Set E) ⊆ B₀ → evalIsHomOn B₀ embedding8 → (∀ w : FinitePlace F, w (M : F) = 1 →
      ∃ (B : Subalgebra ℚ E) (ev : E → F), evalIsHomOn B ev ∧ CoversOrPoles B ev T₁ ∧ (∀ z ∈ T₀, z ∈ B ∧ ev z = embedding8 z) ∧
        (∀ i, x i ∈ B ∧ w (ev (x i)) ≤ 1) ∧ ∃ l, w (aeval (ev ∘ x) (ψ l)) = 1) →
    ∀ a, Height.logHeight₁ (embedding8 (τ a)) ≤ c * (1 + Real.log M + Real.log |(discr F : ℝ)|)

def FiniteSpecializationValues (x : ι → E) (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → E) : Prop := ∀ (K : Type) [Field K] [CharZero K]
  (T : Finset K), (⊤ : IntermediateField ℚ K).FG → ∃ (q : ℕ) (u : MvPolynomial ι ℚ) (w : Fin p ⊕ Fin q → MvPolynomial ι ℚ),
    aeval x u ≠ 0 ∧ (∀ a, aeval x (w (.inl a)) = aeval x u * τ a) ∧ (∀ i, IsAlgebraicOverAdjoin τ (aeval x (w i) / aeval x u)) ∧
      {v : Fin p ⊕ Fin q → K | ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ∃ y, IsSpecialization2 x y ∧ aeval y u ≠ 0 ∧ Good ψ O y ∧
        ∀ i, aeval y (w i) = aeval y u * v i}.Finite

def substitutedCoordinate (a : ι → MvPolynomial (μ ⊕ ι) ℚ) (γ : μ → K) (y : ι → K) (i : ι) : K := aeval (Sum.elim γ y) (a i)

structure DenseGoodActionData (a : ι → MvPolynomial (μ ⊕ ι) ℚ) (ψ : Fin s → MvPolynomial ι ℚ) (Γ : Set (μ → ℚ)) : Prop where
  one : ∃ e : μ → ℚ, ∀ (K : Type) [Field K] [CharZero K] (y : ι → K), substitutedCoordinate a (Rat.cast ∘ e) y = y
  dense : ∀ P : MvPolynomial μ ℚ, (∀ γ ∈ Γ, eval γ P = 0) → P = 0
  good : ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (y : ι → K), (2 : K)⁻¹ ∈ O → Good ψ O y →
    ∀ γ ∈ Γ, Good ψ O (substitutedCoordinate a (Rat.cast ∘ γ) y)

def IsInvariantGoodOrbitSet (a : ι → MvPolynomial (μ ⊕ ι) ℚ) (ψ : Fin s → MvPolynomial ι ℚ) (Γ : Set (μ → ℚ)) (T : Finset K)
    (S : Set (ι → K)) : Prop := (∀ y ∈ S, (∀ γ ∈ Γ, substitutedCoordinate a (Rat.cast ∘ γ) y ∈ S) ∧ ∀ y' ∈ S, ∃ γ, y' = substitutedCoordinate a γ y) ∧
  ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ∃ y ∈ S, Good ψ O y

end Defs

def LogExpansionDescends : Prop := ∀ (E E₀ : Type) [Field E] [CharZero E] [Field E₀] [CharZero E₀] (j : E₀ →+* E) (p m : ℕ)
  (τ : Fin p → E₀) (π : (Fin m → Fin p) → E₀), AlgebraicIndependent ℚ τ →
  (∀ O : ValuationSubring E, Over ℚ O → hasIntegralLogTensorExpansion ℚ O Set.univ (j ∘ τ) (j ∘ π)) →
    (∀ I, IsAlgebraicOverAdjoin τ (π I)) ∧ ∀ O : ValuationSubring E₀, Over ℚ O → hasIntegralLogTensorExpansion ℚ O Set.univ τ π

def DerivativeFrameBoundCriterion : Prop := ForAllFramedSpecializations fun E _ _ _ _ _ p m x ψ τ π => ∀ δ : Fin p → Derivation ℚ E E,
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → ∃ (q M₀ : ℕ) (z : Fin q → E) (T₀ T₁ : Finset E), 0 < M₀ ∧
    (∀ l, z l ≠ 0 ∧ z l ∈ adjoin ℚ (Set.range τ) ∧ ∀ c, IsAlgebraicOverAdjoin τ (δ c (z l))) ∧ (∀ g ∈ T₀, IsAlgebraicOverAdjoin τ g) ∧ (∀ I, IsAlgebraicOverAdjoin τ (π I)) ∧
    ∀ (B : Subalgebra ℚ E) (F : Type) [Field F] [CharZero F] (ev : E → F) (v : AbsoluteValue F ℝ) (t : Fin m → Fin p → F)
      (a) (Λ : ℝ), (T₀ : Set E) ⊆ B → evalIsHomOn B ev → 1 ≤ Λ → (∀ i l, v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ Λ) →
      ((∀ c : ℚ, v c = |(c : ℝ)|) → v (ev (one2 τ a) * multilinearContract (ev ∘ π) t) ≤ M₀ * Λ ^ m) ∧ (IsNonarchimedean v →
        v (M₀ * (ev (one2 τ a) * multilinearContract (ev ∘ π) t)) ≤ Λ ^ m ∧ (CoversOrPoles B ev T₁ → v M₀ = 1 → (∀ i, x i ∈ B ∧ v (ev (x i)) ≤ 1) →
        (∃ l, v (aeval (ev ∘ x) (ψ l)) = 1) → (∀ b, v b < 1 → v b * Λ ≤ 1) →
        (∀ i l, v (ev (z l)) = 1 → v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ 1) →
          v (ev (one2 τ a) * multilinearContract (ev ∘ π) t) ≤ 1))

def FramedHeightBoundHolds : Prop := ForAllFramedSpecializations fun _ _ _ _ _ _ _ _ x ψ τ _ => HasLogHeightBound x ψ τ

def ForallFramed (Q : ∀ (E ι : Type) [Field E] [CharZero E] (s p _m : ℕ) (_ : ι → E) (_ : Fin s → MvPolynomial ι ℚ)
    (_ : Fin p → E) (_ : E), Prop) : Prop := ∀ (E ι : Type) [Field E] [CharZero E] [Fintype ι] (s p m : ℕ) (x : ι → E)
  (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → E) (f : E), adjoin ℚ (Set.range x) = ⊤ → AlgebraicIndependent ℚ τ → f ≠ 0 →
  (∀ O : ValuationSubring E, Over ℚ O → ∃ ρ, Frame ℚ O {z | Good ψ O x → O.valuation z = 1} τ ρ ∧
    ∀ i, f * one2 τ i * ρ ^ m ∈ O) → Q E ι s p m x ψ τ f

def JacobianDeterminantCriterion : Prop := ForallFramed fun E _ _ _ _ p m x ψ τ f => ∀ δ : Fin p → Derivation ℚ E E,
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → ∃ (c M₀ : ℕ) (u : Fin c → Fin p → E) (J : Fin c → E) (T₀ T₁ : Finset E),
    0 < M₀ ∧ IsAlgebraicOverAdjoin τ f ∧ (∀ j, J j = (Matrix.of fun a i => δ a (u j i) / u j i).det ∧ J j ≠ 0 ∧
      ∀ i, u j i ∈ adjoin ℚ (Set.range τ)) ∧ (∀ g ∈ T₀, IsAlgebraicOverAdjoin τ g) ∧ ∀ (B : Subalgebra ℚ E) (F : Type) [Field F] [CharZero F]
      (ev : E → F) (v : AbsoluteValue F ℝ), (T₀ : Set E) ⊆ B → evalIsHomOn B ev →
      ((∀ c : ℚ, v c = |(c : ℝ)|) → ∃ j, ∀ a, v (ev f * ev (one2 τ a)) ≤ M₀ * v (ev (J j)) ^ m) ∧ (IsNonarchimedean v →
        (∃ j, ∀ a, v (M₀ * (ev f * ev (one2 τ a))) ≤ v (ev (J j)) ^ m) ∧ (CoversOrPoles B ev T₁ → v M₀ = 1 →
        (∀ i, x i ∈ B ∧ v (ev (x i)) ≤ 1) → (∃ l, v (aeval (ev ∘ x) (ψ l)) = 1) → ∃ (j : _) (ξ : F),
          (v ξ < 1 ∨ ξ = 1 ∧ ∀ i, v (ev (u j i)) = 1) ∧ ∀ a, v (ev f * ev (one2 τ a)) ≤ v (ev (J j) * ξ) ^ m))

def GenericHeightBoundHolds : Prop := ForallFramed fun _ _ _ _ _ _ _ x ψ τ _ => HasLogHeightBound x ψ τ

def AlgebraicHeightComparison : Prop := ∀ (E : Type) [Field E] [CharZero E] (p : ℕ) (τ : Fin p → E) (T : Finset E), (∀ z ∈ T, IsAlgebraicOverAdjoin τ z) →
  ∃ (T' : Finset E) (c : ℝ), T ⊆ T' ∧ (∀ a, τ a ∈ T') ∧ (∀ z ∈ T', IsAlgebraicOverAdjoin τ z) ∧ 0 ≤ c ∧ ∀ (F : Type) [Field F] [NumberField F]
    (B : Subalgebra ℚ E) (ev : E → F), (T' : Set E) ⊆ B → evalIsHomOn B ev →
      ∀ z ∈ T', Height.logHeight₁ (ev z) ≤ c * (finrank ℚ F + ∑ a, Height.logHeight₁ (ev (τ a)))

def BoundedHeightFiniteness3 : Prop := ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG → ∃ (r q : ℕ) (t : Fin q → K),
  IsTranscendenceBasis ℚ t ∧ ∀ (κ : Type) [Finite κ] (C : ℝ), {σ : κ → K | ∀ (F : Type) [Field F] [NumberField F]
    (B : Subalgebra ℚ K) (ev : K → F), finrank ℚ F ≤ r → evalIsHomOn B ev → (∀ T, CoversOrPoles B ev T) → (∀ j, t j ∈ B) → (∀ i, σ i ∈ B) →
      ∀ i, Height.logHeight₁ (ev (σ i)) ≤ C * (1 + Real.log |(discr F : ℝ)| + ∑ j, Height.logHeight₁ (ev (t j)))}.Finite

def HeightBoundImpliesFiniteness : Prop := ∀ (E ι : Type) [Field E] [CharZero E] [Fintype ι] (s p : ℕ) (x : ι → E) (ψ : Fin s → MvPolynomial ι ℚ)
  (τ : Fin p → E), adjoin ℚ (Set.range x) = ⊤ → HasLogHeightBound x ψ τ → FiniteSpecializationValues x ψ τ

def IsDyadicInvertible {N : ℕ} (g : Matrix (Fin N) (Fin N) ℚ) : Prop := ∃ g', g * g' = 1 ∧
  ∀ i j, g i j ∈ Subring.closure {(2 : ℚ)⁻¹} ∧ g' i j ∈ Subring.closure {(2 : ℚ)⁻¹}

def dyadicInvertiblePairs (N q : ℕ) : Set (Fin N × Fin N ⊕ Fin q × Fin q → ℚ) :=
  {γ | IsDyadicInvertible (Matrix.of fun i j => γ (.inl (i, j))) ∧ IsDyadicInvertible (Matrix.of fun i j => γ (.inr (i, j)))}

def DyadicMatrixPairsDense : Prop := ∀ (N q : ℕ) (P : MvPolynomial (Fin N × Fin N ⊕ Fin q × Fin q) ℚ),
  (∀ γ ∈ dyadicInvertiblePairs N q, eval γ P = 0) → P = 0

def ForAllDenseActions (Q : ∀ (μ ι K : Type) [Field K] [CharZero K] (s : ℕ) (_ : ι → MvPolynomial (μ ⊕ ι) ℚ)
    (_ : Fin s → MvPolynomial ι ℚ) (_ : Set (μ → ℚ)) (_ : Finset K), Prop) : Prop := ∀ (μ ι K : Type) [Fintype ι] [Field K]
  [CharZero K] (s : ℕ) a ψ Γ T, DenseGoodActionData a ψ Γ → (⊤ : IntermediateField ℚ K).FG → Q μ ι K s a ψ Γ T

def OrbitSpecializationFiniteness : Prop := ForAllDenseActions fun _ ι K _ _ _ a ψ Γ T => ∀ (E : Type) [Field E] [CharZero E] (p : ℕ) (x : ι → E)
  (τ : Fin p → E), adjoin ℚ (Set.range x) = ⊤ → FiniteSpecializationValues x ψ τ → ∃ (u₁ u : MvPolynomial ι ℚ)
    (w : Fin p → MvPolynomial ι ℚ), aeval x (u₁ * u) ≠ 0 ∧ (∀ i, aeval x (w i) = aeval x u * τ i) ∧
      {v : Fin p → K | ∃ S, IsInvariantGoodOrbitSet a ψ Γ T S ∧ (∀ y ∈ S, IsSpecialization2 x y) ∧ ∃ y ∈ S, aeval y (u₁ * u) ≠ 0 ∧
        ∀ i, v i = aeval y (w i) / aeval y u}.Finite

def FiniteCoveringPrinciple : Prop := ForAllDenseActions fun _ ι K _ _ _ a ψ Γ T => ∀ (X : Type) (IsPrimrecPredicate : (ι → K) → Prop) (R : (ι → K) → X → Prop),
  (∀ (E : Type) [Field E] [CharZero E] (x : ι → E), adjoin ℚ (Set.range x) = ⊤ →
    (∃ u : MvPolynomial ι ℚ, aeval x u ≠ 0 ∧ ∀ y, IsSpecialization2 x y → aeval y u ≠ 0 → ¬ IsPrimrecPredicate y) ∨ ∃ (p : ℕ) (τ : Fin p → E),
      FiniteSpecializationValues x ψ τ ∧ ∀ (u₀ : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), (∀ i, aeval x (w i) = aeval x u₀ * τ i) →
        ∃ u : MvPolynomial ι ℚ, aeval x u ≠ 0 ∧ ∀ v : Fin p → K, ∃ c : Finset X, ∀ y, IsSpecialization2 x y → aeval y (u * u₀) ≠ 0 →
          IsPrimrecPredicate y → (∀ i, v i = aeval y (w i) / aeval y u₀) → ∃ z ∈ c, R y z) →
  ∃ c : Finset X, ∀ S, IsInvariantGoodOrbitSet a ψ Γ T S → (∀ y ∈ S, IsPrimrecPredicate y) → ∃ y ∈ S, ∃ z ∈ c, R y z

end ProjectiveVarieties2.D
