/- Reading edition
Defines statements on number-field specializations, including ratio height bounds, bounded
models after a linear change, controlled approximation, denominator clearing for
conjugators, and small ideal representatives with discriminant-dependent constants.
-/

import P.Varieties.A.AnalyticBoundsAndLogarithmicTensors

noncomputable section

open MvPolynomial NumberField SmoothHypersurfaces2

namespace ProjectiveVarieties2

def ForAllFramedSpecializations (Q : ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (s p m : ℕ) (_ : ι → K)
    (_ : Fin s → MvPolynomial ι ℚ) (_ : Fin p → K) (_ : (Fin m → Fin p) → K), Prop) : Prop :=
  ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (s p m : ℕ) (x : ι → K) (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → K)
    (π : (Fin m → Fin p) → K), IntermediateField.adjoin ℚ (Set.range x) = ⊤ → AlgebraicIndependent ℚ τ → π ≠ 0 →
    (∀ O : ValuationSubring K, Over ℚ O →
      hasIntegralLogTensorExpansion ℚ O {z | ((∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) → O.valuation z = 1} τ π) →
      Q K ι s p m x ψ τ π

def UniformIntegralityWitness : Prop := ForAllFramedSpecializations fun K _ _ _ _ _ _ m x ψ τ π => ∀ (σ : Type) [Fintype σ] (δ : σ → Derivation ℚ K K),
  ∃ (q M₀ : ℕ) (z : Fin q → K) (T : Finset K), 0 < M₀ ∧ (∀ l, z l ≠ 0) ∧ ∀ (B : Subalgebra ℚ K) (F : Type) [Field F]
    [CharZero F] (φ : B →+* F) (ev : K → F) (v : AbsoluteValue F ℝ) (t : Fin m → σ → F) (a), (T : Set K) ⊆ B →
    (∀ u : B, ev u = φ u) → let val := ev (one2 τ a) * multilinearContract (ev ∘ π) fun i b => ∑ c, t i c * ev (δ c (τ b))
    let weightedRatio := fun i l => (∑ c, t i c * ev (δ c (z l))) / ev (z l)
    (∀ Λ : ℝ, 1 ≤ Λ → (∀ i l, v (weightedRatio i l) ≤ Λ) → ((∀ c : ℚ, v c = |(c : ℝ)|) → v val ≤ M₀ * Λ ^ m) ∧
      (IsNonarchimedean v → v (M₀ * val) ≤ Λ ^ m)) ∧
    (IsNonarchimedean v → v M₀ = 1 → (∀ i, v (ev (x i)) ≤ 1) → (∃ l, v (aeval (ev ∘ x) (ψ l)) = 1) →
      (∀ i l, v (ev (z l)) = 1 → v (weightedRatio i l) ≤ 1) → v val ≤ 1)

def HeightBoundedSpecialization : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Fintype ι] (x : ι → K) (T : Finset K),
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → ∃ (u : MvPolynomial ι ℚ) (B : Subalgebra ℚ K) (c : ℕ), aeval x u ≠ 0 ∧
    (T : Set K) ⊆ B ∧ (∀ i, x i ∈ B) ∧ (∀ w ∈ B, w ≠ 0 → ∃ u' : MvPolynomial ι ℚ, aeval x u' ≠ 0 ∧ aeval x u' / w ∈ B) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : ι → F), (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) →
      aeval y u ≠ 0 → ∃ (φ : B →+* F) (ev : K → F), (∀ w : B, ev w = φ w) ∧ ev ∘ x = y ∧
        ∀ w ∈ T, Height.logHeight₁ (ev w) ≤ c * (Module.finrank ℚ F + ∑ i, Height.logHeight₁ (y i))

def SpecializationRatioHeightBound : Prop := ForAllFramedSpecializations fun _ ι _ _ _ _ p _ x ψ τ _ => ∀ (u₀ : MvPolynomial ι ℚ)
  (w : Fin p → MvPolynomial ι ℚ) (r j : ℕ), (∀ a, aeval x (w a) = aeval x u₀ * τ a) → ∃ (u : MvPolynomial ι ℚ) (c : ℝ),
    aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (y : ι → F) (M : ℕ), Module.finrank ℚ F = r → 0 < M →
      (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
      (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) →
        ∀ a, Height.logHeight₁ (aeval y (w a) / aeval y u₀) ≤
          c * (1 + Real.log M + Real.log |(discr F : ℝ)|) + (∑ i, Height.logHeight₁ (y i)) / (j + 1)

section Defs
variable {s N : ℕ} {K L : Type} [Field K] [Field L]

def HasBoundedFieldModel (c : ℕ) (H : ℝ) [NumberField K] (F : MultiForm s N K) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (g : GL (Fin N) L), Module.finrank ℚ L ≤ c ∧
    ∀ α, Size2 H ((linearSubst4 g.val (map (algebraMap K L) F)).coeff α)

def ChartValuationBound (n a b : ℕ) (O : ValuationSubring L) (D : L) (I : Ideal (Poly2 N L)) : Prop :=
  (∃ e γ, DeterminantChartData n a b e I γ ∧ (∀ l S α, (γ l S).coeff α ∈ O) ∧ ∀ (L' : Type) [Field L'] (φ : L →+* L')
    (O' : ValuationSubring L') (x : Fin N → L'), O'.comap φ = O → On2 I φ x → (∀ i, x i ∈ O') →
      (∃ i, O'.valuation (x i) = 1) → ∃ l S, O'.valuation (φ D) ≤ O'.valuation (eval₂ φ x (γ l S))) ∧
  ∀ l : Fin N → L, (∀ i, l i ∈ O) → (∃ i, O.valuation (l i) = 1) → ∃ (L' : Type) (_ : Field L') (φ : L →+* L')
    (O' : ValuationSubring L') (x : Fin N → L'), O'.comap φ = O ∧ On2 I φ x ∧ (∀ i, x i ∈ O') ∧
      O'.valuation (φ D) ≤ O'.valuation (∑ i, φ (l i) * x i)

def IsIntegralConjugatorAway (M D : ℕ) (g : GL (Fin N) K) : Prop := ∀ O : ValuationSubring K, O.valuation (M : K) = 1 →
  ∀ i j, (D : K) * g.val i j ∈ O ∧ (D : K) * (g⁻¹).val i j ∈ O

end Defs

def GoodReductionBoundedModel : Prop := ∀ (s N n d a b r : ℕ) (J : ℕ → ℕ), 0 < a → 0 < b → ∃ c : ℕ, ∀ (K : Type) [Field K]
  [NumberField K], Module.finrank ℚ K = r → ∀ (M : ℕ) (F : MultiForm s N K), 0 < M → IsNiceForm n d a b F →
    (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → GoodReduction3 (N - (n + 1)) d O F) → ∃ c₀ ≤ c, ∀ H : ℝ, 1 ≤ H →
      (∀ α, Size2 (H ^ J c₀) (F.coeff α)) → HasBoundedFieldModel c₀ (c * ((M : ℝ) * |(discr K : ℝ)|) ^ c * H) F

def GoodModelControlledApprox : Prop := ∀ (s N n d a b : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : MultiForm s N L),
  HasGoodModelAt n d a b O F → ChartValuationBound n a b O 1 (defectIdeal d F)

def ControlledMoveIntegrality : Prop := ∀ (N n d a b : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (D : L) (I : Ideal (Poly2 N L))
  (g : GL (Fin N) L), 0 < b → D ∈ O → importedIsModel n d a b I → ChartValuationBound n a b O 1 I → ChartValuationBound n a b O D (move g I) →
    ∃ t : Lˣ, ∀ i j, (t : L) * g.val i j ∈ O ∧ D ^ (a * (n + 1) + b + 1) * (t : L)⁻¹ * (g⁻¹).val i j ∈ O

def ControlledApproxDenominatorBound : Prop := ∀ s N n d a b r : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [NumberField L] (F : MultiForm s N L) (H : ℝ),
  Module.finrank ℚ L ≤ r → 1 ≤ H → IsNiceForm n d a b F → (∀ α, IntegralSize H (F.coeff α)) → ∃ D : ℕ, 0 < D ∧
    (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, ChartValuationBound n a b O (D : L) (defectIdeal d F)

def BoundedConjugatorDenominator : Prop := ∀ s N n d a b r : ℕ, 0 < b → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (M : ℕ) (F : MultiForm s N K)
  (g : GL (Fin N) K) (H : ℝ), Module.finrank ℚ K ≤ r → 1 ≤ H → IsNiceForm n d a b F →
  (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → HasGoodModelAt n d a b O F) → (∀ α, IntegralSize H ((linearSubst4 g.val F).coeff α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ c * H ^ c ∧ IsIntegralConjugatorAway M D g

def SmallIdealGeneratorsAndResidues : Prop := ∀ r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = r → ∀ D : ℕ, 0 < D →
  (∀ I : Ideal (𝓞 K), (D : 𝓞 K) ∈ I → ∃ (x : 𝓞 K) (t : ℕ), x ∈ I ∧ 0 < t ∧ (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧
    IntegralSize (c * D * |(discr K : ℝ)| ^ c) (x : K) ∧ ∀ y ∈ I, x ∣ t * y) ∧
  ∀ y : 𝓞 K, ∃ z : 𝓞 K, IntegralSize (c * D * |(discr K : ℝ)| ^ c) ((y - D * z : 𝓞 K) : K)

def ConjugatorDenominatorClearing : Prop := ∀ N r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = r →
  ∀ (M D : ℕ) (g : GL (Fin N) K), 0 < D → IsIntegralConjugatorAway M D g → ∃ (γ : GL (Fin N) K) (t : ℕ), 0 < t ∧
    (t : ℝ) ≤ c * |(discr K : ℝ)| ^ c ∧ IsIntegralConjugatorAway (M * t) 1 (g * γ) ∧
      ∀ i j, IntegralSize (c * ((D : ℝ) * |(discr K : ℝ)|) ^ c) ((D : K) * γ.val i j)

def BoundedConjugateCoefficients : Prop := ∀ s N n d a b c₀ : ℕ, 0 < a → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (M : ℕ)
  (F : MultiForm s N K) (H : ℝ), 0 < M → 1 ≤ H → IsNiceForm n d a b F →
  (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → HasGoodModelAt n d a b O F) → HasBoundedFieldModel c₀ H F →
    ∃ g : GL (Fin N) K, ∀ α, IntegralSize (c * ((M : ℝ) * |(discr K : ℝ)| * H) ^ c) ((linearSubst4 g.val F).coeff α)

def ScaledIntegralConjugatorExists : Prop := ∀ s N n d a b r : ℕ, 0 < a → 0 < b → ∃ c₁ : ℕ, ∀ c₀ : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K]
  [NumberField K], Module.finrank ℚ K = r → ∀ (M : ℕ) (F : MultiForm s N K) (H : ℝ), 0 < M → 1 ≤ H → IsNiceForm n d a b F →
  (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → HasGoodModelAt n d a b O F) → HasBoundedFieldModel c₀ H F →
    ∃ (g : GL (Fin N) K) (t : ℕ), 0 < t ∧ (t : ℝ) ≤ c₁ * |(discr K : ℝ)| ^ c₁ ∧ IsIntegralConjugatorAway (M * t) 1 g ∧
      ∀ α, Size2 (c * ((M : ℝ) * |(discr K : ℝ)| * H) ^ c) ((linearSubst4 g.val F).coeff α)

end ProjectiveVarieties2
