/- Reading edition
States valuative integrality hypotheses over a transcendence basis, including a valuative
localization criterion, a nonzero difference of conjugate embeddings, and extraction of
roots of inertia automorphisms, plus coefficient height bounds for power series.
-/

import P.Siegel.I.IntegralClosureEvaluationNotions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.N
open MvPolynomial Siegel2.FrobeniusProjectiveFiltration
variable {σ L : Type} [Field L] [CharZero L] (T : σ → L)

def LiesOverIdeal (𝔪 : Ideal (integralHull T)) (O : ValuationSubring L) : Prop := (∃ π, Prime π ∧ Over (intPolyEval T) π O) ∧
  ∀ a : integralHull T, O.valuation a < 1 → a ∈ 𝔪
def paddedTensor (𝔪 : Ideal (integralHull T)) (f : L) : Prop := ∃ a : integralHull T, a ∉ 𝔪 ∧ (a : L) ∈ IntermediateField.adjoin (baseKernel T) {f} ∧ a * f ∈ integralHull T
def UniformResiduesBelowDepth (O : ValuationSubring L) (K : IntermediateField (baseKernel T) L) : Prop := ∀ ι : K →ₐ[baseKernel T] L,
  (∀ b : K, (b : L) ∈ integralHull T → O.valuation (ι b - b) < 1) → ∀ b, ι b = b
def everyAtom (P : ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L], (σ → L) → Prop) : Prop :=
  ∀ (σ L : Type) [Fintype σ] [Nonempty σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T → P σ L T

def ValuativeLocalizationCriterion : Prop := everyAtom fun _ _ _ _ _ T => ∀ (𝔪 : Ideal (integralHull T)) f, 𝔪.IsPrime → (∀ O, LiesOverIdeal T 𝔪 O → f ∈ O) → paddedTensor T 𝔪 f
def existsWeightZeroQuotient : Prop := everyAtom fun _ L _ _ _ T => ∀ (O : ValuationSubring L) π (K : IntermediateField (baseKernel T) L) [FiniteDimensional (baseKernel T) K]
  (δ : Derivation ℤ L L), Prime π → Over (intPolyEval T) π O → UniformResiduesBelowDepth T O K → (∀ i, δ (T i) ∈ O) → ∀ b ∈ K, b ∈ O → δ b ∈ O
def EmbeddingDifferenceNonvanishing : Prop := everyAtom fun σ L _ _ _ T => ∀ (𝔪 : Ideal (integralHull T)) (K : IntermediateField (baseKernel T) L) [FiniteDimensional (baseKernel T) K]
  (ι ι' : K →ₐ[baseKernel T] L) (η : K) (Q : Polynomial (MvPolynomial σ ℤ)) (ν : σ →₀ ℕ), 𝔪.IsPrime →
  (∀ O, LiesOverIdeal T 𝔪 O → UniformResiduesBelowDepth T O ι.fieldRange ∧ UniformResiduesBelowDepth T O ι'.fieldRange) → (η : L) ∈ integralHull T → Q.eval₂ (intPolyEval T) (ι η - ι' η) = 0 →
  ν.degree = (Q.coeff 0).totalDegree → (((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν : ℤ) : integralHull T) ∉ 𝔪 →
    ∃ (b : K) (c : integralHull T), (b : L) ∈ integralHull T ∧ (c : L) = ι b - ι' b ∧ c ∉ 𝔪
def InertiaAutomorphismRoot : Prop := everyAtom fun σ L _ _ _ T => ∀ (i₀ : σ) (E : ℕ) (O : ValuationSubring L) (s : Finset L) (ι : L ≃+* L), 0 < E →
  Over (intPolyEval T) (X i₀) O → (∀ i, ι (T i) = T i) → (∀ b ∈ integralHull T, O.valuation (ι b - b) < 1) → ∃ κ : L ≃+* L,
    κ (T i₀ ^ E) = T i₀ ^ E ∧ (∀ i, i ≠ i₀ → κ (T i) = T i) ∧ (∀ b ∈ integralHull T, O.valuation (κ b - b) < 1) ∧ ∀ b ∈ s, ι b = (κ ^ E) b
def embeddingFactorizationBound : Prop := everyAtom fun σ L _ _ _ T => ∀ (i₀ : σ) (𝔪 : Ideal (integralHull T)) (φ : L) (A : ℕ), 𝔪.IsPrime → φ ≠ 0 →
  ((A.factorial : ℕ) : integralHull T) ∉ 𝔪 → (∀ O, LiesOverIdeal T 𝔪 O → UniformResiduesBelowDepth T O (IntermediateField.adjoin (baseKernel T) {φ})) → paddedTensor T 𝔪 φ →
  paddedTensor T 𝔪 (T i₀ ^ A / φ) → ∃ a ≤ A, paddedTensor T 𝔪 (φ / T i₀ ^ a) ∧ paddedTensor T 𝔪 (T i₀ ^ a / φ)
def boundedAuxiliaryFamilyExists : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset (integralHull x)),
  IsTranscendenceBasis ℚ x → 0 ∉ Φ → ∃ (Ψ : Finset (integralHull x)) (𝒯 : Finset (Fin n → integralHull x)) (N e : ℕ), 0 ∉ Ψ ∧ Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧
  (∀ t ∈ 𝒯, IsTranscendenceBasis ℚ (fun i => (t i : K)) ∧ (∀ i, t i ∈ Ψ) ∧ ∀ ψ ∈ Ψ, (N * ψ : K) ∈ integralHull fun i => (t i : K)) ∧
  ∀ (W : ValuationSubring ℂ) (p : integralHull x →+* W) (ϖ : W) (a : integralHull x → ℕ) (A E : ℕ), 0 < E → ϖ ≠ 0 → W.valuation ϖ < 1 →
    (∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (p ψ) = W.valuation ϖ ^ (e * E * a ψ)) → IsUnit ((N * (e * E * A).factorial : ℕ) : W) →
    ∃ t ∈ 𝒯, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Option (Fin n) → L) (j : K →+* L) (q : integralHull T →+* W),
      IsTranscendenceBasis ℚ T → (∀ i, j (t i) = T none ^ (e * E * a (t i)) * T (some i)) → (∀ h, q ⟨T none, h⟩ = ϖ) →
      (∀ (b : integralHull x) h, q ⟨j b, h⟩ = p b) → let 𝔪 := (IsLocalRing.maximalIdeal W).comap q
      ∀ φ ∈ Φ, paddedTensor T 𝔪 (j φ / T none ^ (e * E * a φ)) ∧ paddedTensor T 𝔪 (T none ^ (e * E * a φ) / j φ) ∧
        ∀ O, LiesOverIdeal T 𝔪 O → UniformResiduesBelowDepth T O (IntermediateField.adjoin (baseKernel T) {j φ})

def SizeAtMost2 (k : IntermediateField ℚ ℂ) (S : Set ℂ) (B : ℝ) : Prop := ∃ d : ℕ, 0 < d ∧ d ≤ B ∧
  ∀ a ∈ S, a ∈ k ∧ IsIntegral ℤ (d * a) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ a‖ ≤ B
def towerCombinationSystem {n : ℕ} (φ : Fin n → MvPowerSeries (Fin n) ℂ) (M : ℕ) : Set ℂ :=
  {a | ∃ i ν, ν.degree ≤ M ∧ a = MvPowerSeries.coeff ν (φ i)}
def GaloisAnnihilatorHeightBound : Prop := ∀ (n : ℕ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (φ z : Fin n → MvPowerSeries (Fin n) ℂ)
  (Λ : Fin n → ℂ) (c₀ : ℕ), (∀ M, SizeAtMost2 k (towerCombinationSystem φ M) (2 ^ (M + 2) ^ c₀)) → (∀ i, (φ i).constantCoeff = 0) →
  (∀ i, 2 ≤ (z i - MvPowerSeries.X i).order) → (∀ i, (z i).subst φ = Λ i • z i) →
  (∀ i (ν : Fin n →₀ ℕ), 2 ≤ ν.degree → ν.prod (fun j m => Λ j ^ m) ≠ Λ i) → ∃ c : ℕ,
    ∀ (ψ : Fin n → MvPowerSeries (Fin n) ℂ) (μ : Fin n → ℂ) (H M : ℕ), SizeAtMost2 k (Set.range μ) (2 ^ H) →
      (∀ i, (ψ i).constantCoeff = 0) → (∀ i, (z i).subst ψ = μ i • z i) → SizeAtMost2 k (towerCombinationSystem ψ M) (2 ^ (M + H + 2) ^ c)
def cuspFactorCountingBound : Prop := ∀ (n : ℕ) (φ : Fin n → MvPowerSeries (Fin n) ℂ) (k₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k₀],
  (∀ i, ∃ P : Polynomial (MvPolynomial (Fin n) k₀), P ≠ 0 ∧
    P.eval₂ (aeval (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) ℂ)).toRingHom (φ i) = 0) →
  ∃ (k : IntermediateField ℚ ℂ) (c : ℕ), FiniteDimensional ℚ k ∧ ∀ M, SizeAtMost2 k (towerCombinationSystem φ M) (2 ^ (M + 2) ^ c)
end PureShimura2.N
