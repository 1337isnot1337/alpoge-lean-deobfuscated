/- Reading edition
Packages Frobenius and scaling assumptions with a bounded prime power and shows that both
strengthened and ordinary modulus bounds yield admissible extensions.
-/

module
public import P.AuxiliaryBounds.S.SphereCapTranslatedCopyData
public import P.AuxiliaryBounds.S.SlotExtensionOfUniformFamilies

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def residuePrimePower (p : Place2 L) : ℝ := (underlyingPrime p : ℝ) ^ (residueDegree3 p - 1)

structure PrimePowerSetup (w : Setup2 L) (c₂ cF : ℕ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L)
    (κ : Type) [Fintype κ] [DecidableEq κ] where
  hGood14 : w.HasBalancedWitness c₂ sc g
  cTwoLeCF : c₂ ≤ cF
  T_eq : sc.T = cardBound ^ 30
  cardBound_ge_hundred : 100 ≤ cardBound
  eta : cardBound⁻¹ ≤ g.η
  scale_le_S : w.supportedSet ^ 10 ≤ cardBound
  frob : ∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ underlyingPrime p
  threshold_lt_prime : w.supportedSet < (underlyingPrime p : ℝ)
  prime_pow_card_le : (underlyingPrime p : ℝ) ^ Fintype.card w.D ≤ cardBound
  card : (Fintype.card κ : ℝ) ≤ cardBound
  hNLogYLeCard : sc.n * Real.log sc.Y ≤ cardBound
  iA : κ → ℕ
  hIndexLeK : ∀ α, upperBandIndex g (iA α) (residuePrimePower p) ≤ g.K
  hBetaExpLe3 : ∀ α, g.β * Real.exp (iA α * g.η) ≤ g.β * cardBound
  scale11 : InfiniteDepthScaling
  scaleAgreement : scale11.ω = sc.ω ∧ scale11.n = sc.n ∧ scale11.Y = sc.Y ∧ scale11.T = sc.T ∧ scale11.τ = sc.τ
  U : w.UniformScaleFamily scale11 σ κ (fun α => interiorBandProfile g (iA α) (residuePrimePower p)) g.β cF
  good : U.Good sc (sc.T ^ 5)⁻¹
  Γ : ℕ
  gamma_is_prime_power : ∃ k : ℕ, Γ = underlyingPrime p ^ k
  cube_le_gamma : (g.β * cardBound) ^ 3 ≤ (Γ : ℝ)
  gamma_le_fourth : (Γ : ℝ) ≤ (g.β * cardBound) ^ 4

variable {w : Setup2 L} {c₂ cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

def PrimePowerSetup.IsAdmissibleModulus4 (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) (N : ℕ) : Prop :=
  N ≠ 0 ∧ K.Γ ^ 2 ∣ N ∧ K.scale11.Y ^ K.scale11.n * (g.β * K.scale11.T) ^ (cF : ℝ) * (K.Γ : ℝ) ^ 4 ≤ N ∧
    (Fintype.card w.D : ℝ) * Real.log N ≤ cardBound

def PrimePowerSetup.IsAdmissibleModulus2 (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) (N : ℕ) : Prop :=
  N ≠ 0 ∧ K.scale11.Y ^ K.scale11.n * (g.β * K.scale11.T) ^ (cF : ℝ) ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ cardBound

theorem PrimePowerSetup.admissible_of_strong_modulus (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) {N : ℕ} (h : K.IsAdmissibleModulus4 N) : K.IsAdmissibleModulus2 N := by
  obtain ⟨hNPos7, hdvd, affine_height_le_projection_add_const, hLogBound28⟩ := h
  refine ⟨hNPos7, ?_, hLogBound28⟩
  have hGammaNeZero : K.Γ ≠ 0 := by
    rintro hΓ
    rw [hΓ] at hdvd
    exact hNPos7 (by simpa using hdvd)
  have hOneLeGamma : (1 : ℝ) ≤ (K.Γ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hGammaNeZero
  have hOneLeGammaFourth : (1 : ℝ) ≤ (K.Γ : ℝ) ^ 4 := one_le_pow₀ hOneLeGamma
  have hNNonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  rcases le_or_gt (K.scale11.Y ^ K.scale11.n * (g.β * K.scale11.T) ^ (cF : ℝ)) 0 with h0 | h0
  · exact h0.trans hNNonneg
  · exact (le_mul_of_one_le_right h0.le hOneLeGammaFourth).trans affine_height_le_projection_add_const

theorem PrimePowerSetup.extension_of_admissible_moduli (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) {N : κ → ℕ} (h : ∀ α, K.IsAdmissibleModulus2 (N α)) :
    K.U.IsAdmissibleExtension N := by
  intro α
  obtain ⟨hNPos7, affine_height_le_projection_add_const, hLogBound28⟩ := h α
  refine ⟨hNPos7, affine_height_le_projection_add_const, ?_⟩
  have h1 : (1 : ℝ) ≤ cardBound := by linarith [K.cardBound_ge_hundred]
  have hCardBoundLePowThirty : cardBound ≤ cardBound ^ 30 := le_self_pow₀ h1 (by norm_num)
  rw [K.scaleAgreement.2.2.2.1, K.T_eq]
  linarith

def PrimePowerSetup.IsAdmissibleProfileFamily (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) {ν : Type} (AlgNumbers : ν → ℕ)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ i, IsDecreasingProfile sc.n (a i) ∧ g.IsBandConstant (a i) ∧ ∀ m μ, a i m μ ≤ 1) ∧ ∀ γ, K.IsAdmissibleModulus2 (AlgNumbers γ)

theorem PrimePowerSetup.extension_of_strong_moduli (K : PrimePowerSetup w c₂ cF sc g cardBound σ p κ) {N : κ → ℕ} (h : ∀ α, K.IsAdmissibleModulus4 (N α)) :
    K.U.IsAdmissibleExtension N :=
  K.extension_of_admissible_moduli fun α => K.admissible_of_strong_modulus (h α)

end ZeroEstimates.Field.Quantitative2.LowerBound
