/- Reading edition
Defines computable bounds of the form twice the theta height at most (g plus 1/(n+1))
times log discriminant plus a constant, with Faltings height variants, and derives the
ε-version.
-/

module
public import P.AbelianHeights.T.TopFormHeightOverThetaFields

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Height Module

def thetaHeightBoundWith (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      finrank ℚ L = d → isScaledEmbedding i (thetaConstant M τ) y →
        2 * logHeight y ≤ (g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C g n M d

def computableThetaHeightBound : Prop :=
  ∃ (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ),
    Computable₂ M₀ ∧ Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
      thetaHeightBoundWith M₀ C

def faltingsHeightBoundWith (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ g n ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ThetaCharacteristic g M → L),
      finrank ℚ L = d → isScaledEmbedding i (thetaConstant M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) → thetaIdealDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F),
        isThetaRealization L i τ M F ρ → ∀ m : ImportedTopFormModel L (thetaFunctionField hM ρ) g, m.Regular2 →
          m.relFaltingsHeight2 ≤
            (((g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C g n M d : ℝ) : EReal)

def computableFaltingsHeightBound : Prop :=
  ∃ (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ),
    Computable₂ M₀ ∧ Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
      faltingsHeightBoundWith M₀ C

def diagonalLogSumBoundWith (M₀ : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, 0 < M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M →
    HeightLowerBound2 g M ((thetaFrameExponent g : ℝ) - 1 / (n + 1 : ℝ)) (fun d => (C g n M d : ℝ))

def rationalFunctionHeightBoundWith (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M → ∀ n : ℕ,
    HeightUpperBound g M (1 / (n + 1 : ℝ)) (fun d => (C g n M d : ℝ))

theorem thetaHeightDiscriminantBound_of_bound {M₀ : ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ → ℕ} (h : thetaHeightBoundWith M₀ C) :
    thetaHeightDiscriminantBound := by
  intro g ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨hpos, h'⟩ := h g n
  refine ⟨M₀ g n, hpos, fun M hM hdvd d => ⟨C g n M d, fun τ hτ L _ _ i y hd hy => ?_⟩⟩
  have key := h' M hM hdvd d τ hτ L i y hd hy
  have hD : 0 ≤ Real.log |(discr L : ℝ)| := log_abs_discr_nonneg48 L
  have : (g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| ≤ (g + ε) * Real.log |(discr L : ℝ)| :=
    mul_le_mul_of_nonneg_right (by linarith) hD
  linarith

theorem thetaHeightDiscriminantBound_of_computable (h : computableThetaHeightBound) : thetaHeightDiscriminantBound := by
  obtain ⟨M₀, C, -, -, hC⟩ := h
  exact thetaHeightDiscriminantBound_of_bound hC

end ArithmeticCore.AbelianHeights2
