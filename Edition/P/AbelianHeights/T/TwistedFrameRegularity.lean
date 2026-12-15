/- Reading edition
Shows twisted frame coordinates are complex-line differentiable and continuous on the
Siegel domain, then applies a general principle to deduce the twisted frame statement.
-/

module

public import P.AbelianHeights.T.ThetaModularFormVanishingRoadmap

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

private lemma complex_line_differentiable_const_mul {g : ℕ} (a : ℂ) {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : complexLineDifferentiable F) : complexLineDifferentiable (fun τ => a * F τ) :=
  fun τ hτ D => (hF τ hτ D).const_mul a

private lemma mem_positiveImaginarySymmetricPart2 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) :
    τ ∈ positiveImaginarySymmetricPart g := by
  have hT : τᵀ = τ := hτ.1
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hT]
    ext i j
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private lemma twisted_frame_coordinates_regular (hG : thetaAndFrameLineRegularity) {g M : ℕ}
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ζ : ThetaCharacteristic g M → ℂ)
    (s : ThetaCharacteristic g M ⊕ Frame g M) :
    complexLineDifferentiable (fun τ => twistedFrameCoordinates σ ζ τ s) ∧
      ContinuousOn (fun τ => twistedFrameCoordinates σ ζ τ s) (positiveImaginarySymmetricPart g) := by
  rcases s with c | f
  · obtain ⟨h₁, h₂⟩ := (hG g M).1 (σ c)
    exact ⟨complex_line_differentiable_const_mul (ζ c) h₁, continuousOn_const.mul h₂⟩
  · obtain ⟨h₁, h₂⟩ := (hG g M).2 (fun s => σ (f s))
    exact ⟨complex_line_differentiable_const_mul (∏ s, ζ (f s)) h₁, continuousOn_const.mul h₂⟩

theorem twisted_frame_assembly : polynomialContinuityReduction := by
  intro hG hP g M σ ζ G
  have h := (hP g (ThetaCharacteristic g M ⊕ Frame g M) (fun s τ => twistedFrameCoordinates σ ζ τ s)
    (twisted_frame_coordinates_regular hG σ ζ) G).2
  exact h.mono fun τ hτ => mem_positiveImaginarySymmetricPart2 hτ

end ArithmeticCore.AbelianHeights2
