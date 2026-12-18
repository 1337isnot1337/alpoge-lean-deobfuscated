/- Reading edition
Defines encodedLevelBound, CertificateFamily via auxiliaryPolynomialExists, and
uniformIntegerVanishing via PrimeSelectionVanishing, proving its monotonicity in J₀ and Q.
-/

import P.Arithmetic.W.WittProductUnitAndHeightAssembly
import P.Arithmetic.C.ComputableNaturalArithmetic

section

namespace ArithmeticCore
open HeightElimination

def encodedLevelBound (s : ℕ) (levelParam kf : ℕ → ℕ) (d t : ℕ) : ℕ := requiredDegree d (exponentR d t) s
    (certificateScaleIndex s d t) (levelParam (certificateScaleIndex s d t)) (kf (certificateScaleIndex s d t))

def uniformIntegerVanishing (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → PrimeSelectionVanishing ι κ φ n s k (B k) (B k)
def CertificateFamily (s : ℕ) (levelParam kf : ℕ → ℕ) : Prop := ∀ l, auxiliaryPolynomialExists s l (levelParam l) (kf l)

theorem PrimeSelectionVanishing.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : PrimeSelectionVanishing ι κ φ n s k J₀ Q) (hJLe : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : PrimeSelectionVanishing ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 hFinalHyp
  have hPolynomialBoundAnti : ∀ {f : MvPolynomial ι ℤ}, PolynomialBound k Q₁ J f → PolynomialBound k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (integer_log_height_nonneg _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 hJLe).trans h1) h2 (fun i => ⟨hPolynomialBoundAnti (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨hPolynomialBoundAnti ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 hFinalHyp

end ArithmeticCore
