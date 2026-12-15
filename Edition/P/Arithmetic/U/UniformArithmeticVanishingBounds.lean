/- Reading edition
Defines an encoded parameter and uniform bounds for integer vanishing and bounded
conclusions, then proves monotonicity in the two vanishing thresholds.
-/

import P.Arithmetic.W.WittProductUnitAndHeightAssembly
import P.Arithmetic.C.ComputableNaturalArithmetic

section

namespace ArithmeticCore
open HeightElimination

def encodedLevelBound (s : ℕ) (nf kf : ℕ → ℕ) (d t : ℕ) : ℕ := requiredDegree d (exponentR d t) s (lambdaNNReal s d t) (nf (lambdaNNReal s d t)) (kf (lambdaNNReal s d t))

def uniformIntegerVanishing (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → PrimeSelectionBound ι κ φ n s k (B k) (B k)
def CertificateFamily (s : ℕ) (nf kf : ℕ → ℕ) : Prop := ∀ l, auxiliaryPolynomialExists s l (nf l) (kf l)

theorem PrimeSelectionBound.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : PrimeSelectionBound ι κ φ n s k J₀ Q) (hIndexJ : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : PrimeSelectionBound ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 h6
  have hLift4 : ∀ {f : MvPolynomial ι ℤ}, PolynomialBound k Q₁ J f → PolynomialBound k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (integer_log_height_nonneg _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 hIndexJ).trans h1) h2 (fun i => ⟨hLift4 (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨hLift4 ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 h6

end ArithmeticCore
