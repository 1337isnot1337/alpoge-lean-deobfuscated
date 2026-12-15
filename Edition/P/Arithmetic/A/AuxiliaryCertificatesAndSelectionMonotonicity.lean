/- Reading edition
Defines families of auxiliary polynomial certificates and proves that increasing both
threshold parameters preserves the prime selection bound.
-/

import P.Arithmetic.M.MonomialBoundsAndIntegralNorms
import P.Arithmetic.N.NumberFieldReductionAndDegreeEstimates
import P.Arithmetic.C.ComputableNaturalArithmeticPart2

section

namespace ArithmeticCore
open HeightElimination

def CertificateFamily (s : ℕ) (kb2 kf : ℕ → ℕ) : Prop := ∀ l, auxiliaryPolynomialExists s l (kb2 l) (kf l)

theorem PrimeSelectionBound.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : PrimeSelectionBound ι κ φ n s k J₀ Q) (hIndexJ : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : PrimeSelectionBound ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 hFinalHyp
  have hPolynomialBoundMono : ∀ {f : MvPolynomial ι ℤ}, SmallHeight2 k Q₁ J f → SmallHeight2 k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (integer_log_height_nonneg8 _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 hIndexJ).trans h1) h2 (fun i => ⟨hPolynomialBoundMono (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨hPolynomialBoundMono ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 hFinalHyp

end ArithmeticCore
