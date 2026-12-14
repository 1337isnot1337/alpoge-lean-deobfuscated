import RationalAbc.Harmonic
import RationalAbc.Parameters
import RationalAbc.Reduction

/-!
# Applying a finite bound to a large abc triple

The same bound B controls two thresholds, the minimum height and a coefficient
restriction. We evaluate B at the chosen dimensions and increase both thresholds
by two. This ensures the cutoff is at least two, even when B vanishes.

This is a conditional translation of the assembly step in project 11. The
polynomial certificate and the finite bound are predicates supplied by the
caller. The harmonic inequality and parameter checks are proved separately.
-/

namespace RationalAbcReading

-- Project 11 · P.M41697 · lines 15–16
abbrev VariableIndex (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r
abbrev FactorIndex (r : ℕ) : Type := Fin 3 × Fin r ⊕ Fin 2

/-- In P.M41697, lines 48–50, the arguments are r, m, D, N, κ. Each prime
larger than r and κ must have a nonzero homogeneous polynomial in two
variables of degree at most κ satisfying a submodule membership condition. -/
abbrev Certificate := ℕ → ℕ → ℕ → ℕ → ℕ → Prop

/-- P.M56484, lines 90–101. After the three finite types come n, s, k, J₀, Q.
The original assertion finds a suitable prime with a vanishing property
for a system of integer polynomials. -/
abbrev FiniteBound :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop

-- P.M98778, lines 16–22. Increasing J₀ and Q restricts the admissible input data.
def FiniteBoundMonotone (C : FiniteBound) : Prop :=
  ∀ {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ},
    C ι κ φ n s k J₀ Q → J₀ ≤ J₁ → Q ≤ Q₁ → C ι κ φ n s k J₁ Q₁

-- P.M09223, lines 38–41. The same function bounds both thresholds.
def UniformFiniteBound (C : FiniteBound) (B : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ),
    Fintype.card ι ≤ a → Fintype.card κ ≤ a → Fintype.card φ ≤ a →
    0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (B a s n k) (B a s n k)

-- P.M41697, lines 52–53. The analytic estimate is the input to the certificate construction.
def CertificateFromBalance (cert : Certificate) : Prop :=
  ∀ (r m D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m → 1 ≤ i → 1 ≤ N →
    HarmonicBalance 3 m D i N T → cert r m D N (certificateDegreeBound 2 m N)

-- P.M41697, lines 107–108. This implication contains the arithmetic of abc.
def LogBoundFromCertificate (cert : Certificate) (C : FiniteBound) : Prop :=
  ∀ j r m D N κ k B : ℕ, 0 < j → 0 < r → 1 ≤ m → 2 * D ≤ N →
    DegreeBalance j r m D N → requiredSize r N κ ≤ k → 2 ≤ B → cert r m D N κ →
    C (VariableIndex r) (Fin 3) (FactorIndex r) (m + 1) 2 k B B → LogRadicalAbove j B

/-- Specialize the reduction in P.M09223, lines 49–50, using the actual
dyadic estimate and parameter bounds. The proof follows P.M38351, lines 6–26. -/
theorem logRadicalAbove_of_certificates {cert : Certificate} {C : FiniteBound}
    (mono : FiniteBoundMonotone C) (build : CertificateFromBalance cert)
    (deduce : LogBoundFromCertificate cert C) (B : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hB : UniformFiniteBound C B) (j : ℕ) (hj : 2 ≤ j) : LogRadicalAbove j (cutoffAt B j) := by
  obtain ⟨hBalance, hScale, hCard, hDepthSize⟩ := parameters_admissible j hj
  have hDepth : 1 ≤ depth j := Nat.one_le_two_pow
  have hT : (0 : ℝ) < 20 * (scaleParameter j : ℝ) / Real.log 2 := by
    have : (1000 : ℝ) ≤ scaleParameter j := by exact_mod_cast hScale
    exact div_pos (by linarith) (Real.log_pos one_lt_two)
  -- Use m = 2^h and i = 5t in the analytic input to the certificate construction.
  have hCert : cert (rankParameter j) (depth j) (degreeParameter j) (ambientDegree j)
      (certificateDegreeBound 2 (depth j) (ambientDegree j)) :=
    build _ _ _ (5 * scaleParameter j) _ _ hT hDepth (by omega) (by unfold ambientDegree; omega)
      (dyadic_balance (depthExponent j) (scaleParameter j) hScale)
  -- The three cardinalities are 3r + 5, 3 and 3r + 2, so take a = 3r + 5.
  have hFinite := hB (VariableIndex (rankParameter j)) (Fin 3) (FactorIndex (rankParameter j))
    (depth j + 1) 2 (3 * rankParameter j + 5) (instanceSize j)
    (by simp [Fintype.card_sum, Fintype.card_prod]; omega)
    (by simp)
    (by simp [Fintype.card_sum, Fintype.card_prod])
    (by omega) hCard (by omega) hDepthSize (by omega)
  refine deduce j (rankParameter j) (depth j) (degreeParameter j) (ambientDegree j) _
    (instanceSize j) _ (by omega) (by unfold rankParameter; omega) hDepth
    (by unfold ambientDegree; omega) hBalance le_rfl (by unfold cutoffAt; omega) hCert ?_
  exact mono hFinite (by unfold cutoffAt; omega) (by unfold cutoffAt; omega)

end RationalAbcReading
