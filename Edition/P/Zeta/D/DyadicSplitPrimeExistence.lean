/- Reading edition
Deduces from a Frobenius-share asymptotic hypothesis that every sufficiently large dyadic
interval [X, 2X] contains a prime whose identity Frobenius share equals one.
-/

module

public import P.Zeta.I.IdentityFrobeniusShareDichotomy
public import P.Zeta.D.DyadicPrimePowerSumBounds
public import P.Zeta.F.FrobeniusShareAndSublinearBounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.PrimeScaleAux

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem exists_split_prime_in_dyadic (hC : ChebotarevEquidistributed (frobeniusShare L)) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∃ q₀ : ℕ, q₀.Prime ∧ frobeniusShare L 1 q₀ = 1 ∧ X ≤ q₀ ∧ (q₀ : ℝ) ≤ 2 * X := by
  obtain ⟨C, hC'⟩ := hC 0
  obtain ⟨X₀, hThreshold⟩ := exists_sublinear_error_lt_div (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) C
    (by exact_mod_cast Fintype.card_pos)
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hX1, hlt⟩ := hThreshold X hX
  by_contra hNonzero
  push_neg at hNonzero
  have H : ∀ p : ℕ, p.Prime → X ≤ p → (p : ℝ) ≤ 2 * X → frobeniusShare L 1 p = 0 := by
    intro p hp hPrimeCondition hp2
    by_contra h0
    have hpos : 0 < frobeniusShare L 1 p := lt_of_le_of_ne (frobeniusShare_nonneg2 1 p) (Ne.symm h0)
    have h1 := frobeniusShare_one_eq_one_of_pos hpos
    have h2 := hNonzero p hp h1 hPrimeCondition
    linarith
  have hFamilyEstimate := primePowerSum_dyadic_le_of_no_primes (frobeniusShare L) (fun c p => frobeniusShare_nonneg2 c p)
    (fun c p => frobeniusShare_le_one2 c p) hX1 H
  have h2 := hC' 1 (2 * X) (by linarith)
  have h1 := hC' 1 X hX1
  rw [abs_le] at h2 h1
  have e : 2 * X / (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = 2 * (X / Fintype.card (L ≃ₐ[ℚ] L)) := by ring
  linarith [h2.1, h1.2]

end ZetaTheory.PrimeScaleAux
