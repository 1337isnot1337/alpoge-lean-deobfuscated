/- Reading edition
Assuming band approximants exist, bounds below the chain pairing of the projected shift
with the part output at attached primes by damped mass terms minus a small error.
-/

module

public import P.Zeta.B.BandApproximantSupportEstimate
public import P.Zeta.E.EventualSectorPieceEstimate
public import P.Zeta.B.BandApproximantIndexEstimate
public import P.Zeta.D.DampedQuadraticFlatBound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem RefinedSetup.chain_lower_bound_hPart_at_attached_primes (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
      ∀ p ∈ R.attachedSuppAtQ,
        ∑ ν : Fin Support2.N, (R.r' * Support2.a₀ * dampedMass (Real.log Support2.x) (R.S (.inl ν)) -
            Support2.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log Support2.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
            Support2.I * Support2.a₀ * Support2.x ^ (-8 : ℝ) ≤
          (R.chain2 p.1).b (R.gatheredBoxSum X) ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := SectorPieceBounds.band_approximant_support_bound hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := SectorPieceBounds.gridWindowComplement hH β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := SectorPieceBounds.band_approximant_index_bound hH β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := SectorPieceBounds.damped_quadratic_le_flat_sum (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun bound5 hc windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₁, g₁⟩ := h₁ bound5 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨x₂, g₂⟩ := h₂ bound5 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨x₃, g₃⟩ := h₃ bound5 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨x₄, g₄⟩ := h₄ bound5 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) windowProfileFamily2 upperExponent c B
  refine ⟨max (max (max x₁ x₂) (max x₃ x₄)) 1, fun Support2 R hx X blockPoints hXAux p hp => ?_⟩
  have hx0 : max (max x₁ x₂) (max x₃ x₄) ≤ Support2.x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ Support2.x := le_trans (le_max_right _ _) hx
  have hB := g₁ Support2 R (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx0) p hp X blockPoints hXAux
  have hP := g₂ Support2 R (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx0) p hp X blockPoints hXAux
  have hF := g₃ Support2 R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx0) p hp X blockPoints hXAux
  have hN := g₄ Support2 R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx0) p hp
  have hε0 : 0 ≤ (Support2.I : ℝ) * Support2.a₀ * Support2.x ^ (-8 : ℝ) := by
    have hZNonneg : (0 : ℝ) ≤ R.Z := le_trans (by norm_num) R.hundred_le
    have hh : 0 ≤ Support2.h := le_trans (pow_nonneg hZNonneg _) R.hZPowLeH
    have ha : 0 ≤ Support2.a₀ := by unfold ZeroDensityData.a₀; exact mul_nonneg hh (by linarith)
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha) (Real.rpow_nonneg (by linarith) _)
  set ε : ℝ := (Support2.I : ℝ) * Support2.a₀ * Support2.x ^ (-8 : ℝ) with hε
  have hI : (1 : ℝ) ≤ Support2.I := by exact_mod_cast R.I_pos
  have hcard : (Fintype.card R.ComponentIndex2 : ℝ) * (ε / (2 * (Fintype.card R.ComponentIndex2 : ℝ))) ≤ ε / 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card R.ComponentIndex2) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul]; linarith
    · have hc0 : (0 : ℝ) < Fintype.card R.ComponentIndex2 := Nat.cast_pos.mpr h0
      rw [show (Fintype.card R.ComponentIndex2 : ℝ) * (ε / (2 * (Fintype.card R.ComponentIndex2 : ℝ))) = ε / 2 * ((Fintype.card R.ComponentIndex2 : ℝ) / (Fintype.card R.ComponentIndex2 : ℝ)) by ring, div_self hc0.ne', mul_one]
  have hcs : (Fintype.card R.ComponentIndex2 : ℝ) = (Support2.N : ℝ) + (Fintype.card (Fin Support2.I × Fin R.componentInterval) : ℝ) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
  have hsum : (Support2.N : ℝ) * (ε / (4 * (Fintype.card R.ComponentIndex2 : ℝ))) + (Support2.N : ℝ) * (ε / (4 * (Fintype.card R.ComponentIndex2 : ℝ))) +
      (Fintype.card (Fin Support2.I × Fin R.componentInterval) : ℝ) * (ε / (2 * (Fintype.card R.ComponentIndex2 : ℝ))) ≤ ε / 2 := by
    have h2 : (Support2.N : ℝ) * (ε / (4 * (Fintype.card R.ComponentIndex2 : ℝ))) + (Support2.N : ℝ) * (ε / (4 * (Fintype.card R.ComponentIndex2 : ℝ))) +
        (Fintype.card (Fin Support2.I × Fin R.componentInterval) : ℝ) * (ε / (2 * (Fintype.card R.ComponentIndex2 : ℝ))) = ((Support2.N : ℝ) + (Fintype.card (Fin Support2.I × Fin R.componentInterval) : ℝ)) * (ε / (2 * (Fintype.card R.ComponentIndex2 : ℝ))) := by ring
    rw [h2, ← hcs]; exact hcard
  have a1 := Finset.sum_le_sum (s := Finset.univ) fun ν _ => hN ν
  have hSumFLe := Finset.sum_le_sum (s := Finset.univ) fun ν _ => hF ν
  have a2 := Finset.sum_le_sum (s := Finset.univ) fun bi _ => hP bi
  simp only [Fintype.sum_sum_type] at hB
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    smul_neg] at a1 hSumFLe a2 hB ⊢
  linarith

end ZetaTheory
