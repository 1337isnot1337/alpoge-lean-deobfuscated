/- Reading edition
Computes the wide parameter count at β = 1/20 and bounds the full dyadic index count by
640000 times the selected count.
-/

module
public import P.Zeta.S.SelectedThresholdProfileConcentration
public import P.Zeta.P.PlateauScaleSeparationBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound.PlateauNumericalBounds

open ZetaTheory.SieveParams

theorem card_wide_parameters_one_twentieth (Φ : Type) [Fintype Φ] (n : ℕ) :
    (Fintype.card (GridParameters Φ (1 / 20) n) : ℝ) = Fintype.card (Φ × Fin (n + 1)) * (1200 * n + 1) := by
  show (Fintype.card ((Φ × Fin (n + 1)) × Fin (segmentDegree (1 / 20) n + 1)) : ℝ) = _
  rw [Fintype.card_prod (Φ × Fin (n + 1)), Fintype.card_fin]; push_cast; rw [cast_width_one_twentieth]

theorem plateau_selected_card_bounds (Φ : Type) [Fintype Φ] [Nonempty Φ] (n h₀ : ℕ) (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    (1 : ℝ) ≤ Fintype.card (TaggedSmallIndex Φ (1 / 20) n h₀ × Fin (n + 1)) ∧
    (Fintype.card (TaggedSmallIndex Φ (1 / 20) n h₀ × Fin (n + 1)) : ℝ) ≤
      Fintype.card (Φ × Fin (n + 1)) * (1200 * n + 1) * 2 ^ h₀ ∧
    (Fintype.card (Φ × Fin (n + 1)) : ℝ) * (1200 * n + 1) * 2 ^ h₀ ≤
      640000 * Fintype.card (TaggedSmallIndex Φ (1 / 20) n h₀ × Fin (n + 1)) := by
  haveI := selected_pairs_nonempty (r := n) hh
  haveI : Nonempty (TaggedSmallIndex Φ (1 / 20) n h₀) := inferInstanceAs (Nonempty (Φ × _))
  have hNNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hΦ : (0 : ℝ) ≤ Fintype.card Φ := Nat.cast_nonneg _
  have e1 : Fintype.card (TaggedSmallIndex Φ (1 / 20) n h₀) = Fintype.card Φ * Fintype.card (SmallIndexPair (1 / 20) n h₀) :=
    Fintype.card_prod Φ (SmallIndexPair (1 / 20) n h₀)
  have eL : (Fintype.card (TaggedSmallIndex Φ (1 / 20) n h₀ × Fin (n + 1)) : ℝ) =
      Fintype.card Φ * Fintype.card (SmallIndexPair (1 / 20) n h₀) * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, e1]; push_cast; ring
  have hCardEq : (Fintype.card (Φ × Fin (n + 1)) : ℝ) = Fintype.card Φ * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  refine ⟨by exact_mod_cast Fintype.card_pos, ?_, ?_⟩
  · have h1 := card_selected_indices_le Φ (1 / 20) n h₀
    rw [e1] at h1
    have h2 : (Fintype.card Φ * Fintype.card (SmallIndexPair (1 / 20) n h₀) : ℝ) ≤
        Fintype.card Φ * ((segmentDegree (1 / 20) n + 1) * 2 ^ h₀) := by exact_mod_cast h1
    rw [cast_width_one_twentieth] at h2
    rw [eL, hCardEq]
    linarith only [mul_le_mul_of_nonneg_right h2 (by linarith only [hNNonneg] : (0 : ℝ) ≤ n + 1)]
  · have h1 := full_card_le_mul_selected_card (r := n) hh
    push_cast at h1; rw [cast_width_one_twentieth] at h1
    rw [eL, hCardEq]
    linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg hΦ (by linarith only [hNNonneg] : (0 : ℝ) ≤ n + 1))]

end ZetaTheory.SieveParams.towerOutputBound.PlateauNumericalBounds
