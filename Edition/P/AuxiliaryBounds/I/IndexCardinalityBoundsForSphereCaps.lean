/- Reading edition
Proves 3d ≤ 2^d for d ≥ 4 and its real consequence, then bounds index set cardinalities
for sphere cap inputs by T⁴ and T⁸.
-/

module
public import P.AuxiliaryBounds.S.SphereCapTranslatedCopyData
public import P.AuxiliaryBounds.P.PrimeCountingCardinalityBounds
public import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace DepthBounds

theorem three_mul_le_two_pow {d : ℕ} (hd : 4 ≤ d) : 3 * d ≤ 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

theorem three_mul_le_of_two_pow_le {d : ℕ} {T : ℝ} (h2 : (2 : ℝ) ^ d ≤ T) (hT : 100 ≤ T) :
    3 * (d : ℝ) ≤ T := by
  rcases le_or_gt d 33 with hd | hd
  · have : (d : ℝ) ≤ 33 := by exact_mod_cast hd
    linarith
  · have h3 : ((3 * d : ℕ) : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast three_mul_le_two_pow (by omega)
    push_cast at h3
    linarith

end DepthBounds

theorem card_index_bounds_of_sphereCapInput : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
    (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) ≤ sc.T ^ 4 ∧
      (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) *
        (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1) ≤ sc.T ^ 8 := by
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s h
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTNonneg : (0 : ℝ) ≤ sc.T := by linarith
  have hcard : (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) =
      (Ps.card : ℝ) * ((Fintype.card κ : ℝ) * (2 * (sc.n : ℝ) + 1)) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    push_cast
    ring
  rcases Ps.eq_empty_or_nonempty with hPs | ⟨p, hp⟩
  · rw [hcard, hPs]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨by positivity, by positivity⟩
  set d : ℕ := Fintype.card w.D with hdDef
  have hFinrank : (Module.finrank ℚ L : ℝ) = d := by exact_mod_cast Module.finrank_eq_card_basis w.b
  have hP : (Ps.card : ℝ) ≤ d * sc.T := by rw [← hFinrank]; exact h.card_le_finrank_mul_T
  have hP1 : (1 : ℝ) ≤ Ps.card := by exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
  have hk : (Fintype.card κ : ℝ) ≤ sc.T := h.card
  have hn : (sc.n : ℝ) ≤ sc.T := sc.n_le_T2
  have hm : 2 * (sc.n : ℝ) + 1 ≤ 3 * sc.T := by linarith
  have hTwoPowLe : (2 : ℝ) ^ d ≤ sc.T := by
    obtain ⟨-, -, hTwoPowD, -⟩ := h.primeDivisors p hp
    have h2 : (2 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.two_le
    exact (pow_le_pow_left₀ (by norm_num) h2 d).trans hTwoPowD
  have hThreeDLe : 3 * (d : ℝ) ≤ sc.T := DepthBounds.three_mul_le_of_two_pow_le hTwoPowLe hT
  have hOneLeD : (1 : ℝ) ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hP
      linarith
    · exact_mod_cast h0
  have hDLeT : (d : ℝ) ≤ sc.T := by linarith
  have hA : (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) ≤ 3 * d * sc.T ^ 3 := by
    rw [hcard]
    calc (Ps.card : ℝ) * ((Fintype.card κ : ℝ) * (2 * (sc.n : ℝ) + 1))
        ≤ (d * sc.T) * (sc.T * (3 * sc.T)) :=
          mul_le_mul hP (mul_le_mul hk hm (by positivity) hTNonneg) (by positivity) (by positivity)
      _ = 3 * d * sc.T ^ 3 := by ring
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · calc (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) ≤ 3 * d * sc.T ^ 3 := hA
      _ ≤ sc.T * sc.T ^ 3 := by gcongr
      _ = sc.T ^ 4 := by ring
  · have hnl : (sc.n : ℝ) * Real.log sc.Y ≤ sc.T := sc.depthBound2
    have hOneLeDSq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hOneLeD
    have hOneLeDSqT : (1 : ℝ) ≤ (d : ℝ) ^ 2 * sc.T := one_le_mul_of_one_le_of_one_le hOneLeDSq (by linarith)
    have hmul : 2 * (d : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) ≤ 2 * (d : ℝ) ^ 2 * sc.T :=
      mul_le_mul_of_nonneg_left hnl (by positivity)
    have hLogBound : 2 * (d : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 ≤ 3 * (d : ℝ) ^ 2 * sc.T := by
      have : 2 * (d : ℝ) ^ 2 * sc.n * Real.log sc.Y = 2 * (d : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) := by ring
      linarith
    calc (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) * (2 * (d : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1)
        ≤ (Fintype.card (Ps × κ × Fin (2 * sc.n + 1)) : ℝ) * (3 * (d : ℝ) ^ 2 * sc.T) :=
          mul_le_mul_of_nonneg_left hLogBound hCardNonneg
      _ ≤ (3 * d * sc.T ^ 3) * (3 * (d : ℝ) ^ 2 * sc.T) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = (3 * d) * (3 * d) * d * sc.T ^ 4 := by ring
      _ ≤ sc.T * sc.T * sc.T * sc.T ^ 4 := by gcongr
      _ = sc.T ^ 7 := by ring
      _ ≤ sc.T ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)

end ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels
