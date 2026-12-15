/- Reading edition
Shows that the logarithm of the cardinality of a product of residue state spaces stays
below the squared tolerance when the index count and moduli are controlled.
-/

module

public import P.Zeta.L.LayeredModuliAndLifts

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ProductCardBound

theorem log_card_pi_le_tolerance_sq : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (copyCount3 : ι → ℕ) [∀ i, NeZero (copyCount3 i)],
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (∀ i, copyCount3 i * E.Υ ≤ E.top) →
      Real.log (Fintype.card (∀ i, ResidueVector E.w.D (copyCount3 i))) ≤ E.sc.T ^ 2 := by
  intro κ
  refine ⟨κ + 7, fun E hE => ?_⟩
  intro ι _ _ copyCount3 _ hι hqX
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hHundredLeZ
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.primeBound
  have hP0 : (0 : ℝ) < E.P := by linarith
  have hCastPos : ∀ i, (0 : ℝ) < copyCount3 i := fun i => Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (copyCount3 i)))
  have hcard : (Fintype.card (∀ i, ResidueVector E.w.D (copyCount3 i)) : ℝ) = ∏ i, (copyCount3 i : ℝ) ^ Fintype.card E.w.D := by
    simp [Fintype.card_pi, Fintype.card_fun, ZMod.card, ResidueVector]
  have hLogLeCeilMulLogP : ∀ i, Real.log (copyCount3 i) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P := by
    intro i
    have h1 : copyCount3 i ≤ E.top :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne E.Υ))) (hqX i)
    calc Real.log (copyCount3 i) ≤ Real.log (E.top : ℕ) := Real.log_le_log (hCastPos i) (by exact_mod_cast h1)
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P := by
        rw [ZeroDensityData2.top]
        push_cast
        rw [Real.log_pow]
  have hdP : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    have h1 := Real.log_le_log (pow_pos hP0 _) E.pow_le
    rw [Real.log_pow] at h1
    exact h1.trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hK : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ 2 * E.Z ^ 5 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ E.Z ^ 5 by positivity)
    have h2 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ hOneLeZ
    linarith
  have hLogPNonneg : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have h7 : 2 * E.Z ^ 5 * E.Z ≤ E.Z ^ 7 :=
    calc 2 * E.Z ^ 5 * E.Z = 2 * E.Z ^ 6 := by ring
      _ ≤ E.Z * E.Z ^ 6 := by gcongr; linarith
      _ = E.Z ^ 7 := by ring
  rw [hcard, Real.log_prod (fun i _ => (pow_pos (hCastPos i) _).ne')]
  simp_rw [Real.log_pow]
  calc _ ≤ ∑ _i : ι, 2 * E.Z ^ 5 * E.Z := Finset.sum_le_sum fun i _ =>
        calc (Fintype.card E.w.D : ℝ) * Real.log (copyCount3 i)
            ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P) :=
              mul_le_mul_of_nonneg_left (hLogLeCeilMulLogP i) (Nat.cast_nonneg _)
          _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
          _ ≤ (2 * E.Z ^ 5) * E.Z :=
              mul_le_mul hK hdP (mul_nonneg (Nat.cast_nonneg _) hLogPNonneg) (by positivity)
    _ = (Fintype.card ι : ℝ) * (2 * E.Z ^ 5 * E.Z) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.Z ^ κ * (2 * E.Z ^ 5 * E.Z) := mul_le_mul_of_nonneg_right hι (by positivity)
    _ ≤ E.Z ^ κ * E.Z ^ 7 := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = E.Z ^ (κ + 7) := by rw [pow_add]
    _ ≤ E.sc.T := hE.2.1
    _ ≤ E.sc.T ^ 2 := by nlinarith

end ProductCardBound

end ZetaTheory.ZeroDensityData2

end
