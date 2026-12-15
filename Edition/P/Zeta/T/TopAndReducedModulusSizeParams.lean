/- Reading edition
Verifies the size-parameter conditions for a bounded profile at both the top modulus and
the reduced-exponent modulus whenever the cover parameters lie within bounds and the
height-approximation condition holds.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.H.HeightApproximationModulusSelection

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.AdditiveCouplingBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem size_params_top : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (a : GaloisWeightFamily L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → GaloisWeightFamily.On2 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.AdmissibleModulus m r E.top →
      E.SizeParams m a E.top ∧ E.SizeParams m a (E.complementModulus E.υ) := by
  obtain ⟨c, hc⟩ := StageChainGram.admissible_extension_of_height_approximation (L := L)
  refine ⟨c, fun E hE m r a hm hMAux hmn ha hr hS => ?_⟩
  have hadm := hc E hE m r E.top hm hMAux hmn hr hS
  refine ⟨⟨hm, hmn, hMAux, ha, hadm⟩, ⟨hm, hmn, hMAux, ha, ?_⟩⟩
  obtain ⟨hS1, hS2, -⟩ := hS
  have hFiveLeP : 5 ≤ E.P := E.primeBound
  have hUpsLeCeilZPow : E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have h1 : E.P ^ E.υ ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := by
      have h2 : E.P ^ E.υ ≤ E.P ^ r * E.Υ ^ 2 := by
        show E.P ^ E.υ ≤ E.P ^ r * (E.P ^ E.υ) ^ 2
        calc E.P ^ E.υ ≤ (E.P ^ E.υ) ^ 2 := Nat.le_self_pow (by norm_num) _
          _ ≤ E.P ^ r * (E.P ^ E.υ) ^ 2 := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
      exact h2.trans hS2
    exact (Nat.pow_le_pow_iff_right (by omega)).1 h1
  have hFactorMulUpsilonEqTop : E.complementModulus E.υ * E.Υ = E.top := by
    show E.P ^ (⌈E.Z ^ 5⌉₊ - E.υ) * E.P ^ E.υ = E.P ^ ⌈E.Z ^ 5⌉₊
    rw [← pow_add, Nat.sub_add_cancel hUpsLeCeilZPow]
  have htop : (E.complementModulus E.υ : ℝ) * E.Υ = E.top := by exact_mod_cast hFactorMulUpsilonEqTop
  have hOneLeUpsilon : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne E.Υ)
  have hOneLeLo : 1 ≤ E.sc.lo := by
    obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.width_params_exist
    have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
    have hOneLeBeta : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
    have hOneLeBetaT : 1 ≤ E.g.β * E.sc.T := by nlinarith
    exact le_trans (one_le_pow₀ hOneLeBetaT) hlo
  have hLoLeUpsilon : E.sc.lo ≤ E.Υ := by
    have h1 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have h := E.hLoLower
      show E.sc.lo ^ 2 ≤ ((E.P ^ E.υ : ℕ) : ℝ)
      push_cast
      exact h
    nlinarith
  have hOneLeFactor : (1 : ℝ) ≤ E.complementModulus E.υ := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (E.complementModulus E.υ))
  refine ⟨?_, ?_⟩
  · rcases lt_or_ge (E.sc.Y ^ m) 0 with hneg | hnn
    · have h : E.sc.Y ^ m * E.sc.lo < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
      linarith
    · have h1 : E.sc.Y ^ m * E.Υ * E.Υ ≤ E.complementModulus E.υ * E.Υ := by
        rw [htop]
        nlinarith
      have h2 : E.sc.Y ^ m * E.Υ ≤ E.complementModulus E.υ := le_of_mul_le_mul_right h1 (by linarith)
      exact le_trans (mul_le_mul_of_nonneg_left hLoLeUpsilon hnn) h2
  · have hle : (E.complementModulus E.υ : ℝ) ≤ E.top := by
      rw [← htop]
      nlinarith
    have hLogFactorLeLogTop : Real.log (E.complementModulus E.υ) ≤ Real.log E.top := Real.log_le_log (by linarith) hle
    have hCardNonneg : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_left hLogFactorLeLogTop hCardNonneg) hadm.2

end ZetaTheory.ZeroDensityData2.AdditiveCouplingBounds

end
