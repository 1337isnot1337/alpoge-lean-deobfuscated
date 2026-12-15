/- Reading edition
Shows a profile that is r-stepped, bounded by the rounding excess profile and vanishing
off the central band satisfies the index bounds up to ⌈log 2/η⌉.
-/

module
public import P.Zeta.P.PeakWindowRampProfileDefinitions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem withinBounds_of_stepped_le_excess (hN : ParameterSet h η β r k₀) {ω : WeightSystem} {i : ℕ}
    (hst : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hle : ∀ j k, ω j k ≤ DefectVanishesOn.extendedProfile3 r η k₀ i j k)
    (hoff : ∀ j k, ¬ DefectVanishesOn.insideCentralWindow η k → ω j k = 0) : ω.withinBounds r k₀ (logTwoIndex η) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hN.one_le_r
  have hη := hN.etaPos
  have hOmegaLeOne : ∀ j k, ω j k ≤ 1 := by
    intro j k
    refine (hle j k).trans ?_
    unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, hOmegaLeOne, fun j k hj => ?_, fun j k hKOutside => ?_⟩
  · have h := hst j k
    have h0 : (0 : ℝ) ≤ ω j k := (ω j k).2
    have h1 : (0 : ℝ) ≤ ω (j + 1) k := (ω (j + 1) k).2
    have : (ω (j + 1) k : ℝ) ≤ ω j k := by nlinarith
    exact_mod_cast this
  · refine le_antisymm ((hle j k).trans (le_of_eq ?_)) (by positivity)
    have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have hNotLt : ¬ j < r := by omega
    unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
    split_ifs <;> simp_all
  · have hb : DefectVanishesOn.insideCentralWindow η k := by
      by_contra hh
      exact hKOutside (hoff j k hh)
    obtain ⟨h1, h2⟩ := hb
    have hKPos : (0 : ℝ) < k := by
      by_contra hh
      push_neg at hh
      have : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hh hη.le
      have := Real.exp_le_one_iff.mpr this
      linarith
    have hIntKPos : (0 : ℤ) < k := by exact_mod_cast hKPos
    refine ⟨le_trans hN.hKZeroNonpos hIntKPos.le, ?_⟩
    have h3 : ((k : ℝ) + 1) * η < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have : ((k : ℝ) + 1) * η = ((k + 1 : ℤ) : ℝ) * η := by push_cast; ring
      linarith
    have h4 : (k : ℝ) < Real.log 2 / η := by
      rw [lt_div_iff₀ hη]
      nlinarith
    unfold logTwoIndex
    exact Int.lt_ceil.mpr h4

end ZetaTheory.SieveParams
