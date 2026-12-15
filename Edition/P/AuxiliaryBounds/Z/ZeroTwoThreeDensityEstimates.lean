/- Reading edition
Shows uniform limit density scales under powers of p, bounds the density at the points 0,
2, 3 between two linear functions, and controls a weighted average off and on the joined
unit set.
-/

module
public import P.PrimeCoordinates.I.InterpolationFormulaForAdmissibleWeights
public import P.PrimeCoordinates.T.ThreePointDensityAndEvaluationAtSix
public import P.AuxiliaryBounds.L.LogWindowEnergyDecomposition

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.ImportedGap

variable {p : ℕ} [Fact p.Prime]

theorem uniformLimitDensity_pow_smul (N : Finset (OnePoint (ZMod p))) (n : ℕ) (ω : ℝ≥0) :
    uniformLimitDensity N ((p : ℝ≥0) ^ n * ω) = (p : ℝ≥0) ^ n * uniformLimitDensity N ω := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    have h := (limitDensity_mul_prime N (fun _ => (p : ℝ≥0) ^ n * ω)).1
    rw [pow_succ', mul_assoc]
    rw [show uniformLimitDensity N ((p : ℝ≥0) * ((p : ℝ≥0) ^ n * ω)) = (p : ℝ≥0) * uniformLimitDensity N ((p : ℝ≥0) ^ n * ω) from h, ih,
      mul_assoc]

theorem uniformLimitDensity_zpow_smul (N : Finset (OnePoint (ZMod p))) (i : ℤ) (ω : ℝ≥0) :
    uniformLimitDensity N ((p : ℝ≥0) ^ i * ω) = (p : ℝ≥0) ^ i * uniformLimitDensity N ω := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · simpa [zpow_natCast] using uniformLimitDensity_pow_smul N n ω
  · have h := uniformLimitDensity_pow_smul N n ((p : ℝ≥0) ^ (-(n : ℤ)) * ω)
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, one_mul] at h
    rw [h, ← mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, one_mul]

theorem density_zeroTwoThree_le (hp : 7 ≤ p) {ω : ℝ≥0} {i : ℤ} (h₁ : 2 * (p : ℝ) ^ i < 3 * ω)
    (h₂ : 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i) :
    (uniformLimitDensity (zeroTwoThreePoints p) ω : ℝ) ≤ 3 * ω - 2 * (p : ℝ) ^ i ∧ (uniformLimitDensity (zeroTwoThreePoints p) ω : ℝ) ≤ 4 * (p : ℝ) ^ i - 3 * ω := by
  have hp0 : (p : ℝ≥0) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : (0 : ℝ) < (p : ℝ) ^ i := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) i
  set ω' : ℝ≥0 := ((p : ℝ≥0) ^ i)⁻¹ * ω with hEq15
  have hω : ω = (p : ℝ≥0) ^ i * ω' := by
    rw [hEq15, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero i hp0), one_mul]
  have hOmegaPrimeRealEq : (ω' : ℝ) = (ω : ℝ) / (p : ℝ) ^ i := by
    rw [hEq15, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_zpow, NNReal.coe_natCast, inv_mul_eq_div]
  have hd : (uniformLimitDensity (zeroTwoThreePoints p) ω : ℝ) = (p : ℝ) ^ i * uniformLimitDensity (zeroTwoThreePoints p) ω' := by
    conv_lhs => rw [hω]
    rw [uniformLimitDensity_zpow_smul, NNReal.coe_mul, NNReal.coe_zpow, NNReal.coe_natCast]
  have e1 : (p : ℝ) ^ i * (ω' : ℝ) = ω := by rw [hOmegaPrimeRealEq]; field_simp
  have hTwoLtThreeOmegaPrime : 2 < 3 * (ω' : ℝ) := by
    by_contra h; push_neg at h
    have := mul_le_mul_of_nonneg_left h hc.le
    linarith
  have h2' : 3 * (ω' : ℝ) < 4 := by
    by_contra h; push_neg at h
    have := mul_le_mul_of_nonneg_left h hc.le
    linarith
  have hw := (ImportedGap.parameter_bounds hp hTwoLtThreeOmegaPrime h2' OnePoint.infty).1
  constructor
  · rw [hd, hw]
    have := mul_le_mul_of_nonneg_left (min_le_left (3 * (ω' : ℝ) - 2) (4 - 3 * ω')) hc.le
    linarith
  · rw [hd, hw]
    have := mul_le_mul_of_nonneg_left (min_le_right (3 * (ω' : ℝ) - 2) (4 - 3 * ω')) hc.le
    linarith

theorem weighted_average_le_off_join (hp : 7 ≤ p) {η l μ : ℝ} (hEtaPos9 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l)
    (hlo : 1 ≤ lo η l) (hhi : hi2 η l ≤ p) (hμ1 : 1 ≤ μ) (hμp : μ < p) (hμ : μ ∉ joinShiftedUnit η l) {ω : ℝ≥0}
    (hMuLe5 : μ * ω ≤ l) : μ * ((3 * ω + uniformLimitDensity (zeroTwoThreePoints p) ω) / 2) ≤ l * (2 - η / 2) := by
  have hLoDef2 : lo η l = l * (1 - η / 4) := rfl
  have hHiDef2 : hi2 η l = l * (1 + η / 2) := rfl
  have hμ0 : (0 : ℝ) ≤ μ := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  by_cases hw : ∃ i : ℤ, 2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i
  · obtain ⟨i, h₁, h₂⟩ := hw
    obtain ⟨d1, d2⟩ := density_zeroTwoThree_le hp h₁ h₂
    have m1 := mul_le_mul_of_nonneg_left d1 hμ0
    have hMuMulDTwo := mul_le_mul_of_nonneg_left d2 hμ0
    have A : μ * ((3 * ω + uniformLimitDensity (zeroTwoThreePoints p) ω) / 2) ≤ 3 * l - μ * (p : ℝ) ^ i := by nlinarith
    have B : μ * ((3 * ω + uniformLimitDensity (zeroTwoThreePoints p) ω) / 2) ≤ 2 * (μ * (p : ℝ) ^ i) := by nlinarith
    by_contra hcon
    push_neg at hcon
    have hlt : μ * (p : ℝ) ^ i < hi2 η l := by rw [hHiDef2]; linarith
    have hgt : lo η l < μ * (p : ℝ) ^ i := by rw [hLoDef2]; linarith
    rcases lt_trichotomy i 0 with hISign | rfl | hISign
    · have h3 : (p : ℝ) ^ i ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hp1 (by omega)
      have h4 : (p : ℝ) * (p : ℝ) ^ (-1 : ℤ) = 1 := by
        rw [zpow_neg_one, mul_inv_cancel₀ (by positivity)]
      have h5 := mul_le_mul_of_nonneg_left h3 hμ0
      have hMuMulInvPLtOne : μ * (p : ℝ) ^ (-1 : ℤ) < 1 := by
        have hq : (0 : ℝ) < (p : ℝ) ^ (-1 : ℤ) := zpow_pos (by linarith) _
        nlinarith
      linarith
    · simp only [zpow_zero, mul_one] at hlt hgt
      exact hμ ⟨hgt, hlt⟩
    · have h3 : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ i := zpow_le_zpow_right₀ hp1 (by omega)
      rw [zpow_one] at h3
      have h5 := mul_le_mul_of_nonneg_left h3 hμ0
      nlinarith
  · push_neg at hw
    have h5 := three_point_weight_bound_outside_gaps (zeroTwoThreePoints p) ω (card_zeroTwoThree hp) (fun i h => not_lt.2 (hw i h.1) h.2)
    have hFiveDensityLeThreeOmega : 5 * (uniformLimitDensity (zeroTwoThreePoints p) ω : ℝ) ≤ 3 * ω := by exact_mod_cast h5
    have m := mul_le_mul_of_nonneg_left hFiveDensityLeThreeOmega hμ0
    have m' := mul_le_mul_of_nonneg_left hη hl.le
    nlinarith

theorem weighted_average_eq_on_join (hp : 7 ≤ p) {η l μ : ℝ} (hEtaPos9 : 0 < η) (hη : η ≤ 1 / 5) (hl : 0 < l)
    (hμ : μ ∈ joinShiftedUnit η l) {ω : ℝ≥0} (hω : μ * ω = l) :
    μ * ((3 * ω + uniformLimitDensity (zeroTwoThreePoints p) ω) / 2) = min (3 * l - μ) (2 * μ) ∧ ∀ s, squareInterp (zeroTwoThreePoints p) ω s = s := by
  obtain ⟨h1, h2⟩ := hμ
  have hLoDef2 : lo η l = l * (1 - η / 4) := rfl
  have hHiDef2 : hi2 η l = l * (1 + η / 2) := rfl
  rw [hLoDef2] at h1
  rw [hHiDef2] at h2
  have hμ0 : 0 < μ := by nlinarith
  have m1 := mul_le_mul_of_nonneg_left hη hl.le
  have hTwoLtThreeOmega : 2 < 3 * (ω : ℝ) := by nlinarith
  have hThreeOmegaLtFour : 3 * (ω : ℝ) < 4 := by nlinarith
  have hw := (ImportedGap.parameter_bounds hp hTwoLtThreeOmega hThreeOmegaLtFour OnePoint.infty).1
  refine ⟨?_, fun s => (ImportedGap.parameter_bounds hp hTwoLtThreeOmega hThreeOmegaLtFour s).2⟩
  rw [hw]
  rcases le_total (3 * (ω : ℝ) - 2) (4 - 3 * ω) with h | h
  · rw [min_eq_left h]
    have := mul_le_mul_of_nonneg_left h hμ0.le
    rw [min_eq_left (by nlinarith)]
    linear_combination 3 * hω
  · rw [min_eq_right h]
    have := mul_le_mul_of_nonneg_left h hμ0.le
    rw [min_eq_right (by nlinarith)]
    ring

end ZeroEstimates
