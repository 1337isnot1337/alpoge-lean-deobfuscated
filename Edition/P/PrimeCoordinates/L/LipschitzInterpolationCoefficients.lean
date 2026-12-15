/- Reading edition
Establishes Lipschitz bounds for the base and point coefficients of projective
interpolation, proves their homogeneous transforms preserve admissibility, and derives
estimates for the triple {0, 2, 3}.
-/

module

public import P.PrimeCoordinates.W.WeightedFamilyTransportAndLineNorms

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedProjectiveInterpolation
variable {p : ℕ} [Fact p.Prime]

def hom (f : ℝ≥0 → ℝ≥0) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := μ.toNNReal * f (γ μ / μ.toNNReal)
structure ZeroPreservingLipschitz (k : ℝ≥0) (f : ℝ≥0 → ℝ≥0) : Prop where
  zero : f 0 = 0
  profile_le_add_abs : ∀ ω ω', |(f ω : ℝ) - f ω'| ≤ k * |(ω : ℝ) - ω'|

variable {k : ℝ≥0} {f : ℝ≥0 → ℝ≥0} {γ γ' : ℝ → ℝ≥0} {μ : ℝ}
theorem coe_hom_of_nonneg (hμ : 0 ≤ μ) : (hom f γ μ : ℝ) = μ * f (γ μ / μ.toNNReal) := by
  rw [hom, NNReal.coe_mul, Real.coe_toNNReal μ hμ]
theorem coe_div_toNNReal (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal μ hμ]
theorem hom_smul_indicator (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I
  · rcases eq_or_ne μ.toNNReal 0 with e | e
    · simp [hom, hI, e]
    · simp [hom, hI, e, mul_comm]
  · simp [hom, hI, h0]

namespace ZeroPreservingLipschitz
variable (h : ZeroPreservingLipschitz k f)
include h
theorem continuous2 : Continuous f :=
  (LipschitzWith.of_dist_le_mul fun ω ω' => h.profile_le_add_abs ω ω').continuous
theorem hom_eq_zero (h0 : γ μ = 0) : hom f γ μ = 0 := by simp [hom, h0, h.zero]
theorem hom_lipschitz_of_pos (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [coe_hom_of_nonneg hμ.le, coe_hom_of_nonneg hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  refine (mul_le_mul_of_nonneg_left (h.profile_le_add_abs _ _) hμ.le).trans_eq ?_
  rw [coe_div_toNNReal hμ.le, coe_div_toNNReal hμ.le, ← sub_div, abs_div, abs_of_pos hμ]
  field_simp
omit [Fact p.Prime] in
theorem admissible_hom (hγ : isAdmissibleWeight p γ) : isAdmissibleWeight p (hom f γ) := by
  refine ⟨measurable_real_toNNReal.mul (h.continuous2.measurable.comp (hγ.1.div measurable_real_toNNReal)), ?_⟩
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have profile_le_add_abs := h.hom_lipschitz_of_pos (γ := γ) (γ' := 0) (zero_lt_one.trans_le hμ.1)
  rw [h.hom_eq_zero (γ := 0) rfl] at profile_le_add_abs
  simp only [NNReal.coe_zero, sub_zero, Pi.zero_apply, NNReal.abs_eq] at profile_le_add_abs
  exact (NNReal.coe_le_coe.1 profile_le_add_abs).trans (mul_le_mul_right (hC ⟨μ, hμ, rfl⟩) k)
theorem hom_add_of_disjoint (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.1 (h0 μ) with e | e <;> simp [hom, e, h.zero]
theorem hom_indicator (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS : μ ∈ S <;> simp [hom, hS, h.zero]
end ZeroPreservingLipschitz

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))
def base_proof (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - uniformLimitDensity N ω) / 2
open Classical in
def importedHeightGapProof (ω : ℝ≥0) : ℝ≥0 := if squareInterp N ω s = t then uniformLimitDensity N ω else 0

theorem uniformLimitDensity_le_card_mul (ω : ℝ≥0) : uniformLimitDensity N ω ≤ N.card * ω := by simpa using limitDensity_le_sum N fun _ => ω
theorem uniformLimitDensity_zero : uniformLimitDensity N 0 = 0 := by simpa using uniformLimitDensity_le_card_mul N 0
theorem uniformLimitDensity_lipschitz (ω ω' : ℝ≥0) : |(uniformLimitDensity N ω : ℝ) - uniformLimitDensity N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using limitDensity_lipschitz N (fun _ => ω) fun _ => ω'
theorem coe_baseCoeff (ω : ℝ≥0) : (base_proof N ω : ℝ) = (N.card * ω - uniformLimitDensity N ω) / 2 := by
  simp [base_proof, NNReal.coe_sub (uniformLimitDensity_le_card_mul N ω)]
theorem baseCoeff_lipschitz : ZeroPreservingLipschitz N.card (base_proof N) where
  zero := by simp [base_proof]
  profile_le_add_abs ω ω' := by
    have h₁ := abs_le.1 (uniformLimitDensity_lipschitz N ω ω')
    have h₂ : |N.card * ((ω : ℝ) - ω')| = N.card * |(ω : ℝ) - ω'| := by rw [abs_mul, Nat.abs_cast]
    have h₃ := abs_le.1 h₂.le
    rw [coe_baseCoeff, coe_baseCoeff, abs_le, NNReal.coe_natCast]
    constructor <;> linarith [h₁.1, h₁.2, h₃.1, h₃.2]
theorem density_le_of_target_ne {ω ω' : ℝ≥0} (h : squareInterp N ω s ≠ squareInterp N ω' s) : (uniformLimitDensity N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have profile_le_add_abs := (abs_le.1 (uniformLimitDensity_lipschitz N ω ω')).2
  rcases limitDensity_of_slope_ne N (fun _ => ω) (fun _ => ω') (fun e => h (congrFun e s)) with e | e
  · rcases min_eq_bot.1 e with e | e
    · rw [uniformLimitDensity, e]; positivity
    · rwa [show uniformLimitDensity N ω' = 0 from e, NNReal.coe_zero, sub_zero] at profile_le_add_abs
  · simp only [Finset.sum_const, nsmul_eq_mul] at e
    exact (le_add_of_nonneg_right (NNReal.coe_nonneg _)).trans e
theorem pointCoeff_lipschitz : ZeroPreservingLipschitz N.card (importedHeightGapProof N s t) where
  zero := by simp [importedHeightGapProof, uniformLimitDensity_zero]
  profile_le_add_abs ω ω' := by
    unfold importedHeightGapProof
    split_ifs with h h' h'
    · exact uniformLimitDensity_lipschitz N ω ω'
    · simpa using density_le_of_target_ne N s fun e => h' (e ▸ h)
    · simpa [abs_sub_comm] using density_le_of_target_ne N s fun e => h (e ▸ h')
    · simp only [sub_self, abs_zero]; positivity
theorem target_eq_of_hom_pointCoeff_ne_zero (h : hom (importedHeightGapProof N s t) γ μ ≠ 0) : γ μ ≠ 0 ∧ squareInterp N (γ μ / μ.toNNReal) s = t :=
  ⟨fun e => h ((pointCoeff_lipschitz N s t).hom_eq_zero e), by_contra fun e => h (by simp [hom, importedHeightGapProof, e])⟩
theorem pointCoeff_eq_of_target {ω : ℝ≥0} (h : 0 < uniformLimitDensity N ω → squareInterp N ω s = t) :
    importedHeightGapProof N s t ω = uniformLimitDensity N ω ∧ ∀ u, u ≠ t → importedHeightGapProof N s u ω = 0 := by
  rcases eq_zero_or_pos (uniformLimitDensity N ω) with e | e
  · simp [importedHeightGapProof, e]
  · exact ⟨by simp [importedHeightGapProof, h e], fun u hu => by simp [importedHeightGapProof, h e, hu.symm]⟩

theorem hom_coeffs_of_large_weight (hμ : 1 ≤ μ) (h : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (base_proof N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧ (∀ u, u ≠ s → hom (importedHeightGapProof N s u) γ μ = 0) ∧
      hom (base_proof N) γ μ + hom (importedHeightGapProof N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  have pos : 0 < μ := zero_lt_one.trans_le hμ
  rcases h with h | h
  · simp [(baseCoeff_lipschitz N).hom_eq_zero h, (pointCoeff_lipschitz N s _).hom_eq_zero h, h]
  have ne : γ μ ≠ 0 := fun e => by simp only [e, NNReal.coe_zero, mul_zero] at h; linarith [h.1]
  have r := constant_weight_formula_le_one N (γ μ / μ.toNNReal) (by rw [coe_div_toNNReal pos.le, ← mul_div_assoc, le_div_iff₀ pos]; exact h.1)
    (by rw [← NNReal.coe_le_coe, coe_div_toNNReal pos.le, NNReal.coe_one, div_le_one pos]; exact h.2)
  have g := pointCoeff_eq_of_target N s s fun e => congrFun (r.2 e) s
  have b : hom (base_proof N) γ μ = μ.toNNReal := by
    have : base_proof N (γ μ / μ.toNNReal) = 1 := NNReal.coe_injective (by rw [coe_baseCoeff, r.1]; simp)
    rw [hom, this, mul_one]
  refine ⟨by simp [b, ne], fun u hu => by simp [hom, g.2 u hu], ?_⟩
  refine eq_tsub_of_add_eq (NNReal.coe_injective ?_)
  rw [b, NNReal.coe_add, NNReal.coe_add, coe_hom_of_nonneg pos.le, g.1, r.1, coe_div_toNNReal pos.le, Real.coe_toNNReal μ pos.le]
  push_cast
  field_simp
  ring

section Three
variable (hp : 7 ≤ p)
include hp
theorem natCast_ne_of_lt_seven {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := fun e =>
  h (((ZMod.natCast_eq_natCast_iff a b p).1 e).eq_of_lt_of_lt (ha.trans_le hp) (hb.trans_le hp))
theorem card_zeroTwoThree : (zeroTwoThreePoints p).card = 3 := by
  rw [zeroTwoThreePoints, Finset.card_map]
  exact Finset.card_eq_three.2 ⟨0, 2, 3,
    by exact_mod_cast natCast_ne_of_lt_seven hp (a := 0) (b := 2) (by simp) (by simp) (by simp),
    by exact_mod_cast natCast_ne_of_lt_seven hp (a := 0) (b := 3) (by simp) (by simp) (by simp),
    by exact_mod_cast natCast_ne_of_lt_seven hp (a := 2) (b := 3) (by simp) (by simp) (by simp), by congr⟩
theorem projective_six_ne_two : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := fun e =>
  natCast_ne_of_lt_seven hp (a := 6) (b := 2) (by simp) (by simp) (by simp) (by exact_mod_cast OnePoint.coe_injective e)
theorem triple_six_coeffs_supported_six_two (ω : ℝ≥0) :
    importedHeightGapProof (zeroTwoThreePoints p) (6 : ZMod p) (6 : ZMod p) ω + importedHeightGapProof (zeroTwoThreePoints p) (6 : ZMod p) (2 : ZMod p) ω = uniformLimitDensity (zeroTwoThreePoints p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) → importedHeightGapProof (zeroTwoThreePoints p) (6 : ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (uniformLimitDensity (zeroTwoThreePoints p) ω) with e | e
  · simp [importedHeightGapProof, e]
  rcases three_point_map_six_eq_six_or_two ω hp e with h | h
  · have g := pointCoeff_eq_of_target _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (projective_six_ne_two hp).symm, add_zero], fun u hu _ => g.2 u hu⟩
  · have g := pointCoeff_eq_of_target _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (projective_six_ne_two hp), zero_add], fun u _ hu => g.2 u hu⟩
theorem projectiveGauge {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (uniformLimitDensity (zeroTwoThreePoints p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ squareInterp (zeroTwoThreePoints p) ω s = s := by
  have card := card_zeroTwoThree hp
  rcases le_total ω 1 with h | h
  · have r := constant_weight_formula_le_one (zeroTwoThreePoints p) ω (by rw [card]; exact_mod_cast h₁.le) h
    have h' : (ω : ℝ) ≤ 1 := h
    rw [card, Nat.cast_ofNat] at r
    exact ⟨by rw [r.1, min_eq_left (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
  · have r := three_point_weight_formula_ge_one (zeroTwoThreePoints p) ω card h (by exact_mod_cast h₂.le)
    have h' : (1 : ℝ) ≤ ω := h
    exact ⟨by rw [r.1, min_eq_right (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
theorem triple_density_bound_outside_middle {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p) (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) :
    5 * (uniformLimitDensity (zeroTwoThreePoints p) ω : ℝ) ≤ 3 * ω := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  refine mod_cast three_point_weight_bound_outside_gaps (zeroTwoThreePoints p) ω (card_zeroTwoThree hp) fun i hi' => ?_
  rcases lt_trichotomy i 0 with neg | rfl | pos
  · have : (p : ℝ) ^ (i + 1) ≤ 1 := zpow_le_one_of_nonpos₀ hp1 (by omega)
    rw [zpow_add_one₀ (by positivity)] at this
    nlinarith [hi'.2]
  · simp only [zpow_zero, mul_one] at hi'
    exact h hi'
  · have : (p : ℝ) ^ (1 : ℤ) ≤ p ^ i := zpow_le_zpow_right₀ hp1 pos
    rw [zpow_one] at this
    linarith [hi'.1]
end Three

end AuxiliaryTheory.PrimeCoordinates.WeightedProjectiveInterpolation
