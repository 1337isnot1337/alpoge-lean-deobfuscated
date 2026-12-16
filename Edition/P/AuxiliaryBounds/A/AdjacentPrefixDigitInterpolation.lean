/- Reading edition
Evaluates layered digit sums for adjacent prefix profiles using ordered levels and bounds
the distance between fibre interpolation and a scaled interpolated cone element.
-/

module
public import P.AuxiliaryBounds.I.InterpolatedConeProfilesAndDistances
public import P.AuxiliaryBounds.C.ConeReductionAndWindowProfiles

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)} {m : ℕ}

theorem prefix_profile_is_decreasing {j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0}
    (hB : ∀ μ, γ μ ≤ B) : IsDecreasingProfile n (prefixProfile j γ) := by
  refine ⟨fun i => ?_, ⟨B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold prefixProfile; split_ifs
    · exact hγ
    · exact measurable_const
  · unfold prefixProfile; split_ifs
    · exact hB μ
    · exact zero_le
  · unfold prefixProfile; split_ifs with h1 h2 h2
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  · unfold prefixProfile; funext μ; simp [show ¬ i < j by omega]

theorem is_decreasing_profile_smul2 {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (t : ℝ≥0) : IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun i => (hm i).const_smul t, ⟨t * B, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB i μ) zero_le
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd i μ) zero_le
  · rw [Pi.smul_apply, hz i hi, _root_.smul_zero]

theorem layered_prefix_succ_eq_level {η l : ℝ} (h : PrimeCoordinates.WindowBounds p η l) (hSubset36 : joinShiftedUnit η l ⊆ admissibleInterval p) (L : OrderedLevels D η l)
    (hm : m < n) {w : SampleDomain → ZMod (p ^ n)} (hw : Uniform2 w) :
    layeredDigitSum S n (prefixProfile (m + 1) ((lo η l).toNNReal • windowWeight η l)) w =
      (lo η l).toNNReal • L.G (m + 1) (reduce2 p (m + 1) ∘ w) := by
  obtain ⟨hmeas, hWindowBound, hWindowSpec⟩ := scaled_windowIndicator_props hSubset36
  rw [layered_digit_sum_step_profile S hmeas ⟨_, hWindowBound⟩ hm hw, cutOut_eq_self_of_supported hWindowSpec, S.level_smul (supportedWeight_window hSubset36) _ hm hw]
  congr 1
  show S.Z (windowWeight η l) (m + 1) (reduce2 p (m + 1) ∘ w) = _
  rw [S.link η l h hSubset36 L (m + 1) _ (FiniteBound.nondegenerate_reduce_of_le hm hw)]

theorem layered_prefix_eq_lifted_level {η l : ℝ} (h : PrimeCoordinates.WindowBounds p η l) (hSubset36 : joinShiftedUnit η l ⊆ admissibleInterval p) (L : OrderedLevels D η l)
    (hm : m < n) {w : SampleDomain → ZMod (p ^ n)} (hw : Uniform2 w) :
    layeredDigitSum S n (prefixProfile m ((lo η l).toNNReal • windowWeight η l)) w =
      (lo η l).toNNReal • (L.G m).up (m + 1) (reduce2 p (m + 1) ∘ w) := by
  obtain ⟨hmeas, hWindowBound, hWindowSpec⟩ := scaled_windowIndicator_props hSubset36
  rw [layered_digit_sum_step_profile S hmeas ⟨_, hWindowBound⟩ hm.le hw, cutOut_eq_self_of_supported hWindowSpec, S.level_smul (supportedWeight_window hSubset36) _ hm.le hw]
  congr 1
  show S.Z (windowWeight η l) m (reduce2 p m ∘ w) = L.G m (reduce2 p m ∘ (reduce2 p (m + 1) ∘ w))
  rw [S.link η l h hSubset36 L m _ (FiniteBound.nondegenerate_reduce_of_le hm.le hw)]
  congr 1
  funext ω
  exact (reduce_reduce (Nat.le_succ m) hm _).symm

theorem layered_adjacent_prefixes_eq_level_sum {η l : ℝ} (h : PrimeCoordinates.WindowBounds p η l) (hSubset36 : joinShiftedUnit η l ⊆ admissibleInterval p) (L : OrderedLevels D η l)
    (hm : m < n) {w : SampleDomain → ZMod (p ^ n)} (hw : Uniform2 w) (ε ε' : ℝ≥0) :
    layeredDigitSum S n (ε • prefixProfile m ((lo η l).toNNReal • windowWeight η l) + ε' • prefixProfile (m + 1) ((lo η l).toNNReal • windowWeight η l)) w =
      (lo η l).toNNReal • (ε • (L.G m).up (m + 1) (reduce2 p (m + 1) ∘ w) ⊞₂ ε' • L.G (m + 1) (reduce2 p (m + 1) ∘ w)) := by
  obtain ⟨hmeas, hWindowBound, -⟩ := scaled_windowIndicator_props hSubset36
  have hb := prefix_profile_is_decreasing (n := n) hm.le hmeas hWindowBound
  have hb' := prefix_profile_is_decreasing (n := n) (j := m + 1) hm hmeas hWindowBound
  rw [weighted_sum_add S (is_decreasing_profile_smul2 hb ε) (is_decreasing_profile_smul2 hb' ε') hw, layeredDigitSum_smul S hb ε hw, layeredDigitSum_smul S hb' ε' hw,
    layered_prefix_eq_lifted_level S h hSubset36 L hm hw, layered_prefix_succ_eq_level S h hSubset36 L hm hw, smul_box, smul_smul, smul_smul,
    smul_smul, smul_smul, mul_comm ε, mul_comm ε']

theorem dist_fibre_interp_adjacent_cone_le {η l : ℝ} (h : PrimeCoordinates.WindowBounds p η l) (hSubset36 : joinShiftedUnit η l ⊆ admissibleInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (fibreInterp p N (adjacentCone S n m ((lo η l).toNNReal • windowWeight η l) E₁ E₂) s)
        ((N.card : ℝ≥0) • interpolatedCone S n m (N.card : ℝ≥0)⁻¹ ((lo η l).toNNReal • windowWeight η l) E₁ E₂ s) ≤
      lo η l * (η * √(2 * logWindowWidth η)) := by
  obtain ⟨L⟩ := exists_lp_isometry_of_opposite_pairs (D := D) h
  obtain ⟨O, hStep, -, -⟩ := L.step m
  have hCompPairNondeg : Uniform2 (pair2 (reduce2 p (m + 1) ∘ E₁) (reduce2 p (m + 1) ∘ E₂)) := FiniteBound.nondegenerate_pair_reduce hm hm hE
  have hlo : 0 < lo η l := by
    unfold lo
    have := h.one_le_l; have := h.hComponent9
    nlinarith
  have hTwiceExpLeCard : 2 * Real.exp (logWindowWidth η) ≤ (N.card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
    have h0 := h.hEtaPos
    have h4 := h.hComponent9
    have hpos : 0 < (1 + η / 2) / (1 - η / 4) := div_pos (by linarith) (by linarith)
    have hle : (1 + η / 2) / (1 - η / 4) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
    unfold logWindowWidth
    rw [Real.exp_log hpos, NNReal.coe_one, mul_one]
    linarith
  have key := GrowthLiftData.Lift.window_lift_of_card_mul_lower_bound h (L.good m) hCompPairNondeg N hStep (α := 1) le_rfl hTwiceExpLeCard s
  have hNormalizedDistLe : dist (((N.card : ℝ≥0) * (lo η l).toNNReal)⁻¹ • fibreInterp p N (fun v => (lo η l).toNNReal •
        component2 (fun E => (1 - 1 : ℝ≥0) • (L.G m).up (m + 1) E ⊞₂ (1 : ℝ≥0) • L.G (m + 1) E) ((L.G m).up (m + 1))
          (reduce2 p (m + 1) ∘ E₁) (reduce2 p (m + 1) ∘ E₂) v) s)
        (component2 (fun E => (1 - (1 - (N.card : ℝ≥0)⁻¹)) • (L.G m).up (m + 1) E ⊞₂ (1 - (N.card : ℝ≥0)⁻¹) • L.G (m + 1) E)
          (fun E => (1 - (N.card : ℝ≥0)⁻¹) • (L.G m).up (m + 1) E ⊞₂ (N.card : ℝ≥0)⁻¹ • L.G (m + 1) E)
          (reduce2 p (m + 1) ∘ E₁) (reduce2 p (m + 1) ∘ E₂) s) ≤ η * √(2 * logWindowWidth η) / N.card := key.2.2
  have hInterpolationAtOne : (fun E => (1 - 1 : ℝ≥0) • (L.G m).up (m + 1) E ⊞₂ (1 : ℝ≥0) • L.G (m + 1) E) = L.G (m + 1) := by
    funext E
    simp [MetricCone.zero_smul']
  rw [hInterpolationAtOne] at hNormalizedDistLe
  have hInvCardLeOne : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  rw [tsub_tsub_cancel_of_le hInvCardLeOne] at hNormalizedDistLe
  have hSmulFamilyEq : adjacentCone S n m ((lo η l).toNNReal • windowWeight η l) E₁ E₂ = fun v => (lo η l).toNNReal •
      component2 (L.G (m + 1)) ((L.G m).up (m + 1)) (reduce2 p (m + 1) ∘ E₁) (reduce2 p (m + 1) ∘ E₂) v := by
    funext v
    exact pairedCone_prefixProfile_window S h hSubset36 L hm hE v
  have hU := (nondegenerate_shear (p := p) hE s).1
  have hScaledSumEq : interpolatedCone S n m (N.card : ℝ≥0)⁻¹ ((lo η l).toNNReal • windowWeight η l) E₁ E₂ s =
      (lo η l).toNNReal • component2 (fun E => (N.card : ℝ≥0)⁻¹ • (L.G m).up (m + 1) E ⊞₂ (1 - (N.card : ℝ≥0)⁻¹) • L.G (m + 1) E)
          (fun E => (1 - (N.card : ℝ≥0)⁻¹) • (L.G m).up (m + 1) E ⊞₂ (N.card : ℝ≥0)⁻¹ • L.G (m + 1) E)
          (reduce2 p (m + 1) ∘ E₁) (reduce2 p (m + 1) ∘ E₂) s := by
    unfold interpolatedCone pairedCone component2
    rw [layered_adjacent_prefixes_eq_level_sum S h hSubset36 L hm (Uniform2.of_pair_left hU), layered_adjacent_prefixes_eq_level_sum S h hSubset36 L hm (Uniform2.snd hU), ← smul_box,
      reduce_comp_projectiveForm hm, reduce_comp_projectiveCompanion]
  rw [hSmulFamilyEq, hScaledSumEq, smul_smul]
  set X := fibreInterp p N (fun v => (lo η l).toNNReal •
    component2 (L.G (m + 1)) ((L.G m).up (m + 1)) (reduce2 p (m + 1) ∘ E₁) (reduce2 p (m + 1) ∘ E₂) v) s
  set c : ℝ≥0 := (N.card : ℝ≥0) * (lo η l).toNNReal with hc
  have hcpos : 0 < c := mul_pos (by exact_mod_cast (by omega : 0 < N.card)) (Real.toNNReal_pos.mpr hlo)
  have hX : X = c • (c⁻¹ • X) := by rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  rw [hX, MetricCone.dist_smul_smul2]
  have hCastCEqCardMulLo : (c : ℝ) = N.card * lo η l := by
    rw [hc, NNReal.coe_mul, Real.coe_toNNReal _ hlo.le, NNReal.coe_natCast]
  have hCardNPos : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  calc (c : ℝ) * dist (c⁻¹ • X) _ ≤ c * (η * √(2 * logWindowWidth η) / N.card) :=
        mul_le_mul_of_nonneg_left hNormalizedDistLe c.coe_nonneg
    _ = lo η l * (η * √(2 * logWindowWidth η)) := by
        rw [hCastCEqCardMulLo, div_eq_mul_inv]
        have hinv : (N.card : ℝ) * (N.card : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hCardNPos.ne'
        linear_combination (lo η l * (η * √(2 * logWindowWidth η))) * hinv

end ZeroEstimates.Cone
