/- Reading edition
Bounds the squared norm of a scaled interpolated cone by its Gram pairing with the fibre
interpolation of the adjacent cone, for open windows and nondegenerate pairs.
-/

module
public import P.AuxiliaryBounds.A.AdjacentPrefixDigitInterpolation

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

theorem interpolated_cone_norm_sq_le_gram (hW : StandardWindowConventions) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ admissibleInterval p) (hm : m < n)
    (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    norm2 ((N.card : ℝ≥0) • interpolatedCone S n m (N.card : ℝ≥0)⁻¹ (indicatorWeight U) E₁ E₂ s) ^ 2 ≤
      pairing2 (fibreInterp p N (adjacentCone S n m (indicatorWeight U) E₁ E₂) s) ((N.card : ℝ≥0) • interpolatedCone S n m (N.card : ℝ≥0)⁻¹ (indicatorWeight U) E₁ E₂ s) := by
  have h3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hCardPosReal : (0 : ℝ) < (N.card : ℝ≥0) := by push_cast; linarith
  have hε2 : (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← two_mul, mul_inv_le_iff₀ (by linarith)]
    linarith
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := le_tsub_of_add_le_left hε2
  have hInvCardLeOne : (N.card : ℝ≥0)⁻¹ ≤ 1 := le_trans le_self_add hε2
  have hε0 : (0 : ℝ) < ((N.card : ℝ≥0)⁻¹ : ℝ≥0) := by
    rw [NNReal.coe_inv]; exact inv_pos.mpr hCardPosReal
  have ha : (0 : ℝ) < ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) :=
    lt_of_lt_of_le hε0 (NNReal.coe_le_coe.mpr hε)
  set k : ℝ≥0 := (N.card : ℝ≥0)
  set ε : ℝ≥0 := k⁻¹
  set c : ℝ := 2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2
  have hc : 0 < c := by
    have h1 := sq_pos_of_pos ha
    have h2 : (0 : ℝ) ≤ 2 * m := by positivity
    have h4 := sq_nonneg (ε : ℝ)
    linarith
  have hMeasurableU : MeasurableSet U := hU.measurableSet
  have hTorusConjugateU : IsBoundedWindowWeight p (indicatorWeight U) := bounded_window_weight_of_set hW hMeasurableU hUI
  set ξ := fibreInterp p N (adjacentCone S n m (indicatorWeight U) E₁ E₂) s with hξ
  set A : ℝ := 12 * norm2 ξ + 8 with hA
  apply TensorConstruction.norm_sq_le_gram_of_approx (max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)))
  intro t htPos htBound
  obtain ⟨η, Λ, hη, hIndepW, hsub, hTensorApprox⟩ := exists_dyadic_approx2 S.hSevenLeP4 hU hUI (pow_pos htPos 2)
  have hI : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleInterval p := fun l hl => (hsub l hl).trans hUI
  have hPl : ∀ l ∈ Λ, IsBoundedWindowWeight p (TensorConstruction.windowBand η l) := fun l hl => bounded_window_weight_scaled_indicator (hI l hl)
  have hTensorSum : IsBoundedWindowWeight p (∑ l ∈ Λ, TensorConstruction.windowBand η l) := IsBoundedWindowWeight.sum2 (t := Λ) hPl
  have hTensorErrorLtSq : weightDistSq p (indicatorWeight U) (∑ l ∈ Λ, TensorConstruction.windowBand η l) < t ^ 2 := hTensorApprox
  have hP0 : ∀ l, 0 ≤ weightInner p (TensorConstruction.windowBand η l) (TensorConstruction.windowBand η l) := fun l =>
    integral_nonneg fun μ => by positivity
  have hTensorTermBound : ∀ l ∈ Λ, (k : ℝ) ^ 2 * c * weightInner p (TensorConstruction.windowBand η l) (TensorConstruction.windowBand η l) -
      A * t * weightInner p (TensorConstruction.windowBand η l) (TensorConstruction.windowBand η l) ≤
      pairing2 ξ (k • interpolatedCone S n m ε (TensorConstruction.windowBand η l) E₁ E₂ s) := by
    intro l hl
    have hIndepPart := hIndepW.par l hl
    have hle : TensorConstruction.windowBand η l ≤ indicatorWeight U := TensorConstruction.scheme_tensor_le_of_window_subset (hsub l hl)
    have hSubTensor : IsBoundedWindowWeight p (indicatorWeight U - TensorConstruction.windowBand η l) := IsBoundedWindowWeight.sub2 hTorusConjugateU (hPl l hl).1
    have hsplit : adjacentCone S n m (indicatorWeight U) E₁ E₂ = fun v =>
        adjacentCone S n m (TensorConstruction.windowBand η l) E₁ E₂ v ⊞₂ adjacentCone S n m (indicatorWeight U - TensorConstruction.windowBand η l) E₁ E₂ v := by
      funext v
      rw [← adjacent_cone_add S (hPl l hl) hSubTensor hm hE v, add_tsub_cancel_of_le hle]
    have hTensorFamilyAux := fibre_interp_norm_sq_add_le_gram N (adjacentCone S n m (TensorConstruction.windowBand η l) E₁ E₂)
      (adjacentCone S n m (indicatorWeight U - TensorConstruction.windowBand η l) E₁ E₂) s
    rw [← hsplit, ← hξ] at hTensorFamilyAux
    have hGramDoubleSumNonneg : 0 ≤ ∑ v ∈ N, ∑ w ∈ N,
        pairing2 (adjacentCone S n m (TensorConstruction.windowBand η l) E₁ E₂ w) (adjacentCone S n m (indicatorWeight U - TensorConstruction.windowBand η l) E₁ E₂ v) :=
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => gram_adjacent_cone_nonneg S (hPl l hl) hSubTensor hm hE w v
    have hTensorDistBound : dist (fibreInterp p N (adjacentCone S n m (TensorConstruction.windowBand η l) E₁ E₂) s)
        (k • interpolatedCone S n m ε (TensorConstruction.windowBand η l) E₁ E₂ s) ≤ lo η l * (η * √(2 * logWindowWidth η)) :=
      dist_fibre_interp_adjacent_cone_le S hIndepPart (hI l hl) hm hk hE s
    have key := TensorConstruction.norm_sq_sub_error_le_gram_of_dist_le (u := ξ) (by linarith) hTensorDistBound
    have hEtaAux := TensorConstruction.dyadic_error_bounds_of_eta_le_sq hIndepPart htPos htBound hη.le
    have hDyadicScaleNonneg : 0 ≤ logWindowWidth η := by
      rw [← hIndepPart.integral_window_indicator.1]
      exact integral_nonneg fun μ => by positivity
    have hLoNonneg : 0 ≤ lo η l := by
      unfold lo
      exact mul_nonneg (by linarith [hIndepPart.one_le_l]) (by linarith [hIndepPart.hComponent9])
    have hLoLeL : lo η l ≤ l := by
      unfold lo
      nlinarith [hIndepPart.one_le_l, hIndepPart.hEtaPos]
    have hScaledLoNonneg : 0 ≤ lo η l * (η * √(2 * logWindowWidth η)) :=
      mul_nonneg hLoNonneg (mul_nonneg hIndepPart.hEtaPos.le (Real.sqrt_nonneg _))
    have hLoSqLeLSq : lo η l ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hLoNonneg hLoLeL 2
    have hScaledLoSqLe : (lo η l * (η * √(2 * logWindowWidth η))) ^ 2 ≤ 2 * (η * l) ^ 2 * logWindowWidth η := by
      calc (lo η l * (η * √(2 * logWindowWidth η))) ^ 2 = lo η l ^ 2 * (η ^ 2 * (2 * logWindowWidth η)) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        _ ≤ l ^ 2 * (η ^ 2 * (2 * logWindowWidth η)) :=
            mul_le_mul_of_nonneg_right hLoSqLeLSq (mul_nonneg (sq_nonneg _) (by linarith))
        _ = 2 * (η * l) ^ 2 * logWindowWidth η := by ring
    have hδ : lo η l * (η * √(2 * logWindowWidth η)) ≤ 4 * t * weightInner p (TensorConstruction.windowBand η l) (TensorConstruction.windowBand η l) :=
      ((le_abs_self _).trans (Real.abs_le_sqrt hScaledLoSqLe)).trans hEtaAux.1
    have hδ2 := hScaledLoSqLe.trans hEtaAux.2
    have h1 := mul_le_mul_of_nonneg_left hδ (normOf_nonneg ξ)
    have hScaledTensorNormSq : norm2 (k • interpolatedCone S n m ε (TensorConstruction.windowBand η l) E₁ E₂ s) ^ 2 =
        (k : ℝ) ^ 2 * c * weightInner p (TensorConstruction.windowBand η l) (TensorConstruction.windowBand η l) := by
      rw [normOf_smul, mul_pow, ← inner_self, gram_interpolated_cone S (hPl l hl) (hPl l hl) hm hε hE s]
      ring
    rw [hA]
    linarith
  have hSumGramLe : ∑ l ∈ Λ, pairing2 ξ (k • interpolatedCone S n m ε (TensorConstruction.windowBand η l) E₁ E₂ s) ≤
      pairing2 ξ (k • interpolatedCone S n m ε (∑ l ∈ Λ, TensorConstruction.windowBand η l) E₁ E₂ s) := by
    simp_rw [inner_smul_right2]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_gram_le_gram_interpolated_sum S Λ (γ := fun l => TensorConstruction.windowBand η l) hPl hm hInvCardLeOne hE ξ s) (NNReal.coe_nonneg k)
  have hScaledTensorSumNormSq : norm2 (k • interpolatedCone S n m ε (∑ l ∈ Λ, TensorConstruction.windowBand η l) E₁ E₂ s) ^ 2 =
      (k : ℝ) ^ 2 * c * ∑ l ∈ Λ, weightInner p (TensorConstruction.windowBand η l) (TensorConstruction.windowBand η l) := by
    rw [normOf_smul, mul_pow, ← inner_self, gram_interpolated_cone S hTensorSum hTensorSum hm hε hE s, TensorConstruction.log_inner_sum_scheme_tensor_self hIndepW hI]
    ring
  have hScaledSumLe : ((k : ℝ) ^ 2 * c - A * t) * ∑ l ∈ Λ, weightInner p (TensorConstruction.windowBand η l) (TensorConstruction.windowBand η l) ≤
      pairing2 ξ (k • interpolatedCone S n m ε (∑ l ∈ Λ, TensorConstruction.windowBand η l) E₁ E₂ s) := by
    refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum hTensorTermBound).trans hSumGramLe)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hS0 : 0 ≤ ∑ l ∈ Λ, weightInner p (TensorConstruction.windowBand η l) (TensorConstruction.windowBand η l) :=
    Finset.sum_nonneg fun l _ => hP0 l
  refine ⟨k • interpolatedCone S n m ε (∑ l ∈ Λ, TensorConstruction.windowBand η l) E₁ E₂ s, ?_, ?_⟩
  ·
    rw [MetricCone.dist_smul_smul]
    have hConjugateAux := dist_sq_interpolated_cone S hTorusConjugateU hTensorSum hm hInvCardLeOne hE s
    have hsq := Real.sq_sqrt hc.le
    have hs0 := Real.sqrt_nonneg c
    have hd : dist (interpolatedCone S n m ε (∑ l ∈ Λ, TensorConstruction.windowBand η l) E₁ E₂ s)
        (interpolatedCone S n m ε (indicatorWeight U) E₁ E₂ s) ≤ √c * t := by
      rw [dist_comm]
      by_contra hlt
      push_neg at hlt
      have hst : 0 ≤ √c * t := mul_nonneg hs0 htPos.le
      have hmul := mul_lt_mul'' hlt hlt hst hst
      have hct : c * weightDistSq p (indicatorWeight U) (∑ l ∈ Λ, TensorConstruction.windowBand η l) < c * t ^ 2 :=
        mul_lt_mul_of_pos_left hTensorErrorLtSq hc
      nlinarith
    calc (k : ℝ) * dist (interpolatedCone S n m ε (∑ l ∈ Λ, TensorConstruction.windowBand η l) E₁ E₂ s)
          (interpolatedCone S n m ε (indicatorWeight U) E₁ E₂ s) ≤ k * (√c * t) := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg k)
      _ = (k * √c) * t := by ring
      _ ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) * t := mul_le_mul_of_nonneg_right (le_max_left _ _) htPos.le
  ·
    rw [hScaledTensorSumNormSq]
    refine le_trans ?_ hScaledSumLe
    have hKSqMulCPos : 0 < (k : ℝ) ^ 2 * c := by positivity
    have hC : A / ((k : ℝ) ^ 2 * c) ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) := le_max_right _ _
    rw [div_le_iff₀ hKSqMulCPos] at hC
    have hCMulTLe := mul_le_mul_of_nonneg_right hC htPos.le
    have hCS := mul_le_mul_of_nonneg_right hCMulTLe hS0
    nlinarith

end ZeroEstimates.Cone
