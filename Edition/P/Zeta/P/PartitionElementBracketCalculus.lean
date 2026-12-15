/- Reading edition
Develops identities and inequalities for adding scaled partition elements to fixed vectors
in the polar cone, including Gram pairings, distance preservation, projections, and Gram
estimates from close sums.
-/

module

public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] (W : EquivariantModel K) [W.IsDense] {Γ Δ Θ : Type}

namespace Bracket

theorem smul_partition_element_fixed_by_stabilizer {c : SampleDomain → Δ} (hc : Loc c) (ρ : ℝ≥0) : Invariant2 c (ρ • partitionValue W c) :=
  (stabilizer_fixed_closed_subcone c).1.smul ρ _ (partitionElement_fixedByStabilizer hc)

theorem zero_inFixedPolar : InFixedPolar (0 : W.M.F) := fun p _ => by simp

theorem smul_partition_inFixedPolar {c : SampleDomain → Δ} (hc : Loc c) (ρ : ℝ≥0) : InFixedPolar (ρ • partitionValue W c) :=
  (polar_partitionElement hc).smul ρ

theorem add_smul_self (y : W.M.F) (m : ℝ≥0) : y ⊞₂ m • y = (1 + m) • y := by
  rw [← smul_box_smul_same, one_smul]

theorem add_partition_add_smul {Z : SampleDomain → Θ} {c : SampleDomain → Δ} (hc : Loc c) (hZc : Indep Z c) {x : W.M.F} (hxInFixedPolar : InFixedPolar x)
    (hx : Invariant2 Z x) (m : ℝ≥0) : (x ⊞₂ partitionValue W c) ⊞₂ m • partitionValue W c = x ⊞₂ (1 + m) • partitionValue W c := by
  have h := (indep_product_formulas hZc hxInFixedPolar (zero_inFixedPolar W) (by rwa [box_zero]) hx (stabilizer_fixed_closed_subcone Z).1.zero (partitionElement_fixedByStabilizer (W := W) hc)
    (smul_partition_element_fixed_by_stabilizer W hc m)).2.2
  rw [zero_box, box_zero] at h
  rw [h, add_smul_self]

theorem gram_partition_add_eq_entropy {Z : SampleDomain → Θ} {c : SampleDomain → Δ} (hc : Loc c) (hZc : Indep Z c) {x : W.M.F} (hxInFixedPolar : InFixedPolar x)
    (hx : Invariant2 Z x) : pairing2 (partitionValue W c) (x ⊞₂ partitionValue W c) = H c := by
  have h := (indep_product_formulas hZc (zero_inFixedPolar W) hxInFixedPolar (by rwa [zero_box]) (stabilizer_fixed_closed_subcone Z).1.zero hx (partitionElement_fixedByStabilizer (W := W) hc)
    (partitionElement_fixedByStabilizer (W := W) hc)).2.1
  rw [zero_box, gram_zero_left4, zero_add, inner_self, normFromZero_partitionElement_sq hc] at h
  exact h

theorem norm_partition_element_le_sqrt {c : SampleDomain → Δ} (hc : Loc c) {T : ℝ} (hT : H c ≤ T) : norm2 (partitionValue W c) ≤ Real.sqrt T := by
  rw [← Real.sqrt_sq (normOf_nonneg (partitionValue W c)), normFromZero_partitionElement_sq hc]
  exact Real.sqrt_le_sqrt hT

end Bracket

open Bracket

theorem gram_le_of_close_partition_sums {U : SampleDomain → Γ} {V : SampleDomain → Δ} {Z : SampleDomain → Θ} (hU : Loc U) (hV : Loc V) (hDataZ : Loc Z)
    (hUV : Indep U V) (hQuotIndep : Indep (pair2 Z U) V) {a x : W.M.F} (ha : a.mean2 = 0) (hxInFixedPolar : InFixedPolar x) (hx : Invariant2 Z x)
    {Λ e e' T : ℝ} (hΛ : 1 ≤ Λ) (hOneLeE4 : 0 ≤ e') (hHeightULe : H U ≤ T) (hHeightVLe : H V ≤ T)
    (hd : dist (a ⊞₂ partitionValue W V) (x ⊞₂ partitionValue W V) ≤ e) (hGramLe8 : pairing2 a (partitionValue W (pair2 U V)) ≤ e')
    (affine_height_le_projection_add_const : 0 ≤ pairing2 a (partitionValue W U) + e') :
    pairing2 x (partitionValue W U) ≤ 2 * Λ * e' + T / (2 * Λ) + e * (1 + Λ) * Real.sqrt T := by
  obtain ⟨l, hCoeLEqLambda⟩ : ∃ l : ℝ≥0, (l : ℝ) = Λ := ⟨⟨Λ, by linarith⟩, rfl⟩
  have hOneLeL : (1 : ℝ≥0) ≤ l := by rw [← NNReal.coe_le_coe, hCoeLEqLambda, NNReal.coe_one]; exact hΛ
  obtain ⟨m, hlm, hCoeSubOne⟩ : ∃ m : ℝ≥0, 1 + m = l ∧ (m : ℝ) = Λ - 1 :=
    ⟨l - 1, add_tsub_cancel_of_le hOneLeL, by rw [NNReal.coe_sub hOneLeL, NNReal.coe_one, hCoeLEqLambda]⟩
  have hm0 : (0 : ℝ) ≤ m := m.2
  have hUVAux := partitionElement_pair_of_indep (W := W) hUV
  have hPolarU : InFixedPolar (partitionValue W U) := polar_partitionElement hU
  have hPolarV : InFixedPolar (partitionValue W V) := polar_partitionElement hV
  have hfU : Invariant2 U (partitionValue W U) := partitionElement_fixedByStabilizer hU
  have hFixedV : Invariant2 V (partitionValue W V) := partitionElement_fixedByStabilizer hV
  have hEntropyUNonneg : 0 ≤ H U := entropy_nonneg U
  have hEntropyVNonneg : 0 ≤ H V := entropy_nonneg V
  have hTPos4 : 0 ≤ T := hEntropyUNonneg.trans hHeightULe
  have hsplit : (partitionValue W U ⊞₂ l • partitionValue W V) ⊞₂ m • (partitionValue W U) = l • partitionValue W (pair2 U V) := by
    have h := (indep_product_formulas hUV hPolarU (hPolarU.smul m) (by rw [add_smul_self]; exact hPolarU.smul _) hfU
      ((stabilizer_fixed_closed_subcone U).1.smul m _ hfU) ((stabilizer_fixed_closed_subcone V).1.smul l _ hFixedV) (stabilizer_fixed_closed_subcone V).1.zero).2.2
    rw [box_zero, box_zero, add_smul_self, hlm] at h
    rw [h, hUVAux.1, smul_box]
  have hGramSumLe : pairing2 a (partitionValue W U ⊞₂ l • partitionValue W V) ≤ (2 * Λ - 1) * e' := by
    have h1 := inner_box_left_of_compatible a (partitionValue W U ⊞₂ l • partitionValue W V) (m • (partitionValue W U))
    rw [hsplit, inner_smul_right2, inner_smul_right2, hCoeLEqLambda, hCoeSubOne] at h1
    have h2 : (Λ - 1) * (-e') ≤ (Λ - 1) * pairing2 a (partitionValue W U) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : Λ * pairing2 a (partitionValue W (pair2 U V)) ≤ Λ * e' := mul_le_mul_of_nonneg_left hGramLe8 (by linarith)
    nlinarith
  have hng : norm2 (partitionValue W U ⊞₂ l • partitionValue W V) ^ 2 = H U + Λ ^ 2 * H V := by
    rw [normOf_box_sq, normOf_smul, inner_smul_right2, hUVAux.2, normFromZero_partitionElement_sq hU, mul_pow, normFromZero_partitionElement_sq hV, hCoeLEqLambda]
    ring
  have hNormVSqEqEntropy : norm2 (partitionValue W V) ^ 2 = H V := normFromZero_partitionElement_sq hV
  have hScaledNormGapLeEntropyU : 2 * Λ * (norm2 (partitionValue W U ⊞₂ l • partitionValue W V) * norm2 (partitionValue W V) - Λ * H V) ≤ H U := by
    have hG := normOf_nonneg (partitionValue W U ⊞₂ l • partitionValue W V)
    have hN := normOf_nonneg (partitionValue W V)
    have hsq : (2 * Λ * (norm2 (partitionValue W U ⊞₂ l • partitionValue W V) * norm2 (partitionValue W V))) ^ 2 ≤ (2 * Λ ^ 2 * H V + H U) ^ 2 := by
      have : (2 * Λ * (norm2 (partitionValue W U ⊞₂ l • partitionValue W V) * norm2 (partitionValue W V))) ^ 2 = 4 * Λ ^ 2 * ((H U + Λ ^ 2 * H V) * H V) := by
        rw [← hng, ← hNormVSqEqEntropy]; ring
      rw [this]; nlinarith [sq_nonneg (H U)]
    have hR : 0 ≤ 2 * Λ ^ 2 * H V + H U := add_nonneg (mul_nonneg (by positivity) hEntropyVNonneg) hEntropyUNonneg
    have hL : 0 ≤ 2 * Λ * (norm2 (partitionValue W U ⊞₂ l • partitionValue W V) * norm2 (partitionValue W V)) := mul_nonneg (by linarith) (mul_nonneg hG hN)
    have hScaledNormProductLe : 2 * Λ * (norm2 (partitionValue W U ⊞₂ l • partitionValue W V) * norm2 (partitionValue W V)) ≤ 2 * Λ ^ 2 * H V + H U := by nlinarith
    nlinarith [hScaledNormProductLe]
  have h1 : pairing2 (a ⊞₂ (partitionValue W V)) (partitionValue W U) + Λ * pairing2 (a ⊞₂ (partitionValue W V)) (partitionValue W V) ≤ pairing2 (a ⊞₂ (partitionValue W V)) (partitionValue W U ⊞₂ l • partitionValue W V) := by
    have := inner_box_left_of_compatible (a ⊞₂ (partitionValue W V)) (partitionValue W U) (l • (partitionValue W V))
    rwa [inner_smul_right2, hCoeLEqLambda] at this
  have h2 : pairing2 (a ⊞₂ (partitionValue W V)) (partitionValue W U ⊞₂ l • partitionValue W V) ≤ pairing2 a (partitionValue W U ⊞₂ l • partitionValue W V) + norm2 (partitionValue W U ⊞₂ l • partitionValue W V) * norm2 (partitionValue W V) := by
    have := inner_sub_le_norm_mul_dist (partitionValue W U ⊞₂ l • partitionValue W V) (a ⊞₂ (partitionValue W V)) a
    rw [dist_comm, dist_self_box, inner_comm (partitionValue W U ⊞₂ l • partitionValue W V), inner_comm (partitionValue W U ⊞₂ l • partitionValue W V)] at this
    linarith
  have hxFixedPair : Invariant2 (pair2 Z U) x := hx.mono (Locality.fst_factors_through_pair Z U)
  have hPartitionFixedPair : Invariant2 (pair2 Z U) (partitionValue W U) := hfU.mono (Locality.snd_factors_through_pair Z U)
  have hGramSymm := hQuotIndep.symm
  have h5 : pairing2 (x ⊞₂ (partitionValue W V)) (partitionValue W U) = pairing2 x (partitionValue W U) := by
    have h := (indep_product_formulas hGramSymm hPolarV (zero_inFixedPolar W) (by rwa [box_zero]) hFixedV (stabilizer_fixed_closed_subcone V).1.zero hxFixedPair hPartitionFixedPair).2.1
    rwa [zero_box, inner_zero_right2, zero_add, box_comm] at h
  have hGramSumVEqEntropy : pairing2 (x ⊞₂ (partitionValue W V)) (partitionValue W V) = H V := by
    have h := (indep_product_formulas hGramSymm hPolarV hPolarV (by rw [show (partitionValue W V) ⊞₂ (partitionValue W V) = (1 + 1 : ℝ≥0) • (partitionValue W V) by rw [← smul_box_smul_same, one_smul]]; exact hPolarV.smul _) hFixedV hFixedV hxFixedPair
      (stabilizer_fixed_closed_subcone (pair2 Z U)).1.zero).2.1
    rwa [box_zero, inner_zero_right2, add_zero, inner_self, hNormVSqEqEntropy, box_comm] at h
  have hNormULeSqrtT : norm2 (partitionValue W U) ≤ Real.sqrt T := norm_partition_element_le_sqrt W hU hHeightULe
  have hNormVLeSqrtT : norm2 (partitionValue W V) ≤ Real.sqrt T := norm_partition_element_le_sqrt W hV hHeightVLe
  have he : 0 ≤ e := dist_nonneg.trans hd
  have hdU : pairing2 (x ⊞₂ (partitionValue W V)) (partitionValue W U) ≤ pairing2 (a ⊞₂ (partitionValue W V)) (partitionValue W U) + Real.sqrt T * e := by
    have h := abs_inner_sub_le_norm_mul_dist (partitionValue W U) (a ⊞₂ (partitionValue W V)) (x ⊞₂ (partitionValue W V))
    have h' : norm2 (partitionValue W U) * dist (a ⊞₂ (partitionValue W V)) (x ⊞₂ (partitionValue W V)) ≤ Real.sqrt T * e :=
      mul_le_mul hNormULeSqrtT hd dist_nonneg (Real.sqrt_nonneg T)
    rw [inner_comm (partitionValue W U), inner_comm (partitionValue W U)] at h
    linarith [(abs_le.mp h).1]
  have hGramXLeGramAAddError : pairing2 (x ⊞₂ (partitionValue W V)) (partitionValue W V) ≤ pairing2 (a ⊞₂ (partitionValue W V)) (partitionValue W V) + Real.sqrt T * e := by
    have h := abs_inner_sub_le_norm_mul_dist (partitionValue W V) (a ⊞₂ (partitionValue W V)) (x ⊞₂ (partitionValue W V))
    have h' : norm2 (partitionValue W V) * dist (a ⊞₂ (partitionValue W V)) (x ⊞₂ (partitionValue W V)) ≤ Real.sqrt T * e :=
      mul_le_mul hNormVLeSqrtT hd dist_nonneg (Real.sqrt_nonneg T)
    rw [inner_comm (partitionValue W V), inner_comm (partitionValue W V)] at h
    linarith [(abs_le.mp h).1]
  rw [h5] at hdU
  rw [hGramSumVEqEntropy] at hGramXLeGramAAddError
  have hLambdaEntropyLe : Λ * H V ≤ Λ * pairing2 (a ⊞₂ (partitionValue W V)) (partitionValue W V) + Λ * (Real.sqrt T * e) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hGramXLeGramAAddError (by linarith)
  have hTwoLambdaPos : 0 < 2 * Λ := by linarith
  have hq : norm2 (partitionValue W U ⊞₂ l • partitionValue W V) * norm2 (partitionValue W V) - Λ * H V ≤ T / (2 * Λ) := by
    rw [le_div_iff₀ hTwoLambdaPos]; nlinarith
  nlinarith

theorem abs_gram_partition_le {c : SampleDomain → Δ} {Z : SampleDomain → Θ} (hc : Loc c) (hDataZ : Loc Z) (hZc : Indep Z c)
    {a x' : W.M.F} (ha : a.mean2 = 0) (hx' : x'.mean2 = 0) (hxInFixedPolar : InFixedPolar x') (hfix : Invariant2 Z x') {e e' T : ℝ}
    (hHeightCLe : H c ≤ T) (hna : norm2 a ≤ 2 * Real.sqrt T) (hnx : norm2 x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ partitionValue W c) (x' ⊞₂ partitionValue W c) ≤ e) (hn : |norm2 a ^ 2 - norm2 x' ^ 2| ≤ e') :
    |pairing2 a (partitionValue W c)| ≤ (e' + e * (6 * Real.sqrt T + e)) / 2 := by
  have hH : norm2 (partitionValue W c) ^ 2 = H c := normFromZero_partitionElement_sq hc
  have hTPos4 : 0 ≤ T := (entropy_nonneg c).trans hHeightCLe
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt hTPos4
  have hs0 : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
  have hx0 : pairing2 x' (partitionValue W c) = 0 := gram_eq_zero_of_indep hZc hxInFixedPolar hfix (partitionElement_fixedByStabilizer hc)
  have hA := normOf_box_sq a (partitionValue W c)
  have hB := normOf_box_sq x' (partitionValue W c)
  have he : 0 ≤ e := dist_nonneg.trans hd
  have hAB : |norm2 (a ⊞₂ partitionValue W c) - norm2 (x' ⊞₂ partitionValue W c)| ≤ e :=
    (abs_dist_sub_le (a ⊞₂ partitionValue W c) (x' ⊞₂ partitionValue W c) 0).trans hd
  have hB0 := normOf_nonneg (x' ⊞₂ partitionValue W c)
  have hSumAC := normOf_nonneg (a ⊞₂ partitionValue W c)
  have hNormXSumCLe : norm2 (x' ⊞₂ partitionValue W c) ≤ 3 * Real.sqrt T := by
    have hx2 : norm2 x' ^ 2 ≤ 4 * T := by
      have := mul_le_mul hnx hnx (normOf_nonneg x') (by positivity)
      nlinarith
    have hNormXSumCSqLe : norm2 (x' ⊞₂ partitionValue W c) ^ 2 ≤ (3 * Real.sqrt T) ^ 2 := by
      rw [hB, hx0, hH]; nlinarith
    nlinarith
  have hsum : norm2 (a ⊞₂ partitionValue W c) + norm2 (x' ⊞₂ partitionValue W c) ≤ 6 * Real.sqrt T + e := by
    linarith [(abs_le.mp hAB).2]
  have hAbsNormSqSubLe : |norm2 (a ⊞₂ partitionValue W c) ^ 2 - norm2 (x' ⊞₂ partitionValue W c) ^ 2| ≤ e * (6 * Real.sqrt T + e) := by
    rw [show norm2 (a ⊞₂ partitionValue W c) ^ 2 - norm2 (x' ⊞₂ partitionValue W c) ^ 2 =
        (norm2 (a ⊞₂ partitionValue W c) - norm2 (x' ⊞₂ partitionValue W c)) * (norm2 (a ⊞₂ partitionValue W c) + norm2 (x' ⊞₂ partitionValue W c)) by ring,
      abs_mul, abs_of_nonneg (add_nonneg hSumAC hB0)]
    exact mul_le_mul hAB hsum (add_nonneg hSumAC hB0) he
  have h2 : 2 * pairing2 a (partitionValue W c) =
      (norm2 (a ⊞₂ partitionValue W c) ^ 2 - norm2 (x' ⊞₂ partitionValue W c) ^ 2) - (norm2 a ^ 2 - norm2 x' ^ 2) := by
    rw [hA, hB, hx0]; ring
  obtain ⟨hAuxLower, hAuxUpper⟩ := abs_le.mp hAbsNormSqSubLe
  obtain ⟨n1, hUpper28⟩ := abs_le.mp hn
  rw [abs_le]
  constructor <;> linarith

theorem dist_add_smul_partition_sq_le {c : SampleDomain → Δ} {Z : SampleDomain → Θ} (hc : Loc c) (hDataZ : Loc Z) (hZc : Indep Z c)
    {a x' : W.M.F} (ha : a.mean2 = 0) (hx' : x'.mean2 = 0) (hxInFixedPolar : InFixedPolar x') (hfix : Invariant2 Z x') {e e' T : ℝ}
    (hHeightCLe : H c ≤ T) (hna : norm2 a ≤ 2 * Real.sqrt T) (hnx : norm2 x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ partitionValue W c) (x' ⊞₂ partitionValue W c) ≤ e) (hn : |norm2 a ^ 2 - norm2 x' ^ 2| ≤ e')
    {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    dist (a ⊞₂ ρ • partitionValue W c) (x' ⊞₂ ρ • partitionValue W c) ^ 2 ≤ e' + 4 * e * Real.sqrt T := by
  have hH : norm2 (partitionValue W c) ^ 2 = H c := normFromZero_partitionElement_sq hc
  have hGramSelfEqEntropy : pairing2 (partitionValue W c) (partitionValue W c) = H c := by rw [inner_self, hH]
  have hx0 : pairing2 x' (partitionValue W c) = 0 := gram_eq_zero_of_indep hZc hxInFixedPolar hfix (partitionElement_fixedByStabilizer hc)
  have hOneAddRhoSubOne : 1 + (ρ - 1) = ρ := add_tsub_cancel_of_le hρ
  have hCoeSubOne : ((ρ - 1 : ℝ≥0) : ℝ) = (ρ : ℝ) - 1 := by rw [NNReal.coe_sub hρ, NNReal.coe_one]
  have hOneLeRhoReal : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hRhoSubOne := add_partition_add_smul W hc hZc hxInFixedPolar hfix (ρ - 1)
  rw [hOneAddRhoSubOne] at hRhoSubOne
  have hP : pairing2 (a ⊞₂ ρ • partitionValue W c) (x' ⊞₂ partitionValue W c) + ((ρ : ℝ) - 1) * pairing2 (a ⊞₂ ρ • partitionValue W c) (partitionValue W c) ≤
      pairing2 (a ⊞₂ ρ • partitionValue W c) (x' ⊞₂ ρ • partitionValue W c) := by
    have := inner_box_left_of_compatible (a ⊞₂ ρ • partitionValue W c) (x' ⊞₂ partitionValue W c) ((ρ - 1) • partitionValue W c)
    rwa [hRhoSubOne, inner_smul_right2, hCoeSubOne] at this
  have hQ : pairing2 a (x' ⊞₂ partitionValue W c) + ρ * H c ≤ pairing2 (a ⊞₂ ρ • partitionValue W c) (x' ⊞₂ partitionValue W c) := by
    have := inner_box_left_of_compatible (x' ⊞₂ partitionValue W c) a (ρ • partitionValue W c)
    rw [inner_smul_right2, inner_comm _ (partitionValue W c), gram_partition_add_eq_entropy W hc hZc hxInFixedPolar hfix] at this
    rw [inner_comm a, inner_comm (a ⊞₂ ρ • partitionValue W c)]
    exact this
  have hR : pairing2 a (partitionValue W c) + ρ * H c ≤ pairing2 (a ⊞₂ ρ • partitionValue W c) (partitionValue W c) := by
    have := inner_box_left_of_compatible (partitionValue W c) a (ρ • partitionValue W c)
    rw [inner_smul_right2, hGramSelfEqEntropy] at this
    rw [inner_comm a, inner_comm (a ⊞₂ ρ • partitionValue W c)]
    exact this
  have hR' : ((ρ : ℝ) - 1) * (pairing2 a (partitionValue W c) + ρ * H c) ≤ ((ρ : ℝ) - 1) * pairing2 (a ⊞₂ ρ • partitionValue W c) (partitionValue W c) :=
    mul_le_mul_of_nonneg_left hR (by linarith)
  have hS : norm2 a ^ 2 + pairing2 a (partitionValue W c) - 2 * Real.sqrt T * e ≤ pairing2 a (x' ⊞₂ partitionValue W c) := by
    have h1 := inner_box_left_of_compatible a a (partitionValue W c)
    rw [inner_self] at h1
    have h2 := inner_sub_le_norm_mul_dist a (a ⊞₂ partitionValue W c) (x' ⊞₂ partitionValue W c)
    have h3 : norm2 a * dist (a ⊞₂ partitionValue W c) (x' ⊞₂ partitionValue W c) ≤ 2 * Real.sqrt T * e :=
      mul_le_mul hna hd dist_nonneg (by positivity)
    linarith
  have hNormAScaledSumSq : norm2 (a ⊞₂ ρ • partitionValue W c) ^ 2 = norm2 a ^ 2 + (ρ : ℝ) ^ 2 * H c + 2 * (ρ * pairing2 a (partitionValue W c)) := by
    rw [normOf_box_sq, normOf_smul, inner_smul_right2, mul_pow, hH]
  have hNormXScaledSumSq : norm2 (x' ⊞₂ ρ • partitionValue W c) ^ 2 = norm2 x' ^ 2 + (ρ : ℝ) ^ 2 * H c := by
    rw [normOf_box_sq, normOf_smul, inner_smul_right2, mul_pow, hH, hx0]; ring
  rw [dist_sq_eq_norm_sq_sub_inner, hNormAScaledSumSq, hNormXScaledSumSq]
  obtain ⟨n1, hUpper28⟩ := abs_le.mp hn
  nlinarith

theorem dist_add_smul_partition_eq {X : SampleDomain → Γ} {c : SampleDomain → Δ} (hX : Loc X) (hc : Loc c) (hNondegIff : Indep X c)
    {x x' : W.M.F} (hxInFixedPolar : InFixedPolar x) (hSizeBound14 : InFixedPolar x') (hFixedAux2 : InFixedPolar (x ⊞₂ x')) (hx : Invariant2 X x) (hx' : Invariant2 X x')
    (ρ : ℝ≥0) :
    dist (x ⊞₂ ρ • partitionValue W c) (x' ⊞₂ ρ • partitionValue W c) = dist x x' := by
  have h := (indep_product_formulas hNondegIff hxInFixedPolar hSizeBound14 hFixedAux2 hx hx' (smul_partition_element_fixed_by_stabilizer W hc ρ) (smul_partition_element_fixed_by_stabilizer W hc ρ)).1
  rw [dist_self] at h
  have h' : dist (x ⊞₂ ρ • partitionValue W c) (x' ⊞₂ ρ • partitionValue W c) ^ 2 = dist x x' ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp h'

theorem proj_add_smul_partition {X : SampleDomain → Γ} {c : SampleDomain → Δ} (hX : Loc X) (hc : Loc c) (hNondegIff : Indep X c)
    {x : W.M.F} (hxInFixedPolar : InFixedPolar x) (hx : Invariant2 X x) (ρ : ℝ≥0) :
    stabilizerProj X (x ⊞₂ ρ • partitionValue W c) = x := by
  have hk : determinedBy (fun _ : SampleDomain => ()) c := fun _ _ _ => rfl
  have h1 : determinedBy (pair2 X fun _ : SampleDomain => ()) X := fun _ _ h => by simp [pair2, h]
  rw [stabilizer_proj_eq_of_mutual_dep (Locality.fst_factors_through_pair X (fun _ : SampleDomain => ())) h1, pair_proj_box_of_indep hNondegIff hk hxInFixedPolar hx (smul_partition_element_fixed_by_stabilizer W hc ρ),
    stabilizer_proj_const, (fixed_polar_iff_fixed_proj_eq_zero _).mp (smul_partition_inFixedPolar W hc ρ), box_zero]

end ZetaTheory.SelectedCoordinatePairs
