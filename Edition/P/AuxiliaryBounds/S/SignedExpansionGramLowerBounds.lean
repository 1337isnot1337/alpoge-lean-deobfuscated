/- Reading edition
Collects auxiliary facts on negated expansions, row shears and integer steps, together
with explicit polynomial parameter inequalities, and combines them into a lower bound for
Gram pairings under transfer hypotheses.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeTransferHypotheses
import P.AuxiliaryBounds.F.FieldGridHeightAndReductionDefects
import P.AuxiliaryBounds.P.PathApproximationScalingBounds
import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
import P.AuxiliaryBounds.B.BoundedFiltrationsAndReductionBasics
import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
import P.AuxiliaryBounds.C.ConeStabilizerFixedSums
import P.AuxiliaryBounds.L.LogMeasureSupportIdentities
import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
import P.AuxiliaryBounds.G.GridApproximationAndReductionBounds
import P.AuxiliaryBounds.S.ShearUpdatesPreserveNondegeneracy
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

private theorem shift_increment_neg_res (W : ZeroEstimates.Setup2) (P : Nat.Primes) (hSignedDigits : SignedDigitExpansion) :
    (W.core P).shiftIncrement (hSignedDigits.neg2 (W.core P).W') = hSignedDigits.neg2 (W.A.res P) := by
  unfold SignedDigitExpansion.neg2 indexElement
  rw [Core.shift_increment_renaming_smul2]
  congr 1
  exact (W.core P).F _ (negStep_top_adapted _)

private theorem gram_model_neg_lower_bound (W : ZeroEstimates.Setup2) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {ν : Type} [Fintype ν]
    [DecidableEq ν] {n : ℕ} {a : ν → ℕ → ℝ → ℝ≥0} (ha : ∀ i, IsDecreasingProfile n (a i))
    {E : ν → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o i => E i o) (hSignedDigits : SignedDigitExpansion) :
    -(∑ i, Cone.mass2 P n (a i)) ≤ pairing2 (W.coneSum2 P n a E) (hSignedDigits.neg2 (W.A.res P)) := by
  rw [W.conePoint_eq_core_shift P h7, ← shift_increment_neg_res W P hSignedDigits, ((W.core P).pushforward_gram_and_norm_from_zero _ _).1]
  exact Cone.neg_mass_sum_le_gram_cone (W.sys P h7) ha hE hSignedDigits

private theorem row_shear_nondegenerate {σ : Type} [Fintype σ] {_ : DecidableEq σ} {m : ℕ} [NeZero m]
    {E : σ → SampleDomain → ZMod m} (hE : Uniform2 fun o α => E α o) {i j' : σ} (hij : i ≠ j') (s : ZMod m) :
    Uniform2 fun o α => rowShear2 E i j' s α o := by
  have h := AuxiliaryTheory.EffectiveMixedShimuraModelForm.SignedDigits.nondegenerate_update_unimodular hE hij (isUnit_one (M := ZMod m)) s
  simpa only [rowShear2, one_mul] using h

private theorem norm_neg_eq_norm_top {K : Type} [Field K] (W : EquivariantModel K) (hSignedDigits : SignedDigitExpansion) :
    norm2 (hSignedDigits.neg2 W) = norm2 (hSignedDigits.top W) := by
  have hnt : hSignedDigits.neg2 W ⊞₂ hSignedDigits.top W = 0 := DigitPartitions.neg_box_top2 (W := W) hSignedDigits
  have hsq : norm2 (hSignedDigits.neg2 W) ^ 2 + norm2 (hSignedDigits.top W) ^ 2 + 2 * pairing2 (hSignedDigits.neg2 W) (hSignedDigits.top W) = 0 := by
    rw [← normOf_box_sq, hnt, normOf_zero]; ring
  have hip := abs_inner_le_norm_mul_norm (hSignedDigits.neg2 W) (hSignedDigits.top W)
  have hNegNormProdLeGram : -(norm2 (hSignedDigits.neg2 W) * norm2 (hSignedDigits.top W)) ≤ pairing2 (hSignedDigits.neg2 W) (hSignedDigits.top W) := by
    linarith [neg_abs_le (pairing2 (hSignedDigits.neg2 W) (hSignedDigits.top W))]
  have h1 : (norm2 (hSignedDigits.neg2 W) - norm2 (hSignedDigits.top W)) ^ 2 ≤ 0 := by nlinarith
  have h2 : norm2 (hSignedDigits.neg2 W) - norm2 (hSignedDigits.top W) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

private theorem integer_step_grid_bounded {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L}
    {y : w.W.M.F} {r : ℕ} (hy : IsIntegerStep y r) {m : ℕ} (hm : 1 ≤ m) {S : ℝ} (hS : (r : ℝ) ≤ S) :
    GridBounded y (1 / (m : ℝ)) S := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [h1 a, h1 (1 / (m : ℝ) * ⌈a / (1 / (m : ℝ))⌉)]
    congr 2
    have hDivRecipEqMul : a / (1 / (m : ℝ)) = a * m := by field_simp
    rw [hDivRecipEqMul]
    apply le_antisymm
    · apply Int.ceil_mono
      have h0 : a * m ≤ (⌈a * m⌉ : ℝ) := Int.le_ceil _
      rw [one_div_mul_eq_div, le_div_iff₀ hm0]
      exact h0
    · apply Int.ceil_le.2
      have hc : ⌈a * m⌉ ≤ ⌈a⌉ * (m : ℤ) := by
        apply Int.ceil_le.2
        push_cast
        exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hm0.le
      have hc' : ((⌈a * m⌉ : ℤ) : ℝ) ≤ (⌈a⌉ : ℝ) * m := by exact_mod_cast hc
      rw [one_div_mul_eq_div, div_le_iff₀ hm0]
      exact hc'
  · refine top_unique ?_
    rw [← h2]
    exact y.anti (neg_le_neg hS)
  · rw [h1 a]
    refine le_bot_iff.1 ?_
    rw [← h3]
    apply y.anti
    have hrCastLtA : (r : ℝ) < a := lt_of_le_of_lt hS ha
    have hca : (r : ℤ) < ⌈a⌉ := by
      rw [← Int.cast_lt (R := ℝ)]
      exact lt_of_lt_of_le (by exact_mod_cast hrCastLtA) (Int.le_ceil a)
    have : (r : ℤ) + 1 ≤ ⌈a⌉ := hca
    exact_mod_cast this

private theorem height_budget_le_poly {X S B T c cst heightY m : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (hc : c ≤ T) (hc0 : 0 ≤ c) (hDz : cst ≤ B) (hHeightYBound : heightY ≤ c * (T + 1)) (hm1 : 1 ≤ m)
    (hm : m ≤ 17 * X) :
    cst + heightY + c * S * Real.log (2 * S / (1 / m)) ≤ 2 * 10 ^ 6 * X ^ 8 := by
  have hXLower2 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hm0 : 0 < m := by linarith only [hm1]
  have he : 2 * S / (1 / m) = 2 * S * m := by field_simp
  have hLogRatioUpper : Real.log (2 * S / (1 / m)) ≤ 2 * S * (17 * X) := by
    rw [he]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    have : 2 * S * m ≤ 2 * S * (17 * X) := mul_le_mul_of_nonneg_left hm (by positivity)
    linarith only [this]
  have hLogRatioNonneg : 0 ≤ Real.log (2 * S / (1 / m)) := by
    rw [he]; apply Real.log_nonneg
    have hCubeLower3 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hX])
    have h1 : (1 : ℝ) ≤ S := by rw [hS]; linarith only [hCubeLower3]
    nlinarith only [h1, hm1]
  have hcLeX : c ≤ X := hc.trans hT
  have h1 : c * S * Real.log (2 * S / (1 / m)) ≤ X * S * (2 * S * (17 * X)) := by
    have := mul_le_mul_of_nonneg_right hcLeX hS0.le
    exact mul_le_mul this hLogRatioUpper hLogRatioNonneg (by positivity)
  have h2 : X * S * (2 * S * (17 * X)) = 1360000 * X ^ 8 := by rw [hS]; ring
  have hTPos4 : 0 ≤ T := hc0.trans hc
  have h3 : heightY ≤ X * (X + 1) := hHeightYBound.trans (mul_le_mul hcLeX (by linarith only [hT]) (by linarith only [hTPos4]) hXLower2)
  have hX2 : X * (X + 1) + X ≤ X ^ 8 := by
    have a1 : X ^ 3 ≤ X ^ 8 := pow_le_pow_right₀ (by linarith only [hX]) (by norm_num)
    have hHundredXLeXSq : 100 * X ≤ X ^ 2 := by nlinarith only [hX]
    have hHundredXSqLeXCube : 100 * X ^ 2 ≤ X ^ 3 := by
      have := mul_le_mul_of_nonneg_left hHundredXLeXSq hXLower2
      nlinarith only [this]
    nlinarith only [a1, hHundredXLeXSq, hHundredXSqLeXCube, hX]
  linarith only [h1, h2, h3, hX2, hDz, hB, pow_nonneg hXLower2 8]

private theorem height_ratio_le_half {X S heightSum T c Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hOneLeT5 : 1 ≤ T)
    (hc : c ≤ T) (hc0 : 0 ≤ c) (hΛ : X ^ 90 ≤ Λ) (hHeightSumBound2 : heightSum ≤ 2 * 10 ^ 6 * X ^ 8) :
    c * heightSum / (T / (4 * S) * Λ) ≤ 1 / 2 := by
  have hXLower2 : 0 < X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hTPos4 : 0 < T := by linarith only [hOneLeT5]
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 2 * (T / (4 * S) * Λ) = T * Λ / (8 * S) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : c * heightSum ≤ T * (2 * 10 ^ 6 * X ^ 8) := by
    calc c * heightSum ≤ c * (2 * 10 ^ 6 * X ^ 8) := mul_le_mul_of_nonneg_left hHeightSumBound2 hc0
      _ ≤ T * (2 * 10 ^ 6 * X ^ 8) := mul_le_mul_of_nonneg_right hc (by positivity)
  have h2 : T * (2 * 10 ^ 6 * X ^ 8) * (8 * S) = T * (32 * 10 ^ 8 * X ^ 11) := by rw [hS]; ring
  have h3 : (32 * 10 ^ 8 : ℝ) ≤ X ^ 79 := by
    have : (100 : ℝ) ^ 79 ≤ X ^ 79 := pow_le_pow_left₀ (by norm_num) hX 79
    linarith only [this, show (32 * 10 ^ 8 : ℝ) ≤ 100 ^ 79 by norm_num]
  have h4 : 32 * 10 ^ 8 * X ^ 11 ≤ Λ := by
    have : X ^ 90 = X ^ 79 * X ^ 11 := by ring
    nlinarith only [h3, this, hΛ, pow_pos hXLower2 11]
  have h5 : c * heightSum * (8 * S) ≤ T * (2 * 10 ^ 6 * X ^ 8) * (8 * S) := mul_le_mul_of_nonneg_right h1 (by positivity)
  nlinarith only [h5, h2, h4, hTPos4]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : Setup2 L} {ω : PrimeWeights2} {n : ℕ} {T scale12 supportUpper τ gatherBound ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {component2 : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → SampleDomain → 𝓞 L}
  {cN : Fin k → ℤ} {D : LocalModels.Data2 w.W.M k}

theorem transfer_gram_lower_bound (hI : TransferHypotheses w ω n T scale12 supportUpper τ gatherBound ε e₁ R B j component2 b k V cN D) :
    ∀ hSignedDigits : SignedDigitExpansion, norm2 (hSignedDigits.top w.W) ^ 2 ≤ 3 * T → ∀ v,
      -profileMassSum n b - 10 * (e₁ + 3) * T ≤ pairing2 (D.z v) (hSignedDigits.neg2 w.W) := by
  let _ : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  intro hSignedDigits htop v
  have hT := hI.hT
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith only [hT]
  have hThreeLeK : (3 : ℝ) ≤ k := by exact_mod_cast hI.hk
  have hEpsLeTenth : ε ≤ 1 / 10 := by
    by_cases hε0 : ε ≤ 0
    · linarith only [hε0]
    · replace hε0 := not_le.1 hε0
      have h5 : (5 : ℝ) * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [hThreeLeK]) hε0.le
      linarith only [h5, hI.hε]
  have hOneLeFactor : 1 ≤ scale12 := by linarith only [hI.hScaleLarge]
  have hR1 : 1 ≤ R := by linarith only [hI.hScaledSqLeR, show 0 ≤ scale12 ^ 2 * T ^ 2 by positivity]
  have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hOneLeOptionCard : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 Fintype.card_ne_zero
  have hCardDLeT : (Fintype.card w.D : ℝ) ≤ T := by nlinarith only [hI.hcard, hD1, hOneLeOptionCard]
  have hAutCardEqCardD : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.card_index_eq_finrank2, Fintype.card_eq_nat_card]
    exact IsGalois.card_aut_eq_finrank (F := ℚ) (E := L)
  have hIndexCardLeT : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod, hAutCardEqCardD]; push_cast; linarith only [hI.hcard]
  have hnN : norm2 (hSignedDigits.neg2 w.W) = norm2 (hSignedDigits.top w.W) := norm_neg_eq_norm_top _ hSignedDigits
  have hNegNormNonneg : 0 ≤ norm2 (hSignedDigits.neg2 w.W) := normOf_nonneg _
  have hNegNormSqLeThreeT : norm2 (hSignedDigits.neg2 w.W) ^ 2 ≤ 3 * T := by rw [hnN]; exact htop
  have hNegNormLeT : norm2 (hSignedDigits.neg2 w.W) ≤ T := by
    have hThreeTLeTSq : 3 * T ≤ T ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by linarith only [hT])
    exact (pow_le_pow_iff_left₀ hNegNormNonneg (by linarith only [hT]) two_ne_zero).1 (hNegNormSqLeThreeT.trans hThreeTLeTSq)
  have hOneLeFactorT : 1 ≤ scale12 * T := by nlinarith only [hOneLeFactor, hOneLeT5]
  have hFactorTLeR : scale12 * T ≤ R := by
    have : scale12 * T ≤ (scale12 * T) ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith only [hOneLeFactorT]) hOneLeFactorT
    linarith only [this, hI.hScaledSqLeR, show (scale12 * T) ^ 2 = scale12 ^ 2 * T ^ 2 by ring]
  set X : ℝ := R + B + T + 100 with hXDef5
  have hB0 : 0 ≤ B := le_trans (w.height_nonneg30 (hI.hfin v)) (hI.hD v)
  have hHundredLeX : 100 ≤ X := by linarith only [hXDef5, hR1, hB0, hT]
  have hXLower2 : 0 < X := by linarith only [hHundredLeX]
  have hTLeX : T ≤ X := by linarith only [hXDef5, hR1, hB0]
  have hBX : B ≤ X := by linarith only [hXDef5, hR1, hT]
  set e' : ℝ := 1 / (16 * X) with hEPrimeEq
  have he'0 : 0 < e' := by positivity
  have hEPrimeLeOne : e' ≤ 1 := by
    rw [hEPrimeEq, div_le_one (by positivity)]; linarith only [hHundredLeX]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈16 * X⌉₊ := ⟨_, rfl⟩
  have hSixteenXLeM : 16 * X ≤ m := hm ▸ Nat.le_ceil _
  have hmLeSeventeenX : (m : ℝ) ≤ 17 * X := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 16 * X by positivity)
    rw [← hm] at this; linarith only [this, hHundredLeX]
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith only [hSixteenXLeM, hHundredLeX])
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  set δ : ℝ := 1 / (m : ℝ) with hDeltaDef
  have hDeltaPos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / (16 * X) := one_div_le_one_div_of_le (by positivity) hSixteenXLeM
  set S : ℝ := 200 * X ^ 3 with hDimBound7
  have hS0 : 0 < S := by positivity
  have hCubeLower3 : X ≤ X ^ 3 := by
    have : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ (by linarith only [hHundredLeX])
    nlinarith only [this, hXLower2]
  have hAuxEstimate := pathApprox_signedDigit_neg w hSignedDigits hOneLeT5 he'0 hEPrimeLeOne hNegNormLeT
  obtain ⟨y, hyFinite, hyGrid, hHeightYBound, hdy, -⟩ := w.exists_grid_approx_of_path hAuxEstimate hDeltaPos
  have hyS : 10 * T ^ 2 / e' + 2 * δ ≤ S := by
    have h1 : 10 * T ^ 2 / e' = 160 * X * T ^ 2 := by rw [hEPrimeEq]; field_simp; ring
    have h2 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) hTLeX 2
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [hHundredLeX])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hHundredLeX])
    rw [h1, hDimBound7]
    nlinarith only [h2, h3, h4, hXLower2]
  have hyGridBounded : GridBounded y δ S := gridBounded_mono_radius hyGrid hyS
  have hZvGridBounded : GridBounded (D.z v) δ S := by
    rw [hDeltaDef]
    refine integer_step_grid_bounded (D.int v) hm1 ?_
    linarith only [hI.hR v, hXDef5, hB0, hT, hCubeLower3, hDimBound7]
  have hDeltaLeS : δ ≤ S := by
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [hHundredLeX])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hHundredLeX])
    linarith only [h3, h4, hDimBound7]
  obtain ⟨-, hGridEstimate, -⟩ := w.box_height_and_reduction_bounds hDeltaPos hDeltaLeS (hI.hfin v) hyFinite hZvGridBounded hyGridBounded
  have hK0 : 0 < T / (4 * S) := by positivity
  have hOmegaEstimate := w.forMostGoodPrimes_lt_of_sum_bound hI.hω (fun q => w.reductionDefectTerm q (D.z v) y S)
    (fun q => (BoundedFiltrationBasics.reduction_defect_bounds w q (hI.hfin v) hyFinite hS0).1) hGridEstimate hK0
  have hHeightSumBound2 : w.negativeDegreeIntegral (D.z v) + w.negativeDegreeIntegral y + w.supportedSet * S * Real.log (2 * S / δ) ≤ 2 * 10 ^ 6 * X ^ 8 := by
    have hConstantNonneg : 0 ≤ w.supportedSet := le_trans (by linarith only [hD1]) w.card_index_le_scale
    exact height_budget_le_poly (m := (m : ℝ)) hHundredLeX hDimBound7 hBX hTLeX hI.hHeightLeT hConstantNonneg (hI.hD v)
      (hHeightYBound.trans (le_of_eq (by ring))) (by exact_mod_cast hm1) hmLeSeventeenX
  have hXPowLeLambda : X ^ 90 ≤ ω.Λ := by
    refine le_trans (pow_le_pow_left₀ hXLower2.le ?_ 90) hI.hΛ
    nlinarith only [hXLower2, hThreeLeK]
  have hErrorBound3 := height_ratio_le_half hHundredLeX hDimBound7 hOneLeT5 hCardDLeT (by linarith only [hD1]) hXPowLeLambda hHeightSumBound2
  obtain ⟨P, hPMem, hPPointEq, hPAuxBound⟩ :=
    PrimeWeights2.ForMostGoodPrimes.exists ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω (hI.hCover18 v) hOmegaEstimate) (by linarith only [hErrorBound3, hEpsLeTenth])
  have hPMemSub : P ∈ w.SubFamily := hI.hω (Finset.mem_coe.2 hPMem)
  obtain ⟨E, hE⟩ := hI.hExistsApproximation P hPMem
  have h7 := ω.primeGe P hPMem
  have hd := hPPointEq E hE
  have hErrorNonneg : 0 ≤ e₁ := le_trans dist_nonneg hd
  have hNoneNeSomeInr : ((none, component2) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), component2) := by simp
  have hU : Uniform2 fun o i =>
      rowShear2 E (none, component2) (some (.inr j), component2) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n)) i o := by
    convert row_shear_nondegenerate hE.1 hNoneNeSomeInr ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))
  obtain ⟨paddedTensor, hLc⟩ : ∃ paddedTensor : (w.A.res P).M.F, paddedTensor = w.toBase5.coneSum2 P n b
      (rowShear2 E (none, component2) (some (.inr j), component2) ((cN v : ℤ) : ZMod ((P : ℕ) ^ n))) := ⟨_, rfl⟩
  have hMappedDistLeError : dist (w.reduce2 P (D.z v)) paddedTensor ≤ e₁ := by rw [hLc]; exact hd
  have hConeSumEq : ∑ i, Cone.mass2 P n (b i) = profileMassSum n b :=
    (placeSums_eq_of_support w.uniform_zilber_pink_of_reduction b hI.hb (fun i m' μ h =>
      ⟨(hI.hsupp i m' μ h).1, lt_of_lt_of_le (hI.hsupp i m' μ h).2 (hI.hPrimeCondition3 P hPMem)⟩)).2
  have hNegConeSumLeGram : -profileMassSum n b ≤ pairing2 paddedTensor (hSignedDigits.neg2 (w.A.res P)) := by
    rw [hLc, ← hConeSumEq]; exact gram_model_neg_lower_bound w.toBase5 P h7 hI.hb hU hSignedDigits
  have hTensorNormLeFactorT : norm2 paddedTensor ≤ scale12 * T := by
    have hsq : Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) * n * Real.log P) ≤ T := by
      have hNLogNonneg : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have hCardNLogPLeTSq : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log P ≤ T * T := by
        rw [mul_assoc]
        exact mul_le_mul hIndexCardLeT (hI.hn P hPMem) hNLogNonneg (by linarith only [hT])
      calc Real.sqrt _ ≤ Real.sqrt (T * T) := Real.sqrt_le_sqrt hCardNLogPLeTSq
        _ = T := Real.sqrt_mul_self (by linarith only [hT])
    have hnl := w.toBase5.norm_cone_sum_le P h7 hI.hb (ϱ := scale12.toNNReal)
      (fun i μ _ => by simpa using Real.toNNReal_le_toNNReal (hI.hLowerBound17 i 0 μ)) hU
    have hFactorToNNRealCast : ((scale12.toNNReal : ℝ≥0) : ℝ) = scale12 := Real.coe_toNNReal _ (by linarith only [hOneLeFactor])
    rw [hFactorToNNRealCast] at hnl
    rw [hLc]
    exact hnl.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [hOneLeFactor]))
  have hMappedZNormEq : norm2 (w.reduce2 P (D.z v)) = norm2 (D.z v) := (w.reduceAt_firstMoment_and_norm hPMemSub (D.z v)).2
  have hZNormLeTwoX : norm2 (D.z v) ≤ 2 * X := by
    have h1 := dist_triangle (w.reduce2 P (D.z v)) paddedTensor 0
    have e1 : norm2 (w.reduce2 P (D.z v)) = dist (w.reduce2 P (D.z v)) 0 := rfl
    have e2 : norm2 paddedTensor = dist paddedTensor 0 := rfl
    have hLowerBound17 : scale12 ≤ scale12 * T := le_mul_of_one_le_right (by linarith only [hOneLeFactor]) hOneLeT5
    linarith only [h1, e1, e2, hMappedDistLeError, hTensorNormLeFactorT, hMappedZNormEq, hI.he₁, hFactorTLeR, hLowerBound17, hXDef5, hB0, hT]
  have hMapNegEq : w.reduce2 P (hSignedDigits.neg2 w.W) = hSignedDigits.neg2 (w.A.res P) := by
    unfold SignedDigitExpansion.neg2
    rw [w.reduceAt_smul_renaming hPMemSub, w.reduceAt_indexElement hPMemSub]
  have hRestrictedNegNormEq : norm2 (hSignedDigits.neg2 (w.A.res P)) = norm2 (hSignedDigits.neg2 w.W) := by
    rw [← hMapNegEq]; exact (w.reduceAt_firstMoment_and_norm hPMemSub _).2
  have hRestrictionEstimate := BoundedFiltrationBasics.reduction_defect_bounds w (w.primePoint P hPMemSub) (hI.hfin v) hyFinite hS0
  have hDistSqLeMappedDistSqAdd : dist (D.z v) y ^ 2 ≤ dist (w.reduce2 P (D.z v)) (w.reduce2 P y) ^ 2 +
      8 * S * w.reductionDefectTerm (w.primePoint P hPMemSub) (D.z v) y S := by
    rw [w.prime_reduction_eq_reduce_filtration hPMemSub, w.prime_reduction_eq_reduce_filtration hPMemSub]; exact hRestrictionEstimate.2.2
  have hcol : w.reductionDefectTerm (w.primePoint P hPMemSub) (D.z v) y S < T / (4 * S) := hPAuxBound hPMemSub
  have hC : 4 * S * w.reductionDefectTerm (w.primePoint P hPMemSub) (D.z v) y S < T := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * S)).1 hcol
    linarith only [this]
  have hDistSqEq := dist_sq_eq_norm_sq_sub_inner (D.z v) y
  have hMappedDistSqEq := dist_sq_eq_norm_sq_sub_inner (w.reduce2 P (D.z v)) (w.reduce2 P y)
  rw [hMappedZNormEq, (w.reduceAt_firstMoment_and_norm hPMemSub y).2] at hMappedDistSqEq
  have hMappedGramLeGramAddT : pairing2 (w.reduce2 P (D.z v)) (w.reduce2 P y) ≤ pairing2 (D.z v) y + T := by
    linarith only [hDistSqLeMappedDistSqAdd, hDistSqEq, hMappedDistSqEq, hC]
  have hdist : dist y (hSignedDigits.neg2 w.W) ≤ 3 / (16 * X) := by
    have : 3 / (16 * X) = 1 / (16 * X) + 2 * (1 / (16 * X)) := by ring
    rw [this]; linarith only [hdy, hδ1, hEPrimeEq]
  have hdr : dist (w.reduce2 P y) (hSignedDigits.neg2 (w.A.res P)) ≤ dist y (hSignedDigits.neg2 w.W) := by
    rw [← hMapNegEq]; exact w.local_map_dist_le P _ _
  have hA : norm2 (D.z v) * dist y (hSignedDigits.neg2 w.W) ≤ 3 / 8 := by
    have := mul_le_mul hZNormLeTwoX hdist dist_nonneg (by linarith only [hXLower2])
    have e : 2 * X * (3 / (16 * X)) = 3 / 8 := by field_simp; ring
    linarith only [this, e]
  have hA' : norm2 (w.reduce2 P (D.z v)) * dist (w.reduce2 P y) (hSignedDigits.neg2 (w.A.res P)) ≤ 3 / 8 := by
    rw [hMappedZNormEq]; exact (mul_le_mul_of_nonneg_left hdr (normOf_nonneg _)).trans hA
  have hZNormDistLeThreeEighths : norm2 (D.z v) * dist (hSignedDigits.neg2 w.W) y ≤ 3 / 8 := by rw [dist_comm]; exact hA
  have hB' : norm2 (hSignedDigits.neg2 (w.A.res P)) * dist (w.reduce2 P (D.z v)) paddedTensor ≤ e₁ * T := by
    rw [hRestrictedNegNormEq, mul_comm]; exact mul_le_mul hMappedDistLeError hNegNormLeT hNegNormNonneg hErrorNonneg
  have h2 := abs_inner_sub_le_norm_mul_dist (hSignedDigits.neg2 (w.A.res P)) (w.reduce2 P (D.z v)) paddedTensor
  rw [inner_comm (hSignedDigits.neg2 (w.A.res P)) (w.reduce2 P (D.z v)), inner_comm (hSignedDigits.neg2 (w.A.res P)) paddedTensor] at h2
  have h4 := abs_inner_sub_le_norm_mul_dist (w.reduce2 P (D.z v)) (w.reduce2 P y) (hSignedDigits.neg2 (w.A.res P))
  have h5 := abs_inner_sub_le_norm_mul_dist (D.z v) (hSignedDigits.neg2 w.W) y
  have h2' := (abs_le.1 h2).1
  have hFirstAbsLower := (abs_le.1 h4).1
  have hSecondAbsLower := (abs_le.1 h5).1
  have hErrorTBound : e₁ * T + T + 1 ≤ 10 * (e₁ + 3) * T := by nlinarith only [hErrorNonneg, hOneLeT5]
  linarith only [hNegConeSumLeGram, h2', hFirstAbsLower, hSecondAbsLower, hMappedGramLeGramAddT, hA', hZNormDistLeThreeEighths, hB', hErrorTBound]

end ZeroEstimates.Field.Quantitative2
