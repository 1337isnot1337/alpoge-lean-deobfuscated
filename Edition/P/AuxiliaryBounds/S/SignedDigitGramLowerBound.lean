/- Reading edition
Relates reductions and norms of signed digit expansions, splits profile mass sums over
option-sum indices, verifies numerical error budgets, and combines these to bound below a
Gram pairing with a signed digit expansion.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps
public import P.AuxiliaryBounds.S.ShearedFieldElementsAndErrorBound
public import P.ZeroEstimates.U.UnipotentShearMatrix
import P.AuxiliaryBounds.C.ConeStabilizerFixedSums
import P.AuxiliaryBounds.G.GridApproximationAndReductionBounds
import P.AuxiliaryBounds.R.RationalPathApproximationBounds
import P.AuxiliaryBounds.L.LogMeasureSupportIdentities
import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
import P.AuxiliaryBounds.P.PathApproximationReductionBounds
import P.AuxiliaryBounds.S.ShearUpdatesPreserveNondegeneracy
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.SignedDigitPairing
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

private theorem reduce_neg_signed_digit (w : Setup2) (P : Nat.Primes) (hSignedDigits : SignedDigitExpansion) :
    w.A.restrictValue P (hSignedDigits.neg2 w.A.toEquivariantModel) = hSignedDigits.neg2 (w.A.res P) := by
  unfold SignedDigitExpansion.neg2 indexElement
  rw [reduce_smul_action, ArithmeticModel.reduce_filtration_of_adapted _ _ (negStep_top_adapted _)]

private theorem shift_increment_neg (w : Setup2) (P : Nat.Primes) (hSignedDigits : SignedDigitExpansion) :
    (w.core P).shiftIncrement (hSignedDigits.neg2 (w.core P).W') = hSignedDigits.neg2 (w.A.res P) := by
  unfold SignedDigitExpansion.neg2 indexElement
  rw [Core.shift_increment_renaming_smul2]
  congr 1
  exact (w.core P).F _ (negStep_top_adapted _)

variable (w : Setup2) {ω : PrimeWeights2} {n : ℕ} {T scale12 lo hi supportUpper τ gatherBound ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → SampleDomain → ℤ) (c : Fin k → ℤ) (D : LocalModels.Data2 w.A.M k)

private theorem isBoundedBy_of_isIntegerStep {A : ArithmeticModel} {y : A.M.F} {r : ℕ} (hy : IsIntegerStep y r) {m : ℕ} (hm : 1 ≤ m) {S : ℝ}
    (hS : (r : ℝ) ≤ S) : GridBounded y (1 / (m : ℝ)) S := by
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

private theorem nondegenerate_shear6 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m]
    {E : σ → SampleDomain → ZMod m} (hE : Uniform2 fun o α => E α o) {i j' : σ} (hij : i ≠ j') (s : ZMod m) :
    Uniform2 fun o α => rowShear2 E i j' s α o := by
  have h := AuxiliaryTheory.EffectiveMixedShimuraModelForm.SignedDigits.nondegenerate_update_unimodular hE hij (isUnit_one (M := ZMod m)) s
  simpa only [rowShear2, one_mul] using h

private theorem norm_neg_eq_norm_top2 {K : Type} [Field K] (W : EquivariantModel K) (hSignedDigits : SignedDigitExpansion) :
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

private theorem profile_mass_sum_option_split {n : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [Fintype σ₁]
    (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) :
    profileMassSum n b = profileMassSum n (fun b' : σ₁ => b (some (.inr b'))) + (totalWeight5 n (b none) +
      profileMassSum n (fun a : σ₀ => b (some (.inl a)))) := by
  unfold profileMassSum
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  ring

private theorem height_constant_bound {X S heightSum T Λ : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hOneLeT5 : 1 ≤ T)
    (hΛ : X ^ 80 ≤ Λ) (hHeightSumBound2 : heightSum ≤ 3 * 10 ^ 9 * X ^ 7) : 8 * S * heightSum ≤ T * Λ := by
  have hXLower2 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have h1 : 8 * S * heightSum ≤ 8 * S * (3 * 10 ^ 9 * X ^ 7) := mul_le_mul_of_nonneg_left hHeightSumBound2 (by positivity)
  have h2 : 8 * S * (3 * 10 ^ 9 * X ^ 7) = 48 * 10 ^ 11 * X ^ 10 := by rw [hS]; ring
  have h3 : (48 * 10 ^ 11 : ℝ) ≤ X ^ 70 := by
    have : (100 : ℝ) ^ 70 ≤ X ^ 70 := pow_le_pow_left₀ (by norm_num) hX 70
    linarith only [this, show (48 * 10 ^ 11 : ℝ) ≤ 100 ^ 70 by norm_num]
  have h4 : 48 * 10 ^ 11 * X ^ 10 ≤ X ^ 80 := by
    have : X ^ 80 = X ^ 70 * X ^ 10 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hLambdaLower3 : 0 ≤ Λ := le_trans (by positivity) hΛ
  have h5 : Λ ≤ T * Λ := le_mul_of_one_le_left hLambdaLower3 hOneLeT5
  linarith only [h1, h2, h4, hΛ, h5]

private theorem error_budget_le_poly {X S B T cst heightY m : ℝ} (hX : 100 ≤ X) (hS : S = 200 * X ^ 3) (hB : B ≤ X)
    (hT : T ≤ X) (hDz : cst ≤ B) (hHeightYBound : heightY ≤ 2000 * (T + 1)) (hm1 : 1 ≤ m) (hm : m ≤ 17 * X) :
    cst + heightY + 2000 * S * Real.log (2 * S / (1 / m)) ≤ 3 * 10 ^ 9 * X ^ 7 := by
  have hXLower2 : 0 ≤ X := by linarith only [hX]
  have hS0 : 0 < S := by rw [hS]; positivity
  have hm0 : 0 < m := by linarith only [hm1]
  have hLogBound28 : Real.log (2 * S / (1 / m)) ≤ 2 * S * m := by
    have : 2 * S / (1 / m) = 2 * S * m := by field_simp
    rw [this]; exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only)
  have h1 : 2000 * S * Real.log (2 * S / (1 / m)) ≤ 2000 * S * (2 * S * (17 * X)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hLogBound28.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have h2 : 2000 * S * (2 * S * (17 * X)) = 2720 * 10 ^ 6 * X ^ 7 := by rw [hS]; ring
  have hX1 : X ≤ X ^ 7 := by
    have : (1 : ℝ) ≤ X ^ 6 := one_le_pow₀ (by linarith only [hX])
    calc X = X * 1 := by ring
      _ ≤ X * X ^ 6 := mul_le_mul_of_nonneg_left this hXLower2
      _ = X ^ 7 := by ring
  have hOneLeXSeventh : (1 : ℝ) ≤ X ^ 7 := one_le_pow₀ (by linarith only [hX])
  linarith only [h1, h2, hX1, hOneLeXSeventh, hDz, hHeightYBound, hB, hT]

theorem gram_lower_bound_signed_digit (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, IsDecreasingProfile n (b α))
    (hScaleLarge : 100 ≤ scale12) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12) (he₁ : e₁ ≤ scale12)
    (hScaledSqLeR : scale12 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < supportUpper)
    (hPrimeCondition3 : ∀ P ∈ ω.S, supportUpper ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (hEval13 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ scale12) (hV : ∀ α, Loc (V α))
    (hExistsApproximation : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V)
    (hτ : 0 ≤ τ) (hTauLeErr : τ ≤ gatherBound) (hCardErrLeHalf : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * gatherBound ≤ 1 / 2)
    (hc : Function.Injective c) (hLogBound28 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hMostPrimes3 : ω.ForMostGoodPrimes ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = shear6 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.isFiniteBasic (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (hCover18 : ∀ v, ω.ForMostGoodPrimes ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V →
      dist (w.A.restrictValue P (D.z v)) (w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    ∀ hSignedDigits : SignedDigitExpansion, norm2 (hSignedDigits.top w.A.toEquivariantModel) ^ 2 ≤ 3 * T → ∀ v,
      -(profileMassSum n (fun b' : σ₁ => b (some (.inr b'))) + (totalWeight5 n (b none) +
        profileMassSum n (fun a : σ₀ => b (some (.inl a))))) - 10 * (e₁ + 3) * T ≤
        pairing2 (D.z v) (hSignedDigits.neg2 w.A.toEquivariantModel) := by
  intro hSignedDigits htop v
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith only [hT]
  have hThreeLeK : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hEpsLeTenth : ε ≤ 1 / 10 := by
    by_cases hε0 : ε ≤ 0
    · linarith only [hε0]
    · replace hε0 := not_le.1 hε0
      have h5 : (5 : ℝ) * ε ≤ (k + 2) * ε := mul_le_mul_of_nonneg_right (by linarith only [hThreeLeK]) hε0.le
      linarith only [h5, hε]
  have hOneLeMulSpec : 1 ≤ scale12 := by linarith only [hScaleLarge]
  have hR1 : 1 ≤ R := by linarith only [hScaledSqLeR, show 0 ≤ scale12 ^ 2 * T ^ 2 by positivity]
  have hnN : norm2 (hSignedDigits.neg2 w.A.toEquivariantModel) = norm2 (hSignedDigits.top w.A.toEquivariantModel) := norm_neg_eq_norm_top2 _ hSignedDigits
  have hNegNormNonneg : 0 ≤ norm2 (hSignedDigits.neg2 w.A.toEquivariantModel) := normOf_nonneg _
  have hNegNormSqLeThreeT : norm2 (hSignedDigits.neg2 w.A.toEquivariantModel) ^ 2 ≤ 3 * T := by rw [hnN]; exact htop
  have hNegNormLeT : norm2 (hSignedDigits.neg2 w.A.toEquivariantModel) ≤ T := by
    have hThreeTLeTSq : 3 * T ≤ T ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) (by linarith only [hT])
    exact (pow_le_pow_iff_left₀ hNegNormNonneg (by linarith only [hT]) two_ne_zero).1 (hNegNormSqLeThreeT.trans hThreeTLeTSq)
  have hOneLeFactorT : 1 ≤ scale12 * T := by nlinarith only [hOneLeMulSpec, hOneLeT5]
  have hFactorTLeR : scale12 * T ≤ R := by
    have : scale12 * T ≤ (scale12 * T) ^ 2 := by
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith only [hOneLeFactorT]) hOneLeFactorT
    linarith only [this, hScaledSqLeR, show (scale12 * T) ^ 2 = scale12 ^ 2 * T ^ 2 by ring]
  have hZNormLeTwoR : norm2 (D.z v) ≤ 2 * R := by
    obtain ⟨P₀, hPrimeMem, hP₀⟩ := PrimeWeights2.ForMostGoodPrimes.exists ω (hCover18 v) (lt_of_le_of_lt hEpsLeTenth (by norm_num))
    obtain ⟨E₀, hEZero⟩ := hExistsApproximation P₀ hPrimeMem
    have h7 := ω.primeGe P₀ hPrimeMem
    have hd := hP₀ E₀ hEZero
    have hU := nondegenerate_shear6 hEZero.1 (Option.some_ne_none (Sum.inr j)).symm ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n))
    have hnl := w.norm_cone_sum_le P₀ h7 hb (ϱ := scale12.toNNReal)
      (fun α μ _ => by simpa using Real.toNNReal_le_toNNReal (hLowerBound17 α 0 μ)) hU
    have hsq : Real.sqrt (Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log P₀) ≤ T := by
      have hNLogPNonneg : 0 ≤ (n : ℝ) * Real.log P₀ :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P₀.2.one_lt.le))
      have hCardMulNLogPLeTSq : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log P₀ ≤ T * T := by
        rw [mul_assoc]
        exact mul_le_mul hcard (hn P₀ hPrimeMem) hNLogPNonneg (by linarith only [hT])
      calc Real.sqrt _ ≤ Real.sqrt (T * T) := Real.sqrt_le_sqrt hCardMulNLogPLeTSq
        _ = T := Real.sqrt_mul_self (by linarith only [hT])
    have hFactorToNNRealCast : ((scale12.toNNReal : ℝ≥0) : ℝ) = scale12 := Real.coe_toNNReal _ (by linarith only [hOneLeMulSpec])
    rw [hFactorToNNRealCast] at hnl
    have hModelNormLeMulSpecT : norm2 (w.coneSum2 P₀ n b (rowShear2 E₀ none (some (.inr j)) ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n)))) ≤ scale12 * T :=
      hnl.trans (mul_le_mul_of_nonneg_left hsq (by linarith only [hOneLeMulSpec]))
    have hLocalNormBound : norm2 (w.A.restrictValue P₀ (D.z v)) ≤ e₁ + scale12 * T := by
      generalize w.coneSum2 P₀ n b (rowShear2 E₀ none (some (.inr j)) ((c v : ℤ) : ZMod ((P₀ : ℕ) ^ n))) = L
        at hd hModelNormLeMulSpecT
      have h1 := dist_triangle (w.A.restrictValue P₀ (D.z v)) L 0
      have e1 : norm2 (w.A.restrictValue P₀ (D.z v)) = dist (w.A.restrictValue P₀ (D.z v)) 0 := rfl
      have e2 : norm2 L = dist L 0 := rfl
      rw [e1]
      linarith only [h1, hd, hModelNormLeMulSpecT, e2]
    rw [ArithmeticModel.norm_reduce] at hLocalNormBound
    linarith only [hLocalNormBound, he₁, hOneLeMulSpec, hOneLeT5, hFactorTLeR, show scale12 ≤ scale12 * T from le_mul_of_one_le_right (by linarith only [hOneLeMulSpec]) hOneLeT5]
  set X : ℝ := R + B + T + 100 with hXDef5
  have hB0 : 0 ≤ B := le_trans (w.d.D_nonneg (hfin v)) (hD v)
  have hHundredLeX : 100 ≤ X := by linarith only [hXDef5, hR1, hB0, hT]
  have hXLower2 : 0 < X := by linarith only [hHundredLeX]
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
  have hXLeCube : X ≤ X ^ 3 := by
    have : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ (by linarith only [hHundredLeX])
    nlinarith only [this, hXLower2]
  have hAuxEstimate := pathApprox_signedDigit_neg w hSignedDigits hOneLeT5 he'0 hEPrimeLeOne hNegNormLeT
  obtain ⟨y, hyFinite, hyGrid, hHeightYBound, hdy, -⟩ := w.exists_grid_approx_of_path hAuxEstimate hDeltaPos
  have hyS : 10 * T ^ 2 / e' + 2 * δ ≤ S := by
    have h1 : 10 * T ^ 2 / e' = 160 * X * T ^ 2 := by rw [hEPrimeEq]; field_simp; ring
    have hTLeX : T ≤ X := by linarith only [hXDef5, hR1, hB0]
    have h2 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) hTLeX 2
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [hHundredLeX])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hHundredLeX])
    rw [h1, hDimBound7]
    nlinarith only [h2, h3, h4, hXLower2]
  have hyGridBounded : GridBounded y δ S := gridBounded_mono_radius hyGrid hyS
  have hZvGridBounded : GridBounded (D.z v) δ S := by
    rw [hDeltaDef]
    refine isBoundedBy_of_isIntegerStep (D.int v) hm1 ?_
    linarith only [hR v, hXDef5, hB0, hT, hXLeCube, hDimBound7]
  have hDeltaLeS : δ ≤ S := by
    have h3 : δ ≤ 1 := hδ1.trans (by rw [div_le_one (by positivity)]; linarith only [hHundredLeX])
    have h4 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ (by linarith only [hHundredLeX])
    linarith only [h3, h4, hDimBound7]
  obtain ⟨-, hEstimate, -⟩ := w.box_height_and_reduction_bounds hDeltaPos hDeltaLeS (hfin v) hyFinite hZvGridBounded hyGridBounded
  set heightSum : ℝ := w.d.D (D.z v) + w.d.D y + 2000 * S * Real.log (2 * S / δ) with hForm
  have hK0 : 0 < T / (4 * S) := by positivity
  have hPrimeFamilyBound := ω.forMost_lt_of_weighted_log_sum (fun P => w.A.mapVector P (D.z v) y) (fun P => ArithmeticModel.map_vector_nonneg P _ _) hK0 (hEstimate ω.S)
  have hHeightSumBound2 : heightSum ≤ 3 * 10 ^ 9 * X ^ 7 := by
    have hTLeX : T ≤ X := by linarith only [hXDef5, hR1, hB0]
    have hBX : B ≤ X := by linarith only [hXDef5, hR1, hT]
    have := error_budget_le_poly (m := (m : ℝ)) hHundredLeX hDimBound7 hBX hTLeX (hD v) hHeightYBound (by exact_mod_cast hm1) hmLeSeventeenX
    exact this
  have hXPowLeLambda : X ^ 80 ≤ ω.Λ := by
    refine le_trans (pow_le_pow_left₀ hXLower2.le ?_ 80) hΛ
    nlinarith only [hXLower2, hThreeLeK]
  have hScaleBound := height_constant_bound hHundredLeX hDimBound7 hOneLeT5 hXPowLeLambda hHeightSumBound2
  have hRatioLeHalf : heightSum / (T / (4 * S) * ω.Λ) ≤ 1 / 2 := by
    have hLambdaLower3 : 0 < ω.Λ := ω.lambda_pos2
    have hDenominatorPos : 0 < T / (4 * S) * ω.Λ := by positivity
    rw [div_le_iff₀ hDenominatorPos]
    have e : 1 / 2 * (T / (4 * S) * ω.Λ) = T * ω.Λ / (8 * S) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith only [hScaleBound, show heightSum * (8 * S) = 8 * S * heightSum by ring]
  obtain ⟨P, hPMem, hPointEq2, hPrimeAux⟩ := PrimeWeights2.ForMostGoodPrimes.exists ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω (hCover18 v) hPrimeFamilyBound) (by linarith only [hRatioLeHalf, hEpsLeTenth])
  obtain ⟨E, hE⟩ := hExistsApproximation P hPMem
  have h7 := ω.primeGe P hPMem
  have hd := hPointEq2 E hE
  have hEOneNonneg : 0 ≤ e₁ := le_trans dist_nonneg hd
  have hU := nondegenerate_shear6 hE.1 (Option.some_ne_none (Sum.inr j)).symm ((c v : ℤ) : ZMod ((P : ℕ) ^ n))
  have hneg := Cone.neg_mass_sum_le_gram_cone (w.sys P h7) hb hU hSignedDigits
  have hSumConeEq : ∑ α, Cone.mass2 P n (b α) = profileMassSum n b := by
    have := (placeSums_eq_of_support w.uniform_zilber_pink_of_reduction b hb (fun α m μ h =>
      ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (hPrimeCondition3 P hPMem)⟩)).2
    exact this
  have hModelGram : pairing2 (w.coneSum2 P n b (rowShear2 E none (some (.inr j)) ((c v : ℤ) : ZMod ((P : ℕ) ^ n))))
      (hSignedDigits.neg2 (w.A.res P)) ≥ -profileMassSum n b := by
    rw [w.conePoint_eq_core_shift P h7, ← shift_increment_neg w P hSignedDigits, ((w.core P).pushforward_gram_and_norm_from_zero _ _).1, ← hSumConeEq]
    exact hneg
  generalize w.coneSum2 P n b (rowShear2 E none (some (.inr j)) ((c v : ℤ) : ZMod ((P : ℕ) ^ n))) = L at hd hModelGram
  have hResNegNormEq : norm2 (hSignedDigits.neg2 (w.A.res P)) = norm2 (hSignedDigits.neg2 w.A.toEquivariantModel) := by
    rw [← reduce_neg_signed_digit, ArithmeticModel.norm_reduce]
  have hnz : norm2 (w.A.restrictValue P (D.z v)) = norm2 (D.z v) := ArithmeticModel.norm_reduce _ _
  have h2 := abs_inner_sub_le_norm_mul_dist (hSignedDigits.neg2 (w.A.res P)) (w.A.restrictValue P (D.z v)) L
  have h3 := (DegreeTheory.reduce_dist_sq_and_inner_le w.d hDeltaPos (hfin v) hyFinite hZvGridBounded hyGridBounded P).2
  have h4 := abs_inner_sub_le_norm_mul_dist (w.A.restrictValue P (D.z v)) (w.A.restrictValue P y) (hSignedDigits.neg2 (w.A.res P))
  have h5 := abs_inner_sub_le_norm_mul_dist (D.z v) (hSignedDigits.neg2 w.A.toEquivariantModel) y
  have hdr : dist (w.A.restrictValue P y) (hSignedDigits.neg2 (w.A.res P)) ≤ dist y (hSignedDigits.neg2 w.A.toEquivariantModel) := by
    rw [← reduce_neg_signed_digit]; exact w.reduceFiltration_dist_le P _ _
  have hdist : dist y (hSignedDigits.neg2 w.A.toEquivariantModel) ≤ 3 / (16 * X) := by
    have : 3 / (16 * X) = 1 / (16 * X) + 2 * (1 / (16 * X)) := by ring
    rw [this]; linarith only [hdy, hδ1, hEPrimeEq]
  have hZNormLeTwoX : norm2 (D.z v) ≤ 2 * X := by linarith only [hZNormLeTwoR, hXDef5, hB0, hT]
  have hA : norm2 (D.z v) * dist y (hSignedDigits.neg2 w.A.toEquivariantModel) ≤ 3 / 8 := by
    have := mul_le_mul hZNormLeTwoX hdist dist_nonneg (by linarith only [hXLower2])
    have e : 2 * X * (3 / (16 * X)) = 3 / 8 := by field_simp; ring
    linarith only [this, e]
  have hB : e₁ * norm2 (hSignedDigits.neg2 w.A.toEquivariantModel) ≤ e₁ * T := mul_le_mul_of_nonneg_left hNegNormLeT hEOneNonneg
  have hC : 4 * S * w.A.mapVector P (D.z v) y < T := by
    have hS0 : 0 < 4 * S := by positivity
    have := (lt_div_iff₀ hS0).1 (by simpa [mul_comm] using hPrimeAux)
    linarith only [this, show w.A.mapVector P (D.z v) y * (4 * S) = 4 * S * w.A.mapVector P (D.z v) y by ring]
  have hD1 : dist (w.A.restrictValue P (D.z v)) L ≤ e₁ := hd
  have hB' : norm2 (hSignedDigits.neg2 (w.A.res P)) * dist (w.A.restrictValue P (D.z v)) L ≤ e₁ * norm2 (hSignedDigits.neg2 w.A.toEquivariantModel) := by
    rw [hResNegNormEq, mul_comm]; exact mul_le_mul_of_nonneg_right hD1 hNegNormNonneg
  have hA' : norm2 (w.A.restrictValue P (D.z v)) * dist (w.A.restrictValue P y) (hSignedDigits.neg2 (w.A.res P)) ≤ 3 / 8 := by
    rw [hnz]; exact (mul_le_mul_of_nonneg_left hdr (normOf_nonneg _)).trans hA
  have hZNormMulDistBound : norm2 (D.z v) * dist (hSignedDigits.neg2 w.A.toEquivariantModel) y ≤ 3 / 8 := by rw [dist_comm]; exact hA
  rw [inner_comm (hSignedDigits.neg2 (w.A.res P)) (w.A.restrictValue P (D.z v)), inner_comm (hSignedDigits.neg2 (w.A.res P)) L] at h2
  rw [← profile_mass_sum_option_split]
  have h2' := (abs_le.1 h2).1
  have hFirstAbsLower := (abs_le.1 h4).1
  have hSecondAbsLower := (abs_le.1 h5).1
  have hErrorTBound : e₁ * T + T + 1 ≤ 10 * (e₁ + 3) * T := by nlinarith only [hEOneNonneg, hOneLeT5]
  linarith only [hModelGram, h2', h3, hFirstAbsLower, hSecondAbsLower, hA', hZNormMulDistBound, hB, hB', hC, hErrorTBound]

end ZeroEstimates.SignedDigitPairing
