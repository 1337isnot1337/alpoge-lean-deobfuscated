/- Reading edition
Verifies an admissible sign point and proves that the weighted family is asymptotically
monotone for large constants, under bounds on encodings and moduli.
-/

module
public import P.Zeta.T.TieredSupplyProfiles
public import P.Zeta.F.FilterFamilyAsymptotics
public import P.Zeta.A.AsymptoticModulusStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

namespace MonotoneLift

theorem card_le_of_injective_bounded {κ m N : ℕ} [NeZero N] {𝓔 : Finset (CoordIndex2 κ m → ℤ)} (hinj : Function.Injective (gridLiftInt 𝓔 N)) {maxBound2 : ℝ}
    (hR : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ maxBound2) (hSizePos2 : 0 ≤ maxBound2) :
    (Fintype.card (weightedSimplex 𝓔 N) : ℝ) ≤ (2 * maxBound2 + 1) ^ (κ * (m + 1)) := by
  have hmem : ∀ x α, gridLiftInt 𝓔 N x α ∈ Finset.Icc (-⌊maxBound2⌋) ⌊maxBound2⌋ := by
    intro x α
    have h := hR x α
    rw [Finset.mem_Icc]
    constructor
    · have h1 : ((-(gridLiftInt 𝓔 N x α) : ℤ) : ℝ) ≤ maxBound2 := by
        have := neg_abs_le ((gridLiftInt 𝓔 N x α : ℤ) : ℝ)
        push_cast
        linarith
      have h2 : -(gridLiftInt 𝓔 N x α) ≤ ⌊maxBound2⌋ := Int.le_floor.mpr h1
      linarith
    · exact Int.le_floor.mpr (le_trans (le_abs_self _) h)
  let f : weightedSimplex 𝓔 N → (CoordIndex2 κ m → Finset.Icc (-⌊maxBound2⌋) ⌊maxBound2⌋) := fun x α => ⟨gridLiftInt 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    exact congrArg Subtype.val (congrFun hxy α)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc] at hc
  have hIndexCardEq : Fintype.card (CoordIndex2 κ m) = κ * (m + 1) := by
    simp only [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
  rw [hIndexCardEq] at hc
  have hF0 : 0 ≤ ⌊maxBound2⌋ := Int.floor_nonneg.mpr hSizePos2
  have h0 : 0 ≤ ⌊maxBound2⌋ + 1 - -⌊maxBound2⌋ := by omega
  have e : (((⌊maxBound2⌋ + 1 - -⌊maxBound2⌋).toNat : ℕ) : ℝ) = 2 * (⌊maxBound2⌋ : ℝ) + 1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    push_cast
    ring
  have hfl := Int.floor_le maxBound2
  have hc' : (Fintype.card (weightedSimplex 𝓔 N) : ℝ) ≤ (((⌊maxBound2⌋ + 1 - -⌊maxBound2⌋).toNat : ℕ) : ℝ) ^ (κ * (m + 1)) := by
    exact_mod_cast hc
  rw [e] at hc'
  refine hc'.trans (pow_le_pow_left₀ ?_ (by linarith) _)
  have : (0 : ℝ) ≤ (⌊maxBound2⌋ : ℝ) := by exact_mod_cast hF0
  linarith

theorem sign_point_admissible : TransferCertificate.admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem node_weight_le_four2 (v : IntegralProjectivePoint) : (nodeWeight v : ℝ) ≤ 4 := by
  cases v <;> norm_num [nodeWeight]

end MonotoneLift

open MonotoneLift

theorem asympMonotone_of_large : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {ε Θ : ℝ} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {ϖ : ℝ≥0}
      {R i₀ : ℕ},
    ScaleConditions2 c sc g → PrimePowerApproximation.isAdmissible2 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (gridLiftInt 𝓔 N) →
    (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    TransferCertificate.AsympMonotone (truncatedSimplexFamily (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (PrimePowerApproximation.lowDigitSum sc 7) := by
  refine ⟨5, 2, fun C c hCLarge hcBound => ?_⟩
  intro w sc g ε Θ κ m N _ 𝓔 ϖ R i₀ hApply hFourK hε hκ hm hKappaLe hΘ hCLeTheta hThetaLeT hϖ hVarpiPos4 hRT hinj hB hLogNormBound hTAux
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hThetaPos2 : (0 : ℝ) < Θ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hNPos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hNe : (N : ℝ) ≤ Real.exp Θ := by
    calc (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log hNPos).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.mpr hLogNormBound
  have hCNonneg : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hCPowLe : (C : ℝ) ^ m ≤ Θ ^ m := pow_le_pow_left₀ hCNonneg hCLeTheta m
  have hKappaMLe : (κ : ℝ) * m ≤ Θ ^ 2 := by
    rw [sq]; exact mul_le_mul hKappaLe hm hm0 hThetaNonneg
  have hKappaMPowLe : ((κ : ℝ) * m) ^ C ≤ (Θ ^ 2) ^ C := pow_le_pow_left₀ (by positivity) hKappaMLe C
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Real.exp Θ * Θ ^ m * (Θ ^ 2) ^ C := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by
    have a : 1 ≤ Real.exp Θ := Real.one_le_exp hThetaNonneg
    have b : 1 ≤ Θ ^ m := one_le_pow₀ hOneLeTheta
    have c' : 1 ≤ (Θ ^ 2) ^ C := one_le_pow₀ (one_le_pow₀ hOneLeTheta)
    rw [hP]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Real.exp Θ * Θ ^ m * (Θ ^ 2) ^ C :=
        mul_le_mul (mul_le_mul a b zero_le_one (by linarith)) c' zero_le_one (by positivity)
  have hProductLeP : (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ P := by
    rw [hP]
    exact mul_le_mul (mul_le_mul hNe hCPowLe (by positivity) (Real.exp_pos _).le) hKappaMPowLe (by positivity)
      (by positivity)
  have hCardAux := card_le_of_injective_bounded hinj hB (by positivity)
  have hCardLe : (Fintype.card (weightedSimplex 𝓔 N) : ℝ) ≤ (3 * P) ^ (κ * (m + 1)) :=
    hCardAux.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hLogThetaLeTheta : Real.log Θ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Θ)
    linarith
  have hLogThetaNonneg : 0 ≤ Real.log Θ := Real.log_nonneg hOneLeTheta
  have heq : Real.log (3 * P) = Real.log 3 + Θ + m * Real.log Θ + C * (2 * Real.log Θ) := by
    rw [hP, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_exp, Real.log_pow, Real.log_pow,
      Real.log_pow]
    · push_cast
      ring
    all_goals positivity
  have hLogThreePLe : Real.log (3 * P) ≤ 4 * Θ ^ 2 := by
    rw [heq]
    have hLogThreeLeTwo : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have h1 : (m : ℝ) * Real.log Θ ≤ Θ * Θ := mul_le_mul hm hLogThetaLeTheta hLogThetaNonneg hThetaNonneg
    have h2 : (C : ℝ) * (2 * Real.log Θ) ≤ Θ * (2 * Θ) := mul_le_mul hCLeTheta (by linarith) (by linarith) hThetaNonneg
    have h3 : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ hThetaNonneg
    linarith
  have hcard : Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ Θ ^ C := by
    rcases Nat.eq_zero_or_pos (Fintype.card (weightedSimplex 𝓔 N)) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    · have hCardPos : (0 : ℝ) < Fintype.card (weightedSimplex 𝓔 N) := by exact_mod_cast hpos
      have h1 := Real.log_le_log hCardPos hCardLe
      rw [Real.log_pow] at h1
      have hk : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
        push_cast
        have hm1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
        have := mul_le_mul hKappaLe hm1 (by positivity) hThetaNonneg
        linarith
      have hLogThreePNonneg : 0 ≤ Real.log (3 * P) := Real.log_nonneg (by linarith)
      have h2 : ((κ * (m + 1) : ℕ) : ℝ) * Real.log (3 * P)       ≤ 8 * Θ ^ 4 := by
        calc ((κ * (m + 1) : ℕ) : ℝ) * Real.log (3 * P) ≤ 2      * Θ ^ 2 * (4 * Θ ^ 2) :=
              mul_le_mul hk hLogThreePLe hLogThreePNonneg (by positivity)
          _ = 8 * Θ ^ 4 := by ring
      have h5 : Θ ^ 5 ≤ Θ ^ C := pow_le_pow_right₀ hOneLeTheta hCLarge
      have hEightThetaLe : 8 * Θ ^ 4 ≤ Θ ^ 5 := by
        have e : Θ ^ 5 = Θ * Θ ^ 4 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (by linarith) (by       positivity)
      linarith
  have hz : ∀ i : Fin 3, TransferCertificate.AsympMonotone (StructuralData.smul (nodeWeight (nodeChoices i)) (filterFamily (w := w) m (nodeChoices i) (gridLiftInt 𝓔 N)))
      (Θ ^ C) (8 * m) 0 := by
    intro i
    have h := TransferCertificate.asympMonotone_smul3 (nodeWeight (nodeChoices i))
      (FilterFamilyAsymptotics.filterFamily_asymp_monotone (w := w) (nodeChoices i) (gridLiftInt 𝓔 N) hcard)
    refine TransferCertificate.asympMonotone_mono h ?_ (by simp)
    have := mul_le_mul_of_nonneg_right (node_weight_le_four2 (nodeChoices i)) (by positivity : (0 : ℝ) ≤ 2 * m)
    linarith
  have hGProp := g.betaPos
  have hVarpiPos : (0 : ℝ) < ϖ := by
    rw [hϖ]
    have := Real.exp_pos (i₀ * g.η)
    positivity
  have hVarpiPosNat : 0 < ϖ := by exact_mod_cast hVarpiPos
  have hTransfer := TransferCertificate.asympMonotone_saturated three_injective sign_point_admissible (by norm_num : 0 < 3) hVarpiPosNat R hz
  have hΛ : ((3 : ℝ≥0) : ℝ) * (8 * m) ≤ 100 * m := by
    push_cast
    linarith
  have hT : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta hcBound).trans hThetaLeT
  have hTLarge : (10000 : ℝ) ≤ sc.T := by
    have : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hΘ 2
    norm_num at this
    linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := by
    unfold ZeroEstimates.ScaleConditions2 ZeroEstimates.GridParameters at hApply
    exact hApply.2.2.2.1
  have he : ((3 : ℝ≥0) : ℝ) * (0 + 2 / (ϖ : ℝ)) ≤ PrimePowerApproximation.lowDigitSum sc 7 := by
    have hInvTLe : sc.T⁻¹ ≤ PrimePowerApproximation.lowDigitSum sc 7 := by
      unfold PrimePowerApproximation.lowDigitSum
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have hTSqLePow : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT hcBound
    have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.etaPos; positivity)
    have hVarpiLower : 2 / 5 * sc.T ^ 2 ≤ (ϖ : ℝ) := by
      rw [hϖ]
      have h1 : sc.T ^ 2 ≤ g.β := hTSqLePow.trans hβ
      have h2 := mul_le_mul_of_nonneg_left he1 hGProp.le
      linarith
    have hinv : sc.T⁻¹ * sc.T ^ 2 = sc.T := by field_simp
    have h3 := mul_le_mul_of_nonneg_left hVarpiLower (inv_nonneg.mpr hTPos.le)
    have h4 : 2 / (ϖ : ℝ) ≤ 1 / 3 * sc.T⁻¹ := by
      rw [div_le_iff₀ hVarpiPos]
      linarith
    push_cast
    linarith
  exact TransferCertificate.asympMonotone_mono (TransferCertificate.asympMonotone_zeroSet _ (TransferCertificate.asympMonotone_smul3 3 hTransfer)) hΛ he

end ZetaTheory.BlockIndex3.Supply
