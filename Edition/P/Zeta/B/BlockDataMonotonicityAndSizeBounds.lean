/- Reading edition
Relaxes approximation parameters, counts tail indices, bounds total weights, and derives
scale and ninth-level error estimates from the stated hypotheses.
-/

module
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.W.WeightSplittingAndTaperedBlocks

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

variable {w : ZeroEstimates.Setup2}

theorem relax_paired_bounds_preserving_y {sc : InfiniteDepthScaling} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    {a b : σ → WeightSystem} {θ c : ℝ≥0} {D R o ν e lo U δ δ₁ Condition const2 em : ℝ}
    (S : ProfileComparisonData w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ Condition const2 em) {D' R' o' ν' e' U' δ' spread lam2 em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (he : e ≤ e') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hδ₁ : δ₁ ≤ spread) (hΛ : const2 ≤ lam2) (hem : em ≤ em') :
    ∃ S' : ProfileComparisonData w sc h η σ q q₁ a b θ c D' R' o' ν' e' lo U' δ' spread Condition lam2 em', S'.y = S.y := by
  obtain ⟨ζ, hζ, hZetaSpec⟩ := S.controlled_approx_of_same_point
  refine ⟨{ y := S.y
            rat := TransferCertificate.pathApprox_mono S.rat hR hD ho
            norm_le_of_boundedBy := S.norm_le_of_boundedBy.trans hν
            controlled_approx_of_same_point := ⟨ζ, hζ, fun X hX => (hZetaSpec X hX).trans
              (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))⟩
            abv := WeightedStepFiberCompatibility.dominance_mono_upper_error hU hδ S.abv
            upper := fun ζ₁ hζ₁ => TransferCertificate.le_mono_error2 (S.upper ζ₁ hζ₁)
              (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
            mod := TransferCertificate.asympMonotone_mono S.mod hΛ hem }, rfl⟩

theorem nonempty_of_relaxed_profile_bounds {sc : InfiniteDepthScaling} {h η : ℝ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀] {g : σ₀ → ℤ → ℕ} {q : ℕ}
    [NeZero q] {D R o ε lo U δ : ℝ} (S : BandExpansionData w sc h η σ₀ g q D R o ε lo U δ) {D' R' o' ε' U' δ' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hε : ε ≤ ε') (hU : U' ≤ U) (hδ : δ ≤ δ') :
    Nonempty (BandExpansionData w sc h η σ₀ g q D' R' o' ε' lo U' δ') := by
  obtain ⟨s', hs'⟩ := WeightedStepFiberCompatibility.HasLocalProductExpansion.mono hD hR ho hε S.st
  exact ⟨{ st := s', abv := by rw [hs']; exact WeightedStepFiberCompatibility.dominance_mono_upper_error hU hδ S.abv }⟩

theorem scale_bounds_of_larger_theta {c c' : ℕ} {Θ targetType : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} {M M' : ℕ} (S : BandScaleBounds c Θ sc h η M)
    (hc : c' ≤ c) (hΘ : Θ ≤ targetType) (hThetaAuxPowLeT : targetType ^ c' ≤ sc.T) (hM : (M' : ℝ) ≤ targetType) : BandScaleBounds c' targetType sc h η M' := by
  exact ⟨S.ge.trans hΘ, hThetaAuxPowLeT, hM, S.eta.trans hΘ, S.hSymm.trans hΘ, S.hT.trans hΘ, S.hEtaPos7, S.scaleEta_pos_le_one,
    S.hNBound5⟩

theorem card_tail_index (m r : ℕ) (Λ : Type) [Fintype Λ] (hr : r < m) :
    Fintype.card (Setup3 m r Λ) = Fintype.card Λ * (r + 1) := by
  have e : Setup3 m r Λ ≃ Λ × Fin (r + 1) :=
    { toFun := fun α => (α.1.1, ⟨(α.1.2 : ℕ) + r - m, by have := α.1.2.isLt; omega⟩)
      invFun := fun β => ⟨(β.1, ⟨(β.2 : ℕ) + m - r, by have := β.2.isLt; omega⟩), by
        have := β.2.isLt
        show m ≤ (β.2 : ℕ) + m - r + r
        omega⟩
      left_inv := fun α => by
        obtain ⟨⟨l, s⟩, hs⟩ := α
        have hs' : m ≤ (s : ℕ) + r := hs
        have := s.isLt
        exact Subtype.ext (Prod.ext rfl (Fin.ext (by simp only [Fin.val_mk]; omega)))
      right_inv := fun β => by
        obtain ⟨l, t⟩ := β
        have := t.isLt
        exact Prod.ext rfl (Fin.ext (by simp only [Fin.val_mk]; omega)) }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

theorem sum_wt_le_card_mul {σ : Type} [Fintype σ] (a : σ → WeightSystem) (ha : ∀ α j k, a α j k ≤ 1) {η : ℝ} (hη : 0 < η)
    (hEtaLe : η ≤ 1 / 10000) (m : ℕ) : ∑ α, WeightSystem.wt (a α) η m 0 (topScaleIndex η) ≤ Fintype.card σ * m := by
  have hw : (topScaleIndex η : ℝ) ≤ Real.log 1.8 / η + 1 := by
    unfold topScaleIndex
    exact (Int.ceil_lt_add_one _).le
  have h2 : (topScaleIndex η : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hw hη.le
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η * (1 - η) ≤ 1 := by
    have h5 := Real.add_one_le_exp (-η)
    have h4 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h5 (Real.exp_pos η).le]
  have hExpLeTwo : Real.exp (topScaleIndex η * η) ≤ 2 := by
    calc Real.exp (topScaleIndex η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h2
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 2 := by nlinarith [mul_nonneg (Real.exp_pos η).le (by linarith : (0 : ℝ) ≤ 1 - η - 9 / 10)]
  have hnn : (0 : ℤ) ≤ topScaleIndex η := by
    unfold topScaleIndex
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have hWeightLeM : ∀ α, WeightSystem.wt (a α) η m 0 (topScaleIndex η) ≤ m := fun α => by
    have h := wt_le_mul_exp_sub_one (a α) (ha α) hη.le m hnn
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  calc ∑ α, WeightSystem.wt (a α) η m 0 (topScaleIndex η) ≤ ∑ _α : σ, (m : ℝ) := Finset.sum_le_sum fun α _ => hWeightLeM α
    _ = Fintype.card σ * m := by simp [Finset.sum_const, nsmul_eq_mul]

theorem one_le_y3 {ce c : ℕ} {B x : ℝ} {sc : InfiniteDepthScaling} {h : ℝ} (hs : ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h) : 1 ≤ sc.Y := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hHLe2 : 1 ≤ h := (one_le_pow₀ hOneLeT5).trans hs.hPowLeH
  have hHTLower : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hHLe2 hOneLeT5
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.weightSum3
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have hLoLeY2 : sc.lo ≤ sc.Y := le_trans (sc.bounded2 P hP).1 (sc.bounded2 P hP).2
  exact ((one_le_pow₀ hHTLower).trans hs.lamLower).trans hLoLeY2

theorem scaling_and_theta_bounds {ce c : ℕ} {B x Θ : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} {M : ℕ} (hs : ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h)
    (hS : BandScaleBounds c Θ sc h η M) (hc : 1 ≤ c) :
    100 ≤ sc.T ∧ sc.T ≤ h ∧ Real.exp 1 ≤ sc.Y ∧ (sc.n : ℝ) ≤ Θ ∧ Real.log sc.T ≤ Θ := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hTLeH : sc.T ≤ h := (le_self_pow₀ hOneLeT5 hc0).trans hs.hPowLeH
  have hHLe2 : 1 ≤ h := hOneLeT5.trans hTLeH
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hE
    have h1 := sc.ω.weightSum3
    rw [hE, Finset.sum_empty] at h1
    norm_num at h1
  have hLoLeY2 : sc.lo ≤ sc.Y := le_trans (sc.bounded2 P hP).1 (sc.bounded2 P hP).2
  have hHTLower : 100 ≤ h * sc.T := by nlinarith [sc.hundred_le_T]
  have hPowerBound15 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ (by linarith) hc0
  have hY : 100 ≤ sc.Y := by linarith [hs.lamLower]
  have he : Real.exp 1 ≤ sc.Y := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hY
  have hOneLeLogY : 1 ≤ Real.log sc.Y := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hn : (sc.n : ℝ) ≤ Θ := (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeLogY).trans hS.hSymm
  have hLogTLeTheta : Real.log sc.T ≤ Θ := (Real.log_le_log hTPos (by nlinarith)).trans hS.hT
  exact ⟨sc.hundred_le_T, hTLeH, he, hn, hLogTLeTheta⟩

theorem level_nine_error_le_theta_neg_rpow {c : ℕ} {Θ : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} {M : ℕ} (hS : BandScaleBounds c Θ sc h η M) (k : ℕ)
    (hk : 19683 * k ≤ c) : PrimePowerApproximation.lowDigitSum sc 9 ≤ Θ ^ (-(k : ℝ)) := by
  have hThetaPos : 0 < Θ := by linarith [hS.ge]
  have hOneLeTheta : 1 ≤ Θ := by linarith [hS.ge]
  have hThetaPowPos : 0 < Θ ^ c := pow_pos hThetaPos c
  unfold PrimePowerApproximation.lowDigitSum
  have hPowerBound15 : ((1 / 3 : ℝ) ^ 9) = 1 / 19683 := by norm_num
  rw [hPowerBound15]
  calc sc.T ^ (-(1 / 19683 : ℝ)) ≤ (Θ ^ c) ^ (-(1 / 19683 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hThetaPowPos hS.pow_le (by norm_num)
    _ = Θ ^ (-((c : ℝ) / 19683)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hThetaPos.le]
        congr 1
        ring
    _ ≤ Θ ^ (-(k : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hOneLeTheta
        have : (19683 * k : ℝ) ≤ c := by exact_mod_cast hk
        linarith

end ZetaTheory.DefectVanishesOn.BlockApproximation
