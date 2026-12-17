/- Reading edition
Constructs plane curve packaging data with constant 100 * (N + 1) ^ 6. The
second goal is a disjunction. Either the projective coordinate ratio height
bound holds directly, or an affine solution case holds. Warning: the section
name `EffectiveMixedShimuraModelForm` contains only height lemmas over a
number field. No Shimura or model form content appears.
-/

import P.ExplicitBounds.P.PackagingStatementDefinitions
import P.ExplicitBounds.N.NonvanishingSmallIntegerPoint
import P.ExplicitBounds.C.ChartHomogeneityBookkeeping
import P.ExplicitBounds.C.ChartAbsoluteIrreducibility
import P.ExplicitBounds.S.SmallCommonDivisorShift
import P.ExplicitBounds.M.MaskedPushforwardHeightBound
import P.ExplicitBounds.P.PointRatioHeightBound
import P.ExplicitBounds.H.HeightBoundsForShiftedBinaryForms

noncomputable section
namespace ArithBounds.EffectiveMordell2
open ArithmeticCore
open D

section EffectiveMixedShimuraModelForm
variable {F : Type} [Field F] [NumberField F]

private theorem ht_nonneg (x : F) : 0 ≤ StatementData.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem ht_one : StatementData.ht (1 : F) = 0 := by
  rw [StatementData.ht, Height.logHeight₁_one, zero_div]

private theorem ht_nat_cast_le (n : ℕ) : StatementData.ht (n : F) ≤ n := by
  have h := Curves2.height_add_nat_le (0 : F) n
  have h0 : StatementData.ht (0 : F) = 0 := by rw [StatementData.ht, Height.logHeight₁_zero, zero_div]
  rw [zero_add, h0, zero_add] at h
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem source_height_const_le {σ : Type} (c : F) : multivariateCoeffHeightSum (MvPolynomial.C c : MvPolynomial σ F) ≤
    StatementData.ht c := by
  classical
  unfold multivariateCoeffHeightSum
  by_cases hc : c = 0
  · subst hc
    simp [ht_nonneg]
  · simp [MvPolynomial.support_C, hc]

private theorem source_height_nonneg {σ : Type} (P : MvPolynomial σ F) : 0 ≤ multivariateCoeffHeightSum P :=
  Finset.sum_nonneg fun _ _ => ht_nonneg _

end EffectiveMixedShimuraModelForm

theorem smooth_plane_reduction : planeCurvePackaging (fun N => 100 * (N + 1) ^ 6) := by
  intro N F _ _ hN G hS
  have hGNeZero : G ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := hS.2 (fun _ => 1) fun h => one_ne_zero (congrFun h 0)
    simp at hi
  obtain ⟨u, v, hu, hv, hc⟩ := PlaneCurveChart.exists_nat_eval_one_middle_ne_zero hS.1 hGNeZero
  obtain ⟨j, hj, hR⟩ := PlaneCurveChart.exists_shift_common_divisor_small hN hS hc
  have hH := PlaneCurveChart.masked_pushforward_height_le (F := F) hS.1 hu hv
  have hA := source_height_nonneg G
  set A := multivariateCoeffHeightSum G with hADef
  set Q : ℝ := ((N : ℝ) + 1) ^ 6 with hQDef
  have hOneLeQ : (1 : ℝ) ≤ Q := one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hSquareLeQ : ((N : ℝ) + 1) ^ 2 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have hCubeLeQ : ((N : ℝ) + 1) ^ 3 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have hQANonneg : 0 ≤ Q * A := mul_nonneg (by linarith) hA
  refine ⟨PlaneCurveChart.normalizedShear G u v, 1, j, MvPolynomial.C ((j : F) ^ 2),
    ⟨le_rfl, by omega, PlaneCurveChart.masked_pushforward_coord_dual hS.1 hc, MvPolynomial.isHomogeneous_C _ _,
      PlaneCurveChart.masked_pushforward_abs_irreducible hS hc, hR⟩, ?_, ?_⟩
  · have hj1 : (j : ℝ) ≤ 2 * Q := by
      have : j ≤ 2 * (N + 1) ^ 6 :=
        hj.trans (Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left (Nat.le_succ N) 3).trans
          (Nat.pow_le_pow_right (Nat.succ_pos N) (by norm_num))))
      rw [hQDef]
      exact_mod_cast this
    have hj2 : ((j ^ 2 : ℕ) : ℝ) ≤ 4 * Q := by
      have : j ^ 2 ≤ 4 * (N + 1) ^ 6 := by
        calc j ^ 2 ≤ (2 * N ^ 3) ^ 2 := Nat.pow_le_pow_left hj 2
          _ = 4 * N ^ 6 := by ring
          _ ≤ 4 * (N + 1) ^ 6 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_succ N) 6)
      rw [hQDef]
      exact_mod_cast this
    have h3 := ht_nat_cast_le (F := F) j
    have h4 : multivariateCoeffHeightSum (MvPolynomial.C ((j : F) ^ 2) : BinaryPolynomial F) ≤ ((j ^ 2 : ℕ) : ℝ) := by
      refine (source_height_const_le _).trans ?_
      have := ht_nat_cast_le (F := F) (j ^ 2)
      rwa [Nat.cast_pow] at this
    rw [ht_one]
    push_cast
    nlinarith
  · intro P _ hPG i k hi
    push_cast
    rcases PlaneCurveChart.point_ratio_height_le hS.1 hu hv hc hPG hi with h | ⟨s, t, hst, h⟩
    · left
      nlinarith
    · right
      refine ⟨s, t, hst, ?_⟩
      have hT := ht_nonneg t
      have h5 : 3 * ((N : ℝ) + 1) ^ 3 * (1 + StatementData.ht t) ≤ 3 * Q * (1 + StatementData.ht t) := by
        gcongr
      have hQHeightNonneg : 0 ≤ Q * StatementData.ht t := mul_nonneg (by linarith) hT
      nlinarith

end ArithBounds.EffectiveMordell2
