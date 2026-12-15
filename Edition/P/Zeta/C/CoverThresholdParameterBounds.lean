/- Reading edition
Proves positivity and monotonicity of exponential thresholds in a local sequence cover and
establishes eventual numerical bounds on cutoff, level and threshold parameters for large
x.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.N.NormalizedModelIdentities
public import P.Zeta.F.FlattenedStepFunctionBounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.ParameterBounds6

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ceil_mul_log_sq_bounds2 {x : ℝ} (hx : 3 ≤ x) :
    1 ≤ ⌈x * Real.log x ^ 2⌉₊ / 2 ∧ (⌈x * Real.log x ^ 2⌉₊ : ℝ) ≤ x ^ 4 := by
  have hx0 : 0 < x := by linarith
  have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
  have hLogGeOne : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hLogLeX : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hLogSqGeOne : 1 ≤ Real.log x ^ 2 := one_le_pow₀ hLogGeOne
  have hy : (1 : ℝ) < x * Real.log x ^ 2 := by nlinarith
  have h2 : 1 < ⌈x * Real.log x ^ 2⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hy)
  refine ⟨by omega, ?_⟩
  have hc := Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg (Real.log x)))
  have hsq : Real.log x ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hLogLeX 2
  have h3 : x * Real.log x ^ 2 ≤ x ^ 3 := by
    calc x * Real.log x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left hsq hx0.le
      _ = x ^ 3 := by ring
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ (by linarith)
  have h4 : x ^ 4 = x * x ^ 3 := by ring
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx3)]

theorem pow_four_le_rpow_four_mul_add {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ^ 4 ≤ x ^ (4 * (a + 30)) := by
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (4 : ℝ) ≤ 4 * (a + 30) by linarith)
  have e : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rwa [e] at h

theorem le_rpow_add_thirty {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ≤ x ^ (a + 30) := by
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (1 : ℝ) ≤ a + 30 by linarith)
  rwa [Real.rpow_one] at h

variable (E : ZeroDensityData2 L)

theorem threshold_pos (j : ℕ) : 0 < E.bandScale j :=
  mul_pos E.g.betaPos (Real.exp_pos _)

theorem threshold_mono2 {i j : ℕ} (h : i ≤ j) : E.bandScale i ≤ E.bandScale j := by
  unfold ZeroDensityData2.bandScale
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) E.g.betaPos.le
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hij hN) E.g.etaPos.le

theorem threshold_lt_of_mem {j : ℕ} {μ : ℝ} (h : μ ∈ E.bandSet j) : E.bandScale j < μ := by
  simp only [ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop] at h
  obtain ⟨t, ht, hμ⟩ := h
  simp only [ZeroDensityData2.gradedFamily, Finset.mem_Ico] at ht
  have hη := E.g.etaPos
  have hβ := E.g.betaPos
  obtain ⟨h1, -⟩ := hμ
  refine lt_of_le_of_lt ?_ h1
  unfold ZeroDensityData2.bandScale
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
  have hJMulNLeT : ((j : ℝ) * E.N₁) ≤ t := by exact_mod_cast ht.1
  exact mul_le_mul_of_nonneg_right hJMulNLeT hη.le

end ZetaTheory.ParameterBounds6

namespace ZetaTheory.LocalCoverAssembly

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open ZetaTheory.ParameterBounds6

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eventual_parameter_bounds :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x → ∀ p : R.supp,
      1 ≤ Support2.exponentBound / 2 ∧ (Support2.exponentBound : ℝ) ≤ (R.L' p).Z ∧ 0 < ((R.L' p).A : ℝ) ∧
      ((Support2.exponentBound / 2 : ℕ) : ℝ) * (2 * Support2.a₀) / (R.L' p).P ≤ (R.L' p).A ∧
      ∀ (k : R.ComponentIndex2) (τ : L ≃ₐ[ℚ] L) (j : ℕ), (R.L' p).flat Support2.a₀ (R.S k) τ j ≠ 0 →
        j + (R.L' p).m₁ < (R.L' p).index7 ∧ (R.L' p).bandScale (j + 1) ≤ 2 * Support2.a₀ := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun bound5 scale windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ bound5 scale windowProfileFamily2 upperExponent c B
  refine ⟨max x₁ 3, fun Support2 R hx p => ?_⟩
  have hx3 : (3 : ℝ) ≤ Support2.x := le_trans (le_max_right _ _) hx
  have hF := (hx₁ Support2 R (le_trans (le_max_left _ _) hx)).1
  have hx0 : 0 < Support2.x := by linarith
  have ha := R.ha0_2
  obtain ⟨hLowerBound, hCeilUpper⟩ := ceil_mul_log_sq_bounds2 hx3
  have hqLeXPowFour : (Support2.exponentBound : ℝ) ≤ Support2.x ^ 4 := hCeilUpper
  have hOneLeQ : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.one_lt.le
  have hcard : 3 ≤ 10 * Fintype.card (L ≃ₐ[ℚ] L) := by
    have := Fintype.card_pos_iff.2 ⟨(1 : L ≃ₐ[ℚ] L)⟩
    omega
  have hq3 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ hOneLeQ hcard
  have hFromX := pow_four_le_rpow_four_mul_add (by linarith : (1 : ℝ) ≤ Support2.x) ha
  have hQ0CubeGeOne : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ hOneLeQ
  have hXPowShiftNonneg : 0 ≤ Support2.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have hCeilMulQZeroCubeLeZ : (Support2.exponentBound : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    calc (Support2.exponentBound : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ Support2.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (hqLeXPowFour.trans hFromX) (by positivity)
      _ = (R.q₀ : ℝ) ^ 3 * Support2.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * Support2.x ^ (4 * (a + 30)) :=
          mul_le_mul_of_nonneg_right hq3 hXPowShiftNonneg
      _ ≤ R.Z := R.hZLower
  have hqLeZ : (Support2.exponentBound : ℝ) ≤ R.Z := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) Support2.exponentBound) (sub_nonneg.2 hQ0CubeGeOne)]
  have hZPos : 0 < R.Z := by linarith [R.hundred_le]
  have hh : 0 < Support2.h := lt_of_lt_of_le (pow_pos hZPos _) R.hZPowLeH
  have haZeroEq : Support2.a₀ = Support2.h * Support2.x := rfl
  have ha₀ : 0 < Support2.a₀ := by rw [haZeroEq]; exact mul_pos hh hx0
  have hQ0CubePos : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := pow_pos (by linarith) 3
  have hBetaPos : 0 < R.β := by rw [R.β_eq]; exact div_pos (mul_pos hh hx0) hQ0CubePos
  have hZEq : (R.L' p).Z = R.Z := rfl
  have hBetaEq : (R.L' p).g.β = R.β := R.hPlanBetaEq p.1 p.2
  have hA : ((R.L' p).A : ℝ) = R.β * R.Z := by
    show (((R.L' p).g.β * (R.L' p).Z).toNNReal : ℝ) = _
    rw [hBetaEq, hZEq, Real.coe_toNNReal _ (mul_pos hBetaPos hZPos).le]
  refine ⟨hLowerBound, hqLeZ, by rw [hA]; exact mul_pos hBetaPos hZPos, ?_, ?_⟩
  · rw [hA]
    have hP : (1 : ℝ) ≤ ((R.L' p).P : ℝ) := by
      have h5 : 1 ≤ (R.L' p).P := le_trans (by norm_num) (R.L' p).primeBound
      exact_mod_cast h5
    have hd : ((Support2.exponentBound / 2 : ℕ) : ℝ) * 2 ≤ Support2.exponentBound := by exact_mod_cast Nat.div_mul_le_self Support2.exponentBound 2
    have hnum : 0 ≤ ((Support2.exponentBound / 2 : ℕ) : ℝ) * (2 * Support2.a₀) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    calc ((Support2.exponentBound / 2 : ℕ) : ℝ) * (2 * Support2.a₀) / (R.L' p).P ≤ ((Support2.exponentBound / 2 : ℕ) : ℝ) * (2 * Support2.a₀) :=
          div_le_self hnum hP
      _ ≤ Support2.exponentBound * Support2.a₀ := by nlinarith
      _ ≤ R.β * R.Z := by
          rw [R.β_eq, haZeroEq, div_mul_eq_mul_div, le_div_iff₀ hQ0CubePos]
          nlinarith [mul_le_mul_of_nonneg_left hCeilMulQZeroCubeLeZ (mul_pos hh hx0).le]
  · intro k τ j hjCond
    have hFAtShift := hF p (R.pieceBlock k)
    rcases ((R.L' p).bandSet j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
    · exact absurd (ZetaTheory.FlattenedStepBounds.flat_eq_zero_of_empty (E := R.L' p) (a₀ := Support2.a₀) (S := R.S) k τ j hj)
        hjCond
    have hFlatLe : ((R.L' p).flat Support2.a₀ (R.S k) τ j : ℝ) ≤ R.S k τ (Real.log (Support2.a₀ / μ)) :=
      ZetaTheory.FlattenedStepBounds.flat_le_eval_log_div hFAtShift ⟨k, rfl⟩ τ j hμ
    have h1 : (1 : ℝ) ≤ ((R.L' p).flat Support2.a₀ (R.S k) τ j : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hjCond
    have hS : R.S k τ (Real.log (Support2.a₀ / μ)) ≠ 0 := by
      intro h0
      rw [h0] at hFlatLe
      linarith
    have hsupp := (hFAtShift.supp ⟨k, rfl⟩ τ (Real.log (Support2.a₀ / μ)) hS).2
    have hMuGt := threshold_lt_of_mem (R.L' p) hμ
    have hμ0 : 0 < μ := lt_trans (threshold_pos (R.L' p) j) hMuGt
    have hExpNegLogEqMu : Support2.a₀ * Real.exp (-Real.log (Support2.a₀ / μ)) = μ := by
      rw [Real.exp_neg, Real.exp_log (div_pos ha₀ hμ0)]
      field_simp
    rw [hExpNegLogEqMu] at hsupp
    have hm1LeClosure : (R.L' p).m₁ ≤ (R.L' p).index7 := (R.L' p).hFiberRange
    have hjAddLt : j + (R.L' p).m₁ < (R.L' p).index7 := by
      by_contra hc
      push_neg at hc
      have := threshold_mono2 (R.L' p) (show (R.L' p).index7 - (R.L' p).m₁ ≤ j by omega)
      linarith
    refine ⟨hjAddLt, (threshold_mono2 (R.L' p) (show j + 1 ≤ (R.L' p).index7 - (R.L' p).m₁ by omega)).trans ?_⟩
    have htop : R.β * Real.exp ((((R.L' p).index7 : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) <
        Support2.a₀ := R.hPrevExpLt p.1 p.2
    have hN1EtaEq : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((R.L' p).P : ℝ) :=
      (R.L' p).clippedFloor
    have hm1 : (R.L' p).m₁ = ⌈Real.log ((R.L' p).P : ℝ) * Support2.x ^ (a + 30)⌉₊ := R.hPlanMOneEq p.1 p.2
    have hLogPLeM1 : Real.log ((R.L' p).P : ℝ) * Support2.x ^ (a + 30) ≤ (R.L' p).m₁ := by
      rw [hm1]
      exact Nat.le_ceil _
    have hLogPPos : 0 < Real.log ((R.L' p).P : ℝ) := by
      have h5 : 1 < (R.L' p).P := lt_of_lt_of_le (by norm_num) (R.L' p).primeBound
      exact Real.log_pos (by exact_mod_cast h5)
    have hc0 : 0 ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η :=
      mul_nonneg (Nat.cast_nonneg _) (R.L' p).g.etaPos.le
    have hX : 3 ≤ Support2.x ^ (a + 30) := hx3.trans (le_rpow_add_thirty (by linarith) ha)
    have hN1EtaMulEq : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (R.L' p).m₁ = Real.log ((R.L' p).P : ℝ) := by
      rw [← hN1EtaEq]
      ring
    have e1 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((R.L' p).P : ℝ) * Support2.x ^ (a + 30)) ≤
        Real.log ((R.L' p).P : ℝ) :=
      (mul_le_mul_of_nonneg_left hLogPLeM1 hc0).trans hN1EtaMulEq.le
    have hN1EtaSmall : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Support2.x ^ (a + 30) ≤ 1 := by
      by_contra hcon
      push_neg at hcon
      have h3 := mul_lt_mul_of_pos_left hcon hLogPPos
      have h4 : Real.log ((R.L' p).P : ℝ) * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η * Support2.x ^ (a + 30)) =
          ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((R.L' p).P : ℝ) * Support2.x ^ (a + 30)) := by ring
      linarith
    have hN1EtaLeLogTwo : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η ≤ Real.log 2 := by
      nlinarith [Real.log_two_gt_d9, mul_nonneg hc0 (sub_nonneg.2 hX)]
    have hExpLeTwo : Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) ≤ 2 :=
      (Real.exp_le_exp.2 hN1EtaLeLogTwo).trans (Real.exp_log (by norm_num)).le
    have hsplit : (R.L' p).bandScale ((R.L' p).index7 - (R.L' p).m₁) =
        R.β * Real.exp ((((R.L' p).index7 : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) *
          Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) := by
      have e : (((R.L' p).index7 : ℝ) - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η =
          (((R.L' p).index7 : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η +
            (R.L' p).N₁ * (R.L' p).g.η := by ring
      unfold ZeroDensityData2.bandScale
      rw [hBetaEq, Nat.cast_sub hm1LeClosure, e, Real.exp_add]
      ring
    rw [hsplit]
    calc R.β * Real.exp ((((R.L' p).index7 : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) *
          Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) ≤
          Support2.a₀ * Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) :=
          mul_le_mul_of_nonneg_right htop.le (Real.exp_pos _).le
      _ ≤ Support2.a₀ * 2 := mul_le_mul_of_nonneg_left hExpLeTwo ha₀.le
      _ = 2 * Support2.a₀ := mul_comm _ _

end ZetaTheory.LocalCoverAssembly

end
