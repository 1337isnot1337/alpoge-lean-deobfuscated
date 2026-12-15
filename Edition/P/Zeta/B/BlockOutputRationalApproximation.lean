/- Reading edition
Assuming band approximants exist, shows the block output of nondegenerate inputs lies
within x^(−12) of a rational point with height bound Z² and controlled denominator.
-/

module

public import P.Zeta.S.SeedAndBlockOutputSplit
public import P.Zeta.B.BlockComponentProperty
public import P.Zeta.J.JointCoordinateNormAndSizeBounds
public import P.ZeroEstimates.W.WeightedBoxSumsOfApproximants

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace OutputSplit

theorem exists_rat_near_blockOutput (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
    ∃ z : Support2.w.W.M.F, Support2.w.IsRat z (R.Z ^ 2) (Support2.I * Support2.h / 4) ∧ dist z (blockOutput2 R X) ≤ Support2.x ^ (-12 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := BlockComponents.block_component_property_of_nondegenerate hH β₀ A a K₀ Q cH
  refine ⟨c₁, fun bound5 hParameter windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ bound5 hParameter windowProfileFamily2 upperExponent c B
  refine ⟨max x₁ (max 1 (40 * (2 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| + 5))),
    fun Support2 R hx X blockPoints hXAux => ?_⟩
  haveI := Support2.qNeZero
  have hcol := hx₁ Support2 R (le_trans (le_max_left _ _) hx) X blockPoints hXAux
  have hx1 : (1 : ℝ) ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxK : 40 * (2 * |(a + 12) * (cH : ℝ) + 10 * (a + 8)| + 5) ≤ Support2.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have ha := R.ha0_2
  have hExponentNonneg : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by positivity
  rw [abs_of_nonneg hExponentNonneg] at hxK
  set k : ℝ := (a + 12) * (cH : ℝ) + 10 * (a + 8) with hk
  set K : ℝ := 2 * k + 5 with hK
  have hK0 : 0 < K := by positivity
  have hx0 : 0 < Support2.x := by linarith
  have hpc : (R.componentInterval : ℝ) ≤ 2 * k * Support2.x + 4 := R.component_interval_le hExponentNonneg hx1 R.hLogQBound5
  have hI1 : (1 : ℝ) ≤ Support2.I := by exact_mod_cast R.I_pos
  have hOneLeXPowA : (1 : ℝ) ≤ Support2.x ^ a := Real.one_le_rpow hx1 ha
  have hxa : Support2.x ^ (a + 1) = Support2.x ^ a * Support2.x := Real.rpow_add_one hx0.ne' a
  have hN : ((Support2.I * R.componentInterval + 1 : ℕ) : ℝ) ≤ K * Support2.x ^ (a + 1) := by
    push_cast
    rw [hxa]
    have hp : (R.componentInterval : ℝ) ≤ (2 * k + 4) * Support2.x := by nlinarith
    have h1 := mul_le_mul Support2.index_le_pow hp (Nat.cast_nonneg _) (by positivity)
    have h2 : 1 ≤ Support2.x ^ a * Support2.x := one_le_mul_of_one_le_of_one_le hOneLeXPowA hx1
    nlinarith [h1, h2]
  have hN1 : (1 : ℝ) ≤ ((Support2.I * R.componentInterval + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
  have hR1 : (1 : ℝ) ≤ Support2.x ^ ((a + 12) * (cH + 1)) := Real.one_le_rpow hx1 (by positivity)
  have hXPowLeZ : Support2.x ^ (4 * (a + 30) + k) ≤ R.Z := by
    have hXPowKLeQZero : Support2.x ^ k ≤ (R.q₀ : ℝ) := R.hqZeroLower
    have hOneLeQZero : (1 : ℝ) ≤ R.q₀ := le_trans (Real.one_le_rpow hx1 hExponentNonneg) hXPowKLeQZero
    have hg : 10 * Fintype.card (L ≃ₐ[ℚ] L) ≠ 0 := by positivity
    have hQZeroLePow : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ hOneLeQZero hg
    calc Support2.x ^ (4 * (a + 30) + k) = Support2.x ^ (4 * (a + 30)) * Support2.x ^ k := Real.rpow_add hx0 _ _
      _ ≤ Support2.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := by
          gcongr
          exact hXPowKLeQZero.trans hQZeroLePow
      _ = (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * Support2.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ R.Z := R.hZLower
  have hS : ((Support2.I * R.componentInterval + 1 : ℕ) : ℝ) * (Support2.x ^ ((a + 12) * (cH + 1)) + 2) ≤
      3 * K * Support2.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by
    rw [Real.rpow_add hx0]
    have h3 : Support2.x ^ ((a + 12) * (cH + 1)) + 2 ≤ 3 * Support2.x ^ ((a + 12) * (cH + 1)) := by linarith
    calc ((Support2.I * R.componentInterval + 1 : ℕ) : ℝ) * (Support2.x ^ ((a + 12) * (cH + 1)) + 2)
        ≤ (K * Support2.x ^ (a + 1)) * (3 * Support2.x ^ ((a + 12) * (cH + 1))) :=
          mul_le_mul hN h3 (by positivity) (by positivity)
      _ = 3 * K * (Support2.x ^ ((a + 12) * (cH + 1)) * Support2.x ^ (a + 1)) := by ring
  have hExponentLe : (a + 12) * (cH + 1) + (a + 1) + 1 ≤ 4 * (a + 30) + k := by
    rw [hk]
    nlinarith
  have hTwiceProductLeZ : 2 * (((Support2.I * R.componentInterval + 1 : ℕ) : ℝ) * (Support2.x ^ ((a + 12) * (cH + 1)) + 2)) ≤ R.Z := by
    calc 2 * (((Support2.I * R.componentInterval + 1 : ℕ) : ℝ) * (Support2.x ^ ((a + 12) * (cH + 1)) + 2))
        ≤ 6 * K * Support2.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by linarith
      _ ≤ Support2.x * Support2.x ^ ((a + 12) * (cH + 1) + (a + 1)) := by
          gcongr
          linarith
      _ = Support2.x ^ ((a + 12) * (cH + 1) + (a + 1) + 1) := by
          rw [Real.rpow_add_one hx0.ne']
          ring
      _ ≤ Support2.x ^ (4 * (a + 30) + k) := Real.rpow_le_rpow_of_exponent_le hx1 hExponentLe
      _ ≤ R.Z := hXPowLeZ
  have hHundredLeZ : (100 : ℝ) ≤ R.Z := R.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ R.Z := by linarith
  set N' : ℝ := ((Support2.I * R.componentInterval + 1 : ℕ) : ℝ) with hN'
  set R₁ : ℝ := Support2.x ^ ((a + 12) * (cH + 1)) with hR₁
  set S : ℝ := N' * (R₁ + 2) with hSEq3
  set B₁ : ℝ := Support2.h * Support2.x ^ (-(10 * a + 70)) with hB₁
  set e₀ : ℝ := Support2.x ^ (-(2 * a + 20)) with he₀
  have hZPowLeHeight : R.Z ^ 100 ≤ Support2.h :=
    le_trans (pow_le_pow_right₀ hOneLeZ (by omega : 100 ≤ 10 * (windowProfileFamily2 + upperExponent) + 100)) R.hZPowLeH
  have hHNonneg : 0 ≤ Support2.h := le_trans (pow_nonneg (by linarith) _) hZPowLeHeight
  have hSixteenZFourthLeH : 16 * R.Z ^ 4 ≤ Support2.h := by
    have hSixteenLeZPow : (16 : ℝ) ≤ R.Z ^ 96 := le_trans (by linarith) (le_self_pow₀ hOneLeZ (by norm_num))
    have : 16 * R.Z ^ 4 ≤ R.Z ^ 100 := by
      calc 16 * R.Z ^ 4 ≤ R.Z ^ 96 * R.Z ^ 4 := mul_le_mul_of_nonneg_right hSixteenLeZPow (by positivity)
        _ = R.Z ^ 100 := by ring
    linarith
  have hNPrimeNonneg : 0 ≤ N' := by linarith
  have hS0 : 0 < S := by positivity
  have hNPrimeLeS : N' ≤ S := le_mul_of_one_le_right hNPrimeNonneg (by linarith)
  have hSLeZ : S ≤ R.Z := by linarith
  have hOneLeScale : (1 : ℝ) ≤ Support2.w.supportedSet := le_trans (by norm_num) Support2.w.growthBound4.hundred
  have hScaleLeZ : Support2.w.supportedSet ≤ R.Z := le_trans (le_self_pow₀ hOneLeScale (by norm_num)) R.scale_le_S
  have hxe : Support2.x ^ (2 * a + 20) ≤ R.Z :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) hXPowLeZ
  have hLogRatioLeTwoZ : Real.log (2 * S / e₀) ≤ 2 * R.Z := by
    have hRatioEqMulPow : 2 * S / e₀ = 2 * S * Support2.x ^ (2 * a + 20) := by
      rw [he₀, Real.rpow_neg hx0.le, div_inv_eq_mul]
    rw [hRatioEqMulPow]
    have hpos : 0 < 2 * S * Support2.x ^ (2 * a + 20) := by positivity
    calc Real.log (2 * S * Support2.x ^ (2 * a + 20)) ≤ Real.log (R.Z * R.Z) :=
          Real.log_le_log hpos (mul_le_mul hTwiceProductLeZ hxe (by positivity) (by linarith))
      _ = Real.log R.Z + Real.log R.Z := Real.log_mul (by positivity) (by positivity)
      _ ≤ 2 * R.Z := by
          have := Real.log_le_sub_one_of_pos (show 0 < R.Z by linarith)
          linarith
  have hLogProductLeTwoZFourth : Support2.w.supportedSet * N' * S * Real.log (2 * S / e₀) ≤ 2 * R.Z ^ 4 := by
    have hProductNonneg3 : 0 ≤ Support2.w.supportedSet * N' * S := mul_nonneg (mul_nonneg (by linarith) hNPrimeNonneg) hS0.le
    have hProductLeZCube : Support2.w.supportedSet * N' * S ≤ R.Z * R.Z * R.Z :=
      mul_le_mul (mul_le_mul hScaleLeZ (hNPrimeLeS.trans hSLeZ) hNPrimeNonneg (by linarith)) hSLeZ hS0.le (by positivity)
    calc Support2.w.supportedSet * N' * S * Real.log (2 * S / e₀) ≤ Support2.w.supportedSet * N' * S * (2 * R.Z) :=
          mul_le_mul_of_nonneg_left hLogRatioLeTwoZ hProductNonneg3
      _ ≤ R.Z * R.Z * R.Z * (2 * R.Z) := mul_le_mul_of_nonneg_right hProductLeZCube (by linarith)
      _ = 2 * R.Z ^ 4 := by ring
  have hNB : N' * B₁ ≤ Support2.h / 8 := by
    have hxm : Support2.x ^ (a + 1) * Support2.x ^ (-(10 * a + 70)) ≤ Support2.x⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hKx : K * Support2.x⁻¹ ≤ 1 / 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hx0]
      linarith
    calc N' * B₁ ≤ (K * Support2.x ^ (a + 1)) * (Support2.h * Support2.x ^ (-(10 * a + 70))) :=
          mul_le_mul_of_nonneg_right hN (mul_nonneg hHNonneg (Real.rpow_nonneg hx0.le _))
      _ = Support2.h * (K * (Support2.x ^ (a + 1) * Support2.x ^ (-(10 * a + 70)))) := by ring
      _ ≤ Support2.h * (K * Support2.x⁻¹) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxm hK0.le) hHNonneg
      _ ≤ Support2.h * (1 / 8) := mul_le_mul_of_nonneg_left hKx hHNonneg
      _ = Support2.h / 8 := by ring
  have hH : N' * B₁ + Support2.w.supportedSet * N' * S * Real.log (2 * S / e₀) ≤ Support2.I * Support2.h / 4 := by
    have : Support2.h / 4 ≤ Support2.I * Support2.h / 4 := by nlinarith
    linarith
  have he0 : 0 < e₀ := Real.rpow_pos_of_pos hx0 _
  have hEZeroLeOne : e₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hTwentyNELeNegPow : 20 * N' * e₀ ≤ Support2.x ^ (-12 : ℝ) := by
    have hXPowProductLe : Support2.x ^ (a + 1) * Support2.x ^ (-(2 * a + 20)) ≤ Support2.x ^ (-12 : ℝ) * Support2.x⁻¹ := by
      rw [← Real.rpow_add hx0, ← Real.rpow_neg_one, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hTwentyKInvXLeOne : 20 * K * Support2.x⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hx0]
      linarith
    have hx12 : 0 ≤ Support2.x ^ (-12 : ℝ) := Real.rpow_nonneg hx0.le _
    calc 20 * N' * e₀ ≤ 20 * (K * Support2.x ^ (a + 1)) * Support2.x ^ (-(2 * a + 20)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num)) he0.le
      _ = 20 * K * (Support2.x ^ (a + 1) * Support2.x ^ (-(2 * a + 20))) := by ring
      _ ≤ 20 * K * (Support2.x ^ (-12 : ℝ) * Support2.x⁻¹) := mul_le_mul_of_nonneg_left hXPowProductLe (by positivity)
      _ = Support2.x ^ (-12 : ℝ) * (20 * K * Support2.x⁻¹) := by ring
      _ ≤ Support2.x ^ (-12 : ℝ) * 1 := mul_le_mul_of_nonneg_left hTwentyKInvXLeOne hx12
      _ = Support2.x ^ (-12 : ℝ) := mul_one _
  have hExistsScale : ∀ V : ℝ, ∃ e₁ : ℝ, 0 < e₁ ∧ V / e₁ ^ 3 ≤ Support2.sc.ω.Λ := by
    intro V
    have hΛ := Support2.sc.ω.lambda_pos2
    refine ⟨max 1 (|V| / Support2.sc.ω.Λ), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
    have he1 : (1 : ℝ) ≤ max 1 (|V| / Support2.sc.ω.Λ) := le_max_left _ _
    have hMaxLeCube : max 1 (|V| / Support2.sc.ω.Λ) ≤ max 1 (|V| / Support2.sc.ω.Λ) ^ 3 := le_self_pow₀ he1 (by norm_num)
    have hAbsVLeLambdaMax : |V| ≤ Support2.sc.ω.Λ * max 1 (|V| / Support2.sc.ω.Λ) := by
      have := le_max_right 1 (|V| / Support2.sc.ω.Λ)
      rw [div_le_iff₀ hΛ] at this
      linarith
    rw [div_le_iff₀ (pow_pos (by linarith) 3)]
    have := mul_le_mul_of_nonneg_left hMaxLeCube hΛ.le
    linarith [le_abs_self V]
  obtain ⟨e₁, he₁, hΛ⟩ := hExistsScale ((Fintype.card Support2.w.D : ℝ) *
    (8 * S * N' ^ 3 * (N' * B₁ + Support2.w.supportedSet * N' * S * Real.log (2 * S / e₀))))
  obtain ⟨⟨z, hz, hZAux⟩, -⟩ := Support2.w.weighted_box_sum_path_approx (Finset.univ : Finset (Fin Support2.I × Fin R.componentInterval))
    (N := Support2.I * R.componentInterval + 1) (by simp) (Nat.le_add_left 1 _)
    (fun bi => R.ℛ.evalOrZero (indicatorProfile2 Support2.a₀ (R.S (.inr bi))) Support2.q (X (.inr bi))) (fun _ => 1) Support2.sc.ω
    Support2.hSieve2.hActive2.2.1 (R₀ := R₁) (B₀ := B₁) (e₀ := e₀) (e₁ := e₁) (S := S)
    (fun i _ => (hcol i).1) (fun i _ => (hcol i).2) (fun _ _ => le_rfl) hR1
    (mul_nonneg hHNonneg (Real.rpow_nonneg hx0.le _)) he0 hEZeroLeOne he₁ hSEq3 hΛ
  refine ⟨z, ⟨hz.fin, hz.mean, hz.range.mono (hTwiceProductLeZ.trans (le_self_pow₀ hOneLeZ (by norm_num))), hz.ht.trans hH⟩, ?_⟩
  have hy : blockOutput2 R X = coneSum Finset.univ fun bi : Fin Support2.I × Fin R.componentInterval =>
      (1 : ℝ≥0) • R.ℛ.evalOrZero (indicatorProfile2 Support2.a₀ (R.S (.inr bi))) Support2.q (X (.inr bi)) := by
    simp only [one_smul]
    rfl
  rw [hy]
  exact hZAux.trans hTwentyNELeNegPow

end OutputSplit

end ZetaTheory

end
