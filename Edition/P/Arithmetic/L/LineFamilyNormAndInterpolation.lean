/- Reading edition
Establishes constant norms, vanishing first moments, and interpolation estimates for
nondegenerate line families and their pushforwards under the stated parameter bounds.
-/

import P.Arithmetic.L.LevelInductionApproximationFramework
import P.PrimeCoordinates.D.DisjointSupportAndFixedPolarOrthogonality

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private theorem positive_index_cast_injective {p : ℕ} (K : Type*) [Ring K] [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ) + 1 : ℤ) : K) := fun v w h => by
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_left_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

private theorem geodesic_dist_le_mul {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x y : X) : dist (geodesicPoint α x y) x ≤ α * dist y x := by
  have one : (1 - α).toNNReal + α.toNNReal = 1 := by
    rw [← Real.toNNReal_add (by linarith [hα.2]) hα.1, sub_add_cancel, Real.toNNReal_one]
  calc dist (geodesicPoint α x y) x
        = dist ((1 - α).toNNReal • x ⊞₂ α.toNNReal • y) ((1 - α).toNNReal • x ⊞₂ α.toNNReal • x) := by
        rw [smul_box_smul_same, one, one_smul, geodesicPoint]
    _ ≤ dist ((1 - α).toNNReal • x) ((1 - α).toNNReal • x) + dist (α.toNNReal • y) (α.toNNReal • x) :=
        dist_box_eq_of_compatible _ _ _ _
    _ = α * dist y x := by rw [dist_self, zero_add, MetricCone.dist_smul_smul, Real.coe_toNNReal _ hα.1]

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n j : ℕ} {t l η : ℝ} (T : TowerConstants2 W n l η) (hj : j < n)
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂))
include hj hE

private theorem line_norm_and_first_moment (hl : 0 ≤ lo η l) (σ : ℤ) :
    norm2 (joinedRays T j E₁ E₂ σ) = lineNorm η l j ∧ (joinedRays T j E₁ E₂ σ).mean2 = 0 := by
  have hL := LevelStepLifting.nondegenerate_line_point_pair hE σ
  have h₂ := (nondegenerate_pair_iff.1 hE).2.1
  have sq := WeightedStepFiberCompatibility.scaled_shift_norm_sq (T.up_symmetric (j + 1) hj) (T.up_symmetric j hj.le).eqv hE σ
  rw [(T.G_norm_sq_and_moments (j + 1) hj E₁ (nondegenerate_pair_iff.1 hE).1).1, (T.G_norm_sq_and_moments j hj.le E₂ h₂).1] at sq
  have hsq : norm2 (T.G (j + 1) (linearCombo E₁ E₂ σ) ⊞₂ T.G j E₂) = √((2 * j + 1) * dyadicScale η) := by
    rw [show (2 * j + 1) * dyadicScale η = ((j + 1 : ℕ) : ℝ) * dyadicScale η + j * dyadicScale η by push_cast; ring, ← sq,
      Real.sqrt_sq (normOf_nonneg _)]
  have hSlotEq : joinedRays T j E₁ E₂ σ = lowerScaleNN η l • (T.G (j + 1) (linearCombo E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [joinedRays, LevelStepLifting.component2, LevelStepLifting.levelStep_one]
  refine ⟨by rw [hSlotEq, normOf_smul, lowerScaleNN, Real.coe_toNNReal _ hl, hsq, lineNorm], ?_⟩
  rw [hSlotEq, Filtration2.degree_smul, Filtration2.degree_box, first_moment_eq_zero_of_fixed_polar ((T.up_symmetric (j + 1) hj).outputNode _ hL),
    first_moment_eq_zero_of_fixed_polar ((T.up_symmetric j hj.le).outputNode _ h₂), add_zero, mul_zero]

private theorem line_norm_estimate_of_width_params (width_params_exist : HarmonicBalance p n t η l) : lineEstimates W t η l (lineNorm η l j) (joinedRays T j E₁ E₂) := by
  have hw := LevelStepLifting.joinShiftedUnit width_params_exist.par.hEtaPos width_params_exist.par.hEtaLt (by linarith [width_params_exist.par.routing_lower_bound])
  have hLoPos : 0 < lo η l := by linarith [hw.lower_scale_ge_fifteen_sixteenths, width_params_exist.par.routing_lower_bound]
  have t1 : 1 ≤ t := by linarith [width_params_exist.hundred_le_lam]
  have hThreeLeL : (3 : ℝ) ≤ l := by
    have : t ≤ t ^ 20 := le_self_pow₀ t1 (by norm_num)
    linarith [width_params_exist.pow, width_params_exist.hundred_le_lam]
  have hThreeLeCeil : 3 ≤ ⌈l⌉₊ := by
    have : (3 : ℝ) ≤ ⌈l⌉₊ := hThreeLeL.trans (Nat.le_ceil l)
    exact_mod_cast this
  have hCeilLe : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [width_params_exist.par.lp, width_params_exist.par.routing_lower_bound])
  have hCeilPos : (0 : ℝ) < ⌈l⌉₊ := by positivity
  intro σ
  obtain ⟨hBlockLeft, hBlockRight⟩ := line_norm_and_first_moment T hj hE hLoPos.le σ
  refine ⟨hBlockLeft, hBlockRight, fun g hg => ?_⟩
  have hα : 2 * Real.exp (dyadicScale η) / ⌈l⌉₊ ≤ 1 := by
    rw [div_le_one hCeilPos]
    have : (3 : ℝ) ≤ ⌈l⌉₊ := by exact_mod_cast hThreeLeCeil
    linarith [hw.scaled_bound_le, hw.small]
  obtain ⟨norm, controlled_approx_of_same_point⟩ := T.row_interpolation_of_alpha_lower j hj ⌈l⌉₊ (fun v => ((v : ℕ) : ℤ) + 1) σ 1 E₁ E₂ hThreeLeCeil
    (positive_index_cast_injective (ZMod p) hCeilLe) hα le_rfl hE
  have h₁ : ∀ v : Fin ⌈l⌉₊, (⌈l⌉₊ * norm2 (joinedRays T j E₁ E₂ (((v : ℕ) : ℤ) + 1))) ^ 2 - norm2 g ^ 2 ≤
      2 * ⌈l⌉₊ * lo η l * (upperWindow η l - lo η l) := by
    subst hg
    exact norm
  have h₂ : dist (((⌈l⌉₊ : ℝ≥0) * lowerScaleNN η l)⁻¹ • g)
      (T.interpolated j (1 - 1 / ⌈l⌉₊) (linearCombo E₁ E₂ σ) ⊞₂ T.interpolated j (1 / ⌈l⌉₊) E₂) ≤ η * √(2 * dyadicScale η) / ⌈l⌉₊ := by
    subst hg
    exact controlled_approx_of_same_point
  refine ⟨?_, ?_⟩
  · have := h₁ ⟨0, by omega⟩
    rw [(line_norm_and_first_moment T hj hE hLoPos.le _).1] at this
    rw [scaleGapProduct]
    linarith
  have hL := LevelStepLifting.nondegenerate_line_point_pair hE σ
  have hEProp := (nondegenerate_pair_iff.1 hE).2.1
  have hInvCeilMem : (1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hCeilPos).2 (by exact_mod_cast (show 1 ≤ ⌈l⌉₊ by omega))⟩
  have hOneSubInvMem : (1 - 1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hInvCeilMem.2], by linarith [hInvCeilMem.1]⟩
  have d₁ : dist (T.interpolated j (1 - 1 / ⌈l⌉₊) (linearCombo E₁ E₂ σ)) (T.interpolated j 1 (linearCombo E₁ E₂ σ)) = 1 / ⌈l⌉₊ * √(dyadicScale η) := by
    rw [LevelStepLifting.levelStep_one, LevelStepLifting.dist_levelStep_next T hj hOneSubInvMem hL, sub_sub_cancel]
  have step : dist (T.G (j + 1) E₂) (T.G j E₂) = √(dyadicScale η) := by
    have := LevelStepLifting.dist_levelStep_next T hj (α := 0) ⟨le_rfl, zero_le_one⟩ hEProp
    rwa [show T.interpolated j 0 E₂ = T.G j E₂ by simp [TowerConstants2.interpolated, geodesicPoint], sub_zero, one_mul, dist_comm] at this
  have d₂ : dist (T.interpolated j (1 / ⌈l⌉₊) E₂) (T.G j E₂) ≤ 1 / ⌈l⌉₊ * √(dyadicScale η) :=
    (geodesic_dist_le_mul hInvCeilMem _ _).trans_eq (by rw [step])
  set c : ℝ≥0 := (⌈l⌉₊ : ℝ≥0) * lowerScaleNN η l with hc
  have hCEq : (c : ℝ) = ⌈l⌉₊ * lo η l := by rw [hc, NNReal.coe_mul, lowerScaleNN, Real.coe_toNNReal _ hLoPos.le]; rfl
  have c0 : c ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    rw [hCEq, NNReal.coe_zero] at this
    exact (mul_pos hCeilPos hLoPos).ne' this
  have hq : (⌈l⌉₊ : ℝ≥0) • joinedRays T j E₁ E₂ σ = c • (T.interpolated j 1 (linearCombo E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [joinedRays, LevelStepLifting.component2, smul_smul]
  have hDistLe : dist (c⁻¹ • g) (T.interpolated j 1 (linearCombo E₁ E₂ σ) ⊞₂ T.G j E₂) ≤
      η * √(2 * dyadicScale η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(dyadicScale η) + 1 / ⌈l⌉₊ * √(dyadicScale η)) :=
    (dist_triangle _ _ _).trans (add_le_add h₂ ((dist_box_eq_of_compatible _ _ _ _).trans (add_le_add d₁.le d₂)))
  have hSqrtLeInv : √(dyadicScale η) ≤ t⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ t)), ← width_params_exist.width]
    exact Real.sqrt_le_sqrt hw.variance_le_two
  have hSqrtNonneg : 0 ≤ √(dyadicScale η) := Real.sqrt_nonneg _
  have r2 : √(2 * dyadicScale η) = √2 * √(dyadicScale η) := Real.sqrt_mul (by norm_num) _
  have s2 : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ηs : η * √2 ≤ 1 := by nlinarith [hw.small, hw.pos, Real.sqrt_nonneg 2]
  calc dist g ((⌈l⌉₊ : ℝ≥0) • joinedRays T j E₁ E₂ σ)
        = dist (c • (c⁻¹ • g)) (c • (T.interpolated j 1 (linearCombo E₁ E₂ σ) ⊞₂ T.G j E₂)) := by
        rw [hq, smul_smul, mul_inv_cancel₀ c0, one_smul]
    _ = c * dist (c⁻¹ • g) (T.interpolated j 1 (linearCombo E₁ E₂ σ) ⊞₂ T.G j E₂) := MetricCone.dist_smul_smul _ _ _
    _ ≤ ⌈l⌉₊ * lo η l * (η * √(2 * dyadicScale η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(dyadicScale η) + 1 / ⌈l⌉₊ * √(dyadicScale η))) := by
        rw [← hCEq]
        exact mul_le_mul_of_nonneg_left hDistLe c.coe_nonneg
    _ = lo η l * ((η * √2 + 2) * √(dyadicScale η)) := by
        rw [r2]
        field_simp
        ring
    _ ≤ l * (3 * t⁻¹) := by
        refine mul_le_mul hw.lo_le ?_ (mul_nonneg (by nlinarith [Real.sqrt_nonneg 2, hw.pos]) hSqrtNonneg)
          (by linarith [width_params_exist.par.routing_lower_bound])
        nlinarith
    _ = 3 * l / t := by ring
end Tower

theorem level_induction_of_width_params : lineFamilyEstimates := by
  intro p _ _ stage n j t η l S E₁ E₂ width_params_exist hj hE
  have weightedColumnBlocks := line_norm_estimate_of_width_params S.T hj hE width_params_exist
  refine ⟨weightedColumnBlocks, fun σ => ?_⟩
  obtain ⟨hBlockLeft, hBlockRight, hBlockDist⟩ := weightedColumnBlocks σ
  refine ⟨by rw [(S.pushforward_firstMoment_and_norm _).2, hBlockLeft], by rw [(S.pushforward_firstMoment_and_norm _).1, hBlockRight], fun g hg => ?_⟩
  have hCeilLe : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [width_params_exist.par.lp, width_params_exist.par.routing_lower_bound])
  obtain ⟨hundred_le_lam, controlled_approx_of_same_point⟩ := hBlockDist _ rfl
  rw [hg, ← S.pushforward_integer_family_operation (positive_index_cast_injective _ hCeilLe), (S.pushforward_firstMoment_and_norm _).2, ← S.pushforward_smul, S.dist_pushforward]
  exact ⟨hundred_le_lam, controlled_approx_of_same_point⟩

end ArithmeticCore.E.PrimeLifting
