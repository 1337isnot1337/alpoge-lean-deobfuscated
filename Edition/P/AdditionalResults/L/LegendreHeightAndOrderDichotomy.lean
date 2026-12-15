/- Reading edition
Derives the Legendre formula for the j-invariant and combines radical, discriminant, and
height estimates to bound either the cyclic subgroup order or the j-height.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.A.AdicTaylorProximityTrichotomy
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates
import P.AdditionalResults.L.LegendreFramesAndArithmeticBounds
import P.AdditionalResults.E.EliminatingTheIsogenyHeightTerm
import P.AdditionalResults.T.TwoTorsionFrameExistence
import P.AdditionalResults.H.HeightAndAdicTransferProperties
import P.AdditionalResults.L.LegendreArithmeticReductionStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace CyclicIsogenyBounds.F.LegendreHeightReduction

open CyclicIsogenyBounds CyclicIsogenyBounds.F Polynomial WeierstrassCurve.Affine

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

theorem hEntry2 (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem e2_zero (fr : Frame W) : fr.e 2 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem third_root_sub_second_ne_zero (fr : Frame W) : fr.e 2 - fr.e 1 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem lambda_ne_zero (fr : Frame W) : fr.lam ≠ 0 := div_ne_zero (e2_zero fr) (hEntry2 fr)

theorem lambda_ne_one (fr : Frame W) : fr.lam ≠ 1 := by
  intro h
  have h1 := hEntry2 fr
  have h2 := third_root_sub_second_ne_zero fr
  unfold Frame.lam at h
  rw [div_eq_one_iff_eq h1] at h
  exact h2 (by linear_combination h)

theorem hSizeBound10 (fr : Frame W) (i : Fin 3) :
    4 * fr.e i ^ 3 + (algebraMap K (AlgebraicClosure K)) W.b₂ * fr.e i ^ 2 + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ * fr.e i + (algebraMap K (AlgebraicClosure K)) W.b₆ = 0 := by
  have := fr.root i
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C, aeval_X,
    map_ofNat] at this
  exact this

theorem coeffs7 (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) ∧
    2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) ∧
    (algebraMap K (AlgebraicClosure K)) W.b₆ = -4 * (fr.e 0 * fr.e 1 * fr.e 2) := by
  have hrZeroCond := hSizeBound10 fr 0
  have r1 := hSizeBound10 fr 1
  have r2 := hSizeBound10 fr 2
  have hAux2 : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have hPow20 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have hComboLt : 4 * (fr.e 1 ^ 2 + fr.e 1 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 1 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ hAux2 (by linear_combination r1 - hrZeroCond)
  have hLeftBound3 : 4 * (fr.e 2 ^ 2 + fr.e 2 * fr.e 0 + fr.e 0 ^ 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ * (fr.e 2 + fr.e 0) + 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 0 :=
    mul_left_cancel₀ hPow20 (by linear_combination r2 - hrZeroCond)
  have q : 4 * (fr.e 0 + fr.e 1 + fr.e 2) + (algebraMap K (AlgebraicClosure K)) W.b₂ = 0 :=
    mul_left_cancel₀ h21 (by linear_combination hLeftBound3 - hComboLt)
  have v2 : (algebraMap K (AlgebraicClosure K)) W.b₂ = -4 * (fr.e 0 + fr.e 1 + fr.e 2) := by linear_combination q
  have hInitialBound4 : 2 * (algebraMap K (AlgebraicClosure K)) W.b₄ = 4 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by
    rw [v2] at hComboLt; linear_combination hComboLt
  refine ⟨v2, hInitialBound4, ?_⟩
  rw [v2, hInitialBound4] at hrZeroCond
  linear_combination hrZeroCond

theorem eq_of_valuation_le [W.IsElliptic] (fr : Frame W) :
    (algebraMap K (AlgebraicClosure K)) W.j = 256 * (fr.lam ^ 2 - fr.lam + 1) ^ 3 / (fr.lam ^ 2 * (fr.lam - 1) ^ 2) := by
  obtain ⟨v2, hInitialBound4, v6⟩ := coeffs7 fr
  have hAux2 : fr.e 1 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have hPow20 : fr.e 2 - fr.e 0 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have h21 : fr.e 2 - fr.e 1 ≠ 0 := sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)
  have hBfourEq : (algebraMap K (AlgebraicClosure K)) W.b₄ = 2 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) := by linear_combination hInitialBound4 / 2
  have hAux15 : 4 * (algebraMap K (AlgebraicClosure K)) W.b₈ = (algebraMap K (AlgebraicClosure K)) W.b₂ * (algebraMap K (AlgebraicClosure K)) W.b₆ - (algebraMap K (AlgebraicClosure K)) W.b₄ ^ 2 := by
    have := congrArg (algebraMap K (AlgebraicClosure K)) W.b_relation
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using this
  have slotLabels : (algebraMap K (AlgebraicClosure K)) W.c₄ = 16 * ((fr.e 0 + fr.e 1 + fr.e 2) ^ 2 - 3 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2)) := by
    simp only [WeierstrassCurve.c₄, map_sub, map_mul, map_pow, map_ofNat, v2, hBfourEq]
    ring
  have hΔ : (algebraMap K (AlgebraicClosure K)) W.Δ = 16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2 := by
    have : 4 * (algebraMap K (AlgebraicClosure K)) W.Δ = 4 * (16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2) := by
      simp only [WeierstrassCurve.Δ, map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat]
      rw [v2, hBfourEq, v6] at hAux15
      rw [v2, hBfourEq, v6]
      linear_combination (-(-4 * (fr.e 0 + fr.e 1 + fr.e 2)) ^ 2) * hAux15
    exact mul_left_cancel₀ (by norm_num) this
  have hj : (algebraMap K (AlgebraicClosure K)) W.j = (algebraMap K (AlgebraicClosure K)) W.c₄ ^ 3 / (algebraMap K (AlgebraicClosure K)) W.Δ := by
    have hu : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    have : W.j = W.c₄ ^ 3 / W.Δ := by
      rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
      field_simp
    rw [this, map_div₀, map_pow]
  rw [hj, slotLabels, hΔ]
  unfold Frame.lam
  have hStrictLt2 : fr.e 2 - fr.e 0 - (fr.e 1 - fr.e 0) ≠ 0 := by
    intro h; exact h21 (by linear_combination h)
  rw [div_sub_one hAux2]
  field_simp
  ring

end Frames

theorem height_bound_of_radical_and_discr (a D k M ν routing_lower_bound H_succ_le_two_pow_b R hrZeroCond ρ h : ℝ) (ha : 0 ≤ a) (hD : 1 ≤ D) (haBound : a * D ^ 4 ≤ k / 1024)
    (hk : 1024 ≤ k) (hM : 1 ≤ M) (hν : 0 ≤ ν) (hNuBound4 : k * ν ≤ 1) (hLogTwo3 : 0 ≤ routing_lower_bound) (hMonotoneBound : routing_lower_bound ≤ H_succ_le_two_pow_b)
    (hLogLePow2 : 1 ≤ H_succ_le_two_pow_b) (hh : 0 ≤ h) (hR : 0 ≤ R) (hr0 : hrZeroCond ≤ D * R)
    (hOneLeF : R ≤ routing_lower_bound + 24 * ν * (2 * (h + 1) + 20 * routing_lower_bound))
    (hNormSq : ρ ≤ D * (2 * M + H_succ_le_two_pow_b + D * R + D ^ 3 * ((10 * (h + 1) + 50 * H_succ_le_two_pow_b) / k + M)))
    (hU : h ≤ a * (1 + hrZeroCond + ρ)) :
    102 * (h + 1) ≤ k * M * H_succ_le_two_pow_b := by
  have hkReal : 0 < k := by linarith
  set Z : ℝ := (10 * (h + 1) + 50 * H_succ_le_two_pow_b) / k with hDataZ
  have hZPos : 0 ≤ Z := by positivity
  have hScaleAux15 : k * Z = 10 * (h + 1) + 50 * H_succ_le_two_pow_b := by rw [hDataZ]; field_simp
  have D1 : D ≤ D ^ 4 := le_self_pow₀ hD (by norm_num)
  have D2 : D ^ 2 ≤ D ^ 4 := pow_le_pow_right₀ hD (by norm_num)
  have D_one_pos : 1 ≤ D ^ 4 := one_le_pow₀ hD
  have hE : 1 + hrZeroCond + ρ ≤ D ^ 4 * (1 + 2 * R + 3 * M + H_succ_le_two_pow_b + Z) := by
    have t1 : D * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D1 hR
    have t2 : D ^ 2 * R ≤ D ^ 4 * R := mul_le_mul_of_nonneg_right D2 hR
    have hEstimate13 : D * (2 * M + H_succ_le_two_pow_b) ≤ D ^ 4 * (2 * M + H_succ_le_two_pow_b) := mul_le_mul_of_nonneg_right D1 (by linarith)
    have zilber_pink_of_orthogonal_to_both : D * (2 * M + H_succ_le_two_pow_b + D * R + D ^ 3 * (Z + M)) =
        D * (2 * M + H_succ_le_two_pow_b) + D ^ 2 * R + D ^ 4 * (Z + M) := by ring
    rw [zilber_pink_of_orthogonal_to_both] at hNormSq
    nlinarith
  have hGNonneg : 0 ≤ 1 + 2 * R + 3 * M + H_succ_le_two_pow_b + Z := by linarith
  have h1 : h ≤ k / 1024 * (1 + 2 * R + 3 * M + H_succ_le_two_pow_b + Z) := by
    calc h ≤ a * (1 + hrZeroCond + ρ) := hU
      _ ≤ a * (D ^ 4 * (1 + 2 * R + 3 * M + H_succ_le_two_pow_b + Z)) := mul_le_mul_of_nonneg_left hE ha
      _ = (a * D ^ 4) * (1 + 2 * R + 3 * M + H_succ_le_two_pow_b + Z) := by ring
      _ ≤ k / 1024 * (1 + 2 * R + 3 * M + H_succ_le_two_pow_b + Z) := mul_le_mul_of_nonneg_right haBound hGNonneg
  have hCast : k * R ≤ k * H_succ_le_two_pow_b + 24 * (2 * (h + 1) + 20 * H_succ_le_two_pow_b) := by
    have s1 : k * R ≤ k * (routing_lower_bound + 24 * ν * (2 * (h + 1) + 20 * routing_lower_bound)) := mul_le_mul_of_nonneg_left hOneLeF hkReal.le
    have s2 : k * (routing_lower_bound + 24 * ν * (2 * (h + 1) + 20 * routing_lower_bound)) = k * routing_lower_bound + (k * ν) * (24 * (2 * (h + 1) + 20 * routing_lower_bound)) := by ring
    have hSumEstimate3 : (k * ν) * (24 * (2 * (h + 1) + 20 * routing_lower_bound)) ≤ 1 * (24 * (2 * (h + 1) + 20 * routing_lower_bound)) :=
      mul_le_mul_of_nonneg_right hNuBound4 (by positivity)
    have hFrame6 : k * routing_lower_bound ≤ k * H_succ_le_two_pow_b := mul_le_mul_of_nonneg_left hMonotoneBound hkReal.le
    linarith
  have h2 : 1024 * h ≤ k * (1 + 3 * M + 3 * H_succ_le_two_pow_b) + 106 * (h + 1) + 1010 * H_succ_le_two_pow_b := by
    have : 1024 * h ≤ k * 1 + 2 * (k * R) + k * (3 * M) + k * H_succ_le_two_pow_b + k * Z := by linarith
    rw [hScaleAux15] at this
    linarith
  have hML : 1 ≤ M * H_succ_le_two_pow_b := by nlinarith
  have m1 : M ≤ M * H_succ_le_two_pow_b := le_mul_of_one_le_right (by linarith) hLogLePow2
  have rho_inv_mul_rho : H_succ_le_two_pow_b ≤ M * H_succ_le_two_pow_b := le_mul_of_one_le_left (by linarith) hM
  have h3 : k * (1 + 3 * M + 3 * H_succ_le_two_pow_b) ≤ k * (7 * (M * H_succ_le_two_pow_b)) := mul_le_mul_of_nonneg_left (by linarith) hkReal.le
  have h4 : 1024 * (M * H_succ_le_two_pow_b) ≤ k * (M * H_succ_le_two_pow_b) := mul_le_mul_of_nonneg_right hk (by linarith)
  nlinarith

theorem core_threshold_le_order_cutoff (k : ℕ) (hk : 1024 ≤ k) : 16 * (Core.towerBound4 k) ^ 9 ≤ k ^ k1_2 := by
  unfold Core.towerBound4 k1_2
  rw [← pow_mul]
  calc 16 * k ^ (50000 ^ 11 * 9) ≤ k * k ^ (50000 ^ 11 * 9) := Nat.mul_le_mul_right _ (by omega)
    _ = k ^ (50000 ^ 11 * 9 + 1) := by rw [pow_succ]; ring
    _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem j_height_bound_of_lambda_bound (k : ℕ) (hk : 1024 ≤ k) (hj h H_succ_le_two_pow_b : ℝ) (hLogLePow2 : 1 ≤ H_succ_le_two_pow_b)
    (h1 : hj ≤ 6 * h + Real.log 6912) (h2 : h + 1 ≤ k * (Core.towerBound4 k : ℝ) * H_succ_le_two_pow_b) :
    hj ≤ (k : ℝ) ^ k1_2 * H_succ_le_two_pow_b := by
  have hlog : Real.log 6912 ≤ 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e1 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have hScaleEstimate2 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hScaleEstimate2]
    calc (6912 : ℝ) ≤ 2.7 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) e1 9
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hM : (1 : ℝ) ≤ (Core.towerBound4 k : ℝ) := by
    have : 1 ≤ Core.towerBound4 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  set M : ℝ := (Core.towerBound4 k : ℝ) with hMDef
  have p0 : 1 ≤ k * M * H_succ_le_two_pow_b := by
    have : (1 : ℝ) ≤ k * M := by nlinarith
    nlinarith
  have p1 : hj ≤ 15 * (k * M * H_succ_le_two_pow_b) := by linarith
  have p2 : 15 * (k * M * H_succ_le_two_pow_b) ≤ k * (k * M * H_succ_le_two_pow_b) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hStep16 : (k : ℝ) * (k * M) ≤ (k : ℝ) ^ k1_2 := by
    have : k * (k * Core.towerBound4 k) ≤ k ^ k1_2 := by
      unfold Core.towerBound4 k1_2
      calc k * (k * k ^ 50000 ^ 11) = k ^ (50000 ^ 11 + 2) := by ring
        _ ≤ k ^ 10 ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [hMDef]
    exact_mod_cast this
  calc hj ≤ k * (k * M * H_succ_le_two_pow_b) := p1.trans p2
    _ = (k * (k * M)) * H_succ_le_two_pow_b := by ring
    _ ≤ (k : ℝ) ^ k1_2 * H_succ_le_two_pow_b := mul_le_mul_of_nonneg_right hStep16 (by linarith)

theorem one_le_log_six_mul {N : ℕ} (hN : 0 < N) : 1 ≤ Real.log (6 * N) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

end CyclicIsogenyBounds.F.LegendreHeightReduction

namespace CyclicIsogenyBounds.F

open CyclicIsogenyBounds CyclicIsogenyBounds.F CyclicIsogenyBounds.G NumberField IsDedekindDomain

theorem order_or_j_height_of_lambda_height : OrderOrJHeightFromLambdaHeight := by
  intro hFFormula hNonneg A B hA hU K _ _ W _ N hS
  by_cases hN : N ≤ stripRegion A B (Module.finrank ℚ K) ^ k1_2
  · exact Or.inl hN
  · right
    rw [not_le] at hN
    obtain ⟨T, hT, hσ⟩ := hS
    have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
    have hk := auxiliary_bound_ge_1024 hA B hd
    have hNPos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
    have hProdCompat : ProductCompatibility W N T := ⟨hNPos, hT, hσ⟩
    obtain ⟨fr⟩ := frame_exists K W
    have h1 := hNonneg A B hA hU K W N T hProdCompat hN fr
    have hj := LegendreHeightReduction.eq_of_valuation_le fr
    have h2 := affine_height_embedding_invariance K (AlgebraicClosure K) (algebraMap K _) W.j
    have h3 := hFFormula (AlgebraicClosure K) fr.lam (LegendreHeightReduction.lambda_ne_zero fr) (LegendreHeightReduction.lambda_ne_one fr)
    rw [← hj, h2] at h3
    exact LegendreHeightReduction.j_height_bound_of_lambda_bound _ hk _ _ _ (LegendreHeightReduction.one_le_log_six_mul hNPos) h3 h1

theorem lambda_height_of_arithmetic_bounds : LambdaHeightFromArithmeticBounds := by
  intro hDegLt hFieldTransfer2 hSplitData hOneLeF hNormSq A B hA hU K _ _ W _ N T hProdCompat hN fr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hk := auxiliary_bound_ge_1024 hA B hd
  have hNPos : 0 < N := hProdCompat.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNPos
  generalize hkDef2 : stripRegion A B (Module.finrank ℚ K) = k at *
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hLogLePow2 := LegendreHeightReduction.one_le_log_six_mul hNPos
  have hM : (1 : ℝ) ≤ (Core.towerBound4 k : ℝ) := by
    have : 1 ≤ Core.towerBound4 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hH : fr.H = affineHeight2 fr.lam + 1 := rfl
  have hh := HeightElimination2.affineHeight_nonneg fr.lam
  have hK0 : fr.lambdaInSplittingField ≠ 0 := fun h => LegendreHeightReduction.lambda_ne_zero fr (congrArg Subtype.val h)
  have hK1 : fr.lambdaInSplittingField ≠ 1 := fun h => LegendreHeightReduction.lambda_ne_one fr (congrArg Subtype.val h)
  let relativeMass : LogJacobianHeightBound fr.lambdaInSplittingField := ⟨fr.lambdaInSplittingField, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have hZeroAux : relativeMass ≠ 0 := fun h => hK0 (congrArg Subtype.val h)
  have hPair2 : relativeMass ≠ 1 := fun h => hK1 (congrArg Subtype.val h)
  have hFamilyAux8 := hU (LogJacobianHeightBound fr.lambdaInSplittingField) relativeMass hZeroAux hPair2
  have hhNonneg2 : affineHeight2 relativeMass = affineHeight2 fr.lam := by
    have a := affine_height_embedding_invariance (LogJacobianHeightBound fr.lambdaInSplittingField) (PrimeFieldClosure2 W) (algebraMap (LogJacobianHeightBound fr.lambdaInSplittingField) (PrimeFieldClosure2 W)) relativeMass
    have b := affine_height_embedding_invariance (PrimeFieldClosure2 W) (AlgebraicClosure K) (algebraMap (PrimeFieldClosure2 W) (AlgebraicClosure K)) fr.lambdaInSplittingField
    have a' : affineHeight2 fr.lambdaInSplittingField = affineHeight2 relativeMass := a
    have b' : affineHeight2 fr.lam = affineHeight2 fr.lambdaInSplittingField := b
    exact (b'.trans a').symm
  rw [hhNonneg2] at hFamilyAux8
  have hnNonneg : 1 ≤ Module.finrank ℚ (LogJacobianHeightBound fr.lambdaInSplittingField) := Module.finrank_pos
  have hFinrankLe3 : Module.finrank ℚ (LogJacobianHeightBound fr.lambdaInSplittingField) ≤ Module.finrank ℚ (PrimeFieldClosure2 W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (LogJacobianHeightBound fr.lambdaInSplittingField).val.toLinearMap) Subtype.val_injective
  have hd' := hDegLt K W
  have hfr := hFieldTransfer2 (LogJacobianHeightBound fr.lambdaInSplittingField) (PrimeFieldClosure2 W) (algebraMap (LogJacobianHeightBound fr.lambdaInSplittingField) (PrimeFieldClosure2 W)) relativeMass hZeroAux hPair2
  have hr0 := (hSplitData (LogJacobianHeightBound fr.lambdaInSplittingField) relativeMass hZeroAux hPair2).1
  have hR := (hSplitData (PrimeFieldClosure2 W) fr.lambdaInSplittingField hK0 hK1).1
  have hpAux6 := hOneLeF K W N T hProdCompat fr
  have hEstimateAux9 := hNormSq K W N T hProdCompat fr k hk
  rw [hH] at hpAux6 hEstimateAux9 ⊢
  have hBallData : (Module.finrank ℚ (LogJacobianHeightBound fr.lambdaInSplittingField) : ℝ) * normalizedLogRadical (LogJacobianHeightBound fr.lambdaInSplittingField) relativeMass ≤
      (Module.finrank ℚ (PrimeFieldClosure2 W) : ℝ) * normalizedLogRadical (PrimeFieldClosure2 W) fr.lambdaInSplittingField := hfr
  generalize Module.finrank ℚ (LogJacobianHeightBound fr.lambdaInSplittingField) = n0 at *
  generalize Module.finrank ℚ (PrimeFieldClosure2 W) = d' at *
  generalize Module.finrank ℚ K = d at *
  have hZeroAux2 : (1 : ℝ) ≤ n0 := by exact_mod_cast hnNonneg
  have hFinrankLeReal : (n0 : ℝ) ≤ d' := by exact_mod_cast hFinrankLe3
  have hdAux4 : (d' : ℝ) ≤ 6 * d := by exact_mod_cast hd'
  rcases hEstimateAux9 with h | h | h
  ·
    have : (1 : ℝ) ≤ (Core.towerBound4 k : ℝ) * Real.log (6 * N) := by nlinarith
    have h2 : (Core.towerBound4 k : ℝ) ≤ (Core.towerBound4 k : ℝ) * Real.log (6 * N) := le_mul_of_one_le_right (by linarith) hLogLePow2
    nlinarith
  · exfalso
    have h1 := LegendreHeightReduction.core_threshold_le_order_cutoff k hk
    have h2 : (16 * Core.towerBound4 k ^ 9 : ℕ) < N := lt_of_le_of_lt h1 hN
    have h3 : ((16 * Core.towerBound4 k ^ 9 : ℕ) : ℝ) < N := by exact_mod_cast h2
    push_cast at h3
    linarith
  · have haBound : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ (k : ℝ) / 1024 := by
      have c1 : (n0 : ℝ) ^ B ≤ (d' : ℝ) ^ B := pow_le_pow_left₀ (by linarith) hFinrankLeReal B
      have c2 : (d' : ℝ) ^ (B + 4) ≤ (6 * (d : ℝ)) ^ (B + 4) := pow_le_pow_left₀ (by linarith) hdAux4 _
      have finiteness_branch_of_auxiliary_results : 1024 * A * (6 * (d : ℝ)) ^ (B + 4) ≤ k := by
        rw [← hkDef2]; exact Nat.le_ceil _
      have slotLabels : (0 : ℝ) ≤ (d' : ℝ) ^ 4 := by positivity
      have widthFactor : A * (n0 : ℝ) ^ B * (d' : ℝ) ^ 4 ≤ A * (d' : ℝ) ^ (B + 4) := by
        rw [pow_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 slotLabels) (by linarith)
      have hPowerLower2 : A * (d' : ℝ) ^ (B + 4) ≤ A * (6 * (d : ℝ)) ^ (B + 4) :=
        mul_le_mul_of_nonneg_left c2 (by linarith)
      linarith
    have hNuBound4 : (k : ℝ) * (N : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 := by
      have hMulBound24 : (k : ℝ) ^ 6 ≤ N := by
        have : k ^ 6 ≤ N := le_of_lt (lt_of_le_of_lt
          (Nat.pow_le_pow_right (by omega) (by unfold k1_2; norm_num)) hN)
        exact_mod_cast this
      have hkLe : (k : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (k : ℝ) = ((k : ℝ) ^ 6) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by positivity) hMulBound24 (by norm_num)
      have hpos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
      exact (div_le_one hpos).2 hkLe
    have hLogTwo3 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have hMonotoneBound : Real.log (2 * N) ≤ Real.log (6 * N) := Real.log_le_log (by linarith) (by linarith)
    have hEstimate22 : normalizedLogRadical (LogJacobianHeightBound fr.lambdaInSplittingField) relativeMass ≤ (d' : ℝ) * normalizedLogRadical (PrimeFieldClosure2 W) fr.lambdaInSplittingField := by nlinarith
    have key := LegendreHeightReduction.height_bound_of_radical_and_discr (A * (n0 : ℝ) ^ B) d' k (Core.towerBound4 k) ((N : ℝ) ^ (-(1 / 6 : ℝ)))
      (Real.log (2 * N)) (Real.log (6 * N)) (normalizedLogRadical (PrimeFieldClosure2 W) fr.lambdaInSplittingField) (normalizedLogRadical (LogJacobianHeightBound fr.lambdaInSplittingField) relativeMass)
      (normalizedLogDiscriminant (LogJacobianHeightBound fr.lambdaInSplittingField)) (affineHeight2 fr.lam) (by positivity) (by linarith) haBound hk' hM (by positivity) hNuBound4 hLogTwo3 hMonotoneBound
      hLogLePow2 hh hR hEstimate22 hpAux6 h hFamilyAux8
    have : 0 ≤ affineHeight2 fr.lam + 1 := by linarith
    linarith

theorem order_or_j_height_reduction : TwoTorsionFieldDegreeBound → G.WeightedRadicalMonotonicity → G.NormalizedLogRadicalFormula → G.LegendreJHeightBound → IntegralScalingHeightBound :=
  fun hd hf hr hj _ hOneLeF hNormSq => order_or_j_height_of_lambda_height hj (lambda_height_of_arithmetic_bounds hd hf hr hOneLeF hNormSq)

end CyclicIsogenyBounds.F
