/- Reading edition
Combines a large-order frame height estimate with the Legendre j-height inequality and
explicit isogeny height bound to control cyclic subgroup orders under a bounded-degree
height hypothesis.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.E.ExplicitIsogenyOrderConstants
import P.AdditionalResults.B.BoundedDegreeHeightReductions
import P.AdditionalResults.L.LegendreHeightAndOrderDichotomy
import P.AdditionalResults.E.EliminatingTheIsogenyHeightTerm
import P.AdditionalResults.S.SubgroupBaseChangeAndSplittingDegree
import P.AdditionalResults.T.TwoTorsionFrameExistence
import P.AdditionalResults.L.LocalSubgroupAndRadicalEstimates
import P.AdditionalResults.D.DiscriminantPrimeAndLogEstimates
import P.AdditionalResults.A.AdicRamificationAndRadicalMonotonicity
import P.AdditionalResults.R.RadicalFormulaAndWittHenselDescent
import P.AdditionalResults.L.LegendreJInvariantHeightBound
import P.AdditionalResults.F.FromSpecializationToIsogenyOrder
import P.AdditionalResults.E.ExplicitIsogenyHeightEstimate

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace CyclicIsogenyBounds.IsShiftInvariant.BoundedDegreeOrderAssembly

open CyclicIsogenyBounds CyclicIsogenyBounds.F CyclicIsogenyBounds.G NumberField IsDedekindDomain

def LargeOrderFrameHeightBound : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A →
    ∀ (K : Type) [Field K] [NumberField K], BoundedDegreeHeightInequality (6 * Module.finrank ℚ K) A B →
    ∀ (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : CoordinateFamily W),
      ProductCompatibility W N T → stripRegion A B (Module.finrank ℚ K) ^ k1_2 < N → ∀ fr : Frame W,
        fr.H ≤ (stripRegion A B (Module.finrank ℚ K) : ℝ) * (Core.towerBound4 (stripRegion A B (Module.finrank ℚ K)) : ℝ) *
          Real.log (6 * N)

theorem large_order_frame_height_bound (hDegLt : TwoTorsionFieldDegreeBound) (hFieldTransfer2 : G.WeightedRadicalMonotonicity) (hSplitData : G.NormalizedLogRadicalFormula) (hOneLeF : LambdaRadicalBound) (hNormSq : LambdaDiscriminantTrichotomy) :
    LargeOrderFrameHeightBound := by
  intro A B hA K _ _ hU W _ N T hProdCompat hN fr
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hk := auxiliary_bound_ge_1024 hA B hd
  have hNPos : 0 < N := hProdCompat.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNPos
  have hK0 : fr.lambdaInSplittingField ≠ 0 := fun h => LegendreHeightReduction.lambda_ne_zero fr (congrArg Subtype.val h)
  have hK1 : fr.lambdaInSplittingField ≠ 1 := fun h => LegendreHeightReduction.lambda_ne_one fr (congrArg Subtype.val h)
  let relativeMass : LogJacobianHeightBound fr.lambdaInSplittingField := ⟨fr.lambdaInSplittingField, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have hZeroAux : relativeMass ≠ 0 := fun h => hK0 (congrArg Subtype.val h)
  have hPair2 : relativeMass ≠ 1 := fun h => hK1 (congrArg Subtype.val h)
  have hFinrankLe3 : Module.finrank ℚ (LogJacobianHeightBound fr.lambdaInSplittingField) ≤ Module.finrank ℚ (PrimeFieldClosure2 W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (LogJacobianHeightBound fr.lambdaInSplittingField).val.toLinearMap) Subtype.val_injective
  have hd' := hDegLt K W
  have hFamilyAux8 := hU (LogJacobianHeightBound fr.lambdaInSplittingField) (hFinrankLe3.trans hd') relativeMass hZeroAux hPair2
  clear hU
  generalize hkDef2 : stripRegion A B (Module.finrank ℚ K) = k at *
  have hk' : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hLogLePow2 := LegendreHeightReduction.one_le_log_six_mul hNPos
  have hM : (1 : ℝ) ≤ (Core.towerBound4 k : ℝ) := by
    have : 1 ≤ Core.towerBound4 k := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hH : fr.H = affineHeight2 fr.lam + 1 := rfl
  have hh := HeightElimination2.affineHeight_nonneg fr.lam
  have hhNonneg2 : affineHeight2 relativeMass = affineHeight2 fr.lam := by
    have a := affine_height_embedding_invariance (LogJacobianHeightBound fr.lambdaInSplittingField) (PrimeFieldClosure2 W) (algebraMap (LogJacobianHeightBound fr.lambdaInSplittingField) (PrimeFieldClosure2 W)) relativeMass
    have b := affine_height_embedding_invariance (PrimeFieldClosure2 W) (AlgebraicClosure K) (algebraMap (PrimeFieldClosure2 W) (AlgebraicClosure K)) fr.lambdaInSplittingField
    have a' : affineHeight2 fr.lambdaInSplittingField = affineHeight2 relativeMass := a
    have b' : affineHeight2 fr.lam = affineHeight2 fr.lambdaInSplittingField := b
    exact (b'.trans a').symm
  rw [hhNonneg2] at hFamilyAux8
  have hnNonneg : 1 ≤ Module.finrank ℚ (LogJacobianHeightBound fr.lambdaInSplittingField) := Module.finrank_pos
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
  · have : (1 : ℝ) ≤ (Core.towerBound4 k : ℝ) * Real.log (6 * N) := by nlinarith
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
    have hLogTwoNNonneg : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have hMonotoneBound : Real.log (2 * N) ≤ Real.log (6 * N) := Real.log_le_log (by linarith) (by linarith)
    have hEstimate22 : normalizedLogRadical (LogJacobianHeightBound fr.lambdaInSplittingField) relativeMass ≤ (d' : ℝ) * normalizedLogRadical (PrimeFieldClosure2 W) fr.lambdaInSplittingField := by nlinarith
    have key := LegendreHeightReduction.height_bound_of_radical_and_discr (A * (n0 : ℝ) ^ B) d' k (Core.towerBound4 k) ((N : ℝ) ^ (-(1 / 6 : ℝ)))
      (Real.log (2 * N)) (Real.log (6 * N)) (normalizedLogRadical (PrimeFieldClosure2 W) fr.lambdaInSplittingField) (normalizedLogRadical (LogJacobianHeightBound fr.lambdaInSplittingField) relativeMass)
      (normalizedLogDiscriminant (LogJacobianHeightBound fr.lambdaInSplittingField)) (affineHeight2 fr.lam) (by positivity) (by linarith) haBound hk' hM (by positivity) hNuBound4 hLogTwoNNonneg hMonotoneBound
      hLogLePow2 hh hR hEstimate22 hpAux6 h hFamilyAux8
    have : 0 ≤ affineHeight2 fr.lam + 1 := by linarith
    linarith

theorem order_or_j_height_of_frame_bound (hFFormula : G.LegendreJHeightBound) (hNonneg : LargeOrderFrameHeightBound) : BoundedDegreeOrderOrJHeight := by
  intro A B hA K _ _ hU W _ N hS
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
    have h1 := hNonneg A B hA K hU W N T hProdCompat hN fr
    have hj := LegendreHeightReduction.eq_of_valuation_le fr
    have h2 := affine_height_embedding_invariance K (AlgebraicClosure K) (algebraMap K _) W.j
    have h3 := hFFormula (AlgebraicClosure K) fr.lam (LegendreHeightReduction.lambda_ne_zero fr) (LegendreHeightReduction.lambda_ne_one fr)
    rw [← hj, h2] at h3
    exact LegendreHeightReduction.j_height_bound_of_lambda_bound _ hk _ _ _ (LegendreHeightReduction.one_le_log_six_mul hNPos) h3 h1

theorem order_bound_of_order_or_j_height (h0 : BoundedDegreeOrderOrJHeight) : BoundedDegreeIsogenyOrderBound := by
  intro A B c κ hA hc hκ hIE K _ _ hU W _ N hcSpec2 hS
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hThresholdLe : (1024 : ℝ) ≤ (stripRegion A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast auxiliary_bound_ge_1024 hA B hd
  have hdk := HeightElimination2.degree_le_auxiliary_bound hA B (Module.finrank ℚ K)
  have hIntegrableExp := hIE K W N hcSpec2 hS
  have hZeroAux := h0 A B hA K hU W N hS
  generalize k1_2 = e at hZeroAux ⊢
  set k : ℝ := (stripRegion A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have hPowAddTwo : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [hPowAddTwo]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases hZeroAux with h1 | h2
  · have hNLePow : (N : ℝ) ≤ k ^ e := by rw [hk]; exact_mod_cast h1
    have hDataZ : k ^ e ≤ 2 * κ * (k ^ e * k ^ 2) := by
      have t1 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ (by linarith)
      have t2 : k ^ e ≤ k ^ e * k ^ 2     := le_mul_of_one_le_right (by linarith) t1
      have hPowProductLeScaled : k ^ e * k ^ 2 ≤ 2 * κ * (k ^ e * k ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      exact t2.trans hPowProductLeScaled
    have hOneLeScaled : 1 ≤ 2 * κ * (k ^ e * k ^ 2) := hX.trans hDataZ
    have hZ2 := Real.self_le_rpow_of_one_le hOneLeScaled (by linarith : (1 : ℝ) ≤ 2 * κ)
    have hOneLeSixCSq : (1 : ℝ) ≤ 6 * c ^ 2 := by nlinarith
    have hpos : 0 ≤ (2 * κ * (k ^ e *     k ^ 2)) ^ (2 * κ) := by linarith
    nlinarith
  · have hhNonneg2 : 0 ≤ affineHeight2 W.j := HeightElimination2.affineHeight_nonneg _
    exact HeightElimination2.order_bound_of_log_height_bound N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX (by positivity) hdk hhNonneg2 h2 hIntegrableExp

theorem explicit_order_bound_of_isogeny_bound (hA : BoundedDegreeIsogenyOrderBound) (hIE : ExplicitIsogenyHeightBound) : BoundedDegreeExplicitOrderBound := by
  intro A B hA1 K _ _ hU W _ N hExpFactor hs
  exact hA A B isogenyHeightConstant isogenyHeightExponent hA1 (by unfold isogenyHeightConstant; exact one_le_pow₀ (by norm_num)) (by unfold isogenyHeightExponent; norm_num) hIE
    K hU W N hExpFactor hs

end CyclicIsogenyBounds.IsShiftInvariant.BoundedDegreeOrderAssembly

namespace CyclicIsogenyBounds.IsShiftInvariant

theorem bounded_degree_order_or_j_height : CyclicIsogenyBounds.BoundedDegreeOrderOrJHeight :=
  BoundedDegreeOrderAssembly.order_or_j_height_of_frame_bound CyclicIsogenyBounds.G.legendre_j_height_bound
    (BoundedDegreeOrderAssembly.large_order_frame_height_bound CyclicIsogenyBounds.F.two_torsion_field_degree_bound CyclicIsogenyBounds.G.weighted_radical_monotonicity CyclicIsogenyBounds.G.normalized_log_radical_formula CyclicIsogenyBounds.F.lambda_radical_bound
      (CyclicIsogenyBounds.ExplicitBoundsAndTwoVarietyInputs.lambda_discriminant_trichotomy CyclicIsogenyBounds.F.discriminant_prime_and_log_bounds))

theorem bounded_degree_isogeny_order_bound : CyclicIsogenyBounds.BoundedDegreeIsogenyOrderBound := BoundedDegreeOrderAssembly.order_bound_of_order_or_j_height bounded_degree_order_or_j_height

theorem bounded_degree_explicit_order_bound : CyclicIsogenyBounds.BoundedDegreeExplicitOrderBound := BoundedDegreeOrderAssembly.explicit_order_bound_of_isogeny_bound bounded_degree_isogeny_order_bound CyclicIsogenyBounds.ExplicitBoundsAndTwoVarietyInputs.explicit_isogeny_height_bound

end CyclicIsogenyBounds.IsShiftInvariant
