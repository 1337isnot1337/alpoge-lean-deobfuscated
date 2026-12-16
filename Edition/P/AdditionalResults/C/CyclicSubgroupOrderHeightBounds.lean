/- Reading edition
Bounds the order of a Galois-stable cyclic subgroup of a non-CM elliptic curve over a
number field by an explicit power of degree times height, and relates Legendre and
base-curve j-invariants.
-/

import Mathlib
import P.AdditionalResults.L.LegendreIsogenyGaloisInterfaces
import P.AdditionalResults.A.AuxiliaryPolynomialExistence
import P.AdditionalResults.P.PeriodMultiplicityDegreeEstimate
import P.AdditionalResults.S.StableSubgroupCubicFieldDescent
import P.AdditionalResults.A.AffineHeightEmbeddingInvariance
import P.AdditionalResults.L.LegendreCubicRootTupleHeight
import P.AdditionalResults.L.LegendreParameterHeightComparison

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.G.Iterate3

open CyclicIsogenyBounds CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.IsogenyHeightAssembly

noncomputable section

theorem cyclic_subgroup_order_bound : ModularUnlikelyIntersections.G.StableSubgroupOrderBound := by
  intro K _ _ W _ N l hReduction38 hno hst
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Nat.zero_le _
  obtain ⟨ι, Λ, hProductBound, K1, _, _, liftHom, l1, r, hLiftImageEq, hg, hThetaQuotientDerivCoords⟩ := bounded_degree_period_data K W N l hReduction38 hst hN
  have hInvariantEq : affineHeight2 l1 = affineHeight2 l := by
    rw [← affine_height_embedding_invariant K1 ℂ liftHom l1, hLiftImageEq, affine_height_embedding_invariant _ ℂ ι l]
  have hnn : 0 ≤ affineHeight2 l := affine_height_nonneg2 l
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have hFinrankRealLe : (Module.finrank ℚ K1 : ℝ) ≤ 36 * (Module.finrank ℚ K : ℝ) := by exact_mod_cast hThetaQuotientDerivCoords
  have hOneLeNReal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hLogNNonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hOneLeNReal
  have hLogSixMulN : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have hHeightAux := one_lt_log_six
  have hH : 26 ≤ 3 * affineHeight2 l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [hLogSixMulN]; nlinarith
  have hceil : 36000 * (Module.finrank ℚ K : ℝ) * (3 * affineHeight2 l + 26 * Real.log (6 * (N : ℝ))) ≤
      (isogenyHeightScale (Module.finrank ℚ K) (affineHeight2 l) N : ℝ) := Nat.le_ceil _
  have hLogEq11 : projective_height_properties l1 Λ.N = 3 * affineHeight2 l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [projective_height_properties, hInvariantEq, hProductBound]
  generalize hℓ : isogenyHeightScale (Module.finrank ℚ K) (affineHeight2 l) N = ℓ at hceil ⊢
  have hEllLargeReal : (46000 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
  have hEllLarge : 46000 ≤ ℓ := by exact_mod_cast hEllLargeReal
  have hScaledHeightLeEll : 1000 * (Module.finrank ℚ K1 : ℝ) * projective_height_properties l1 Λ.N ≤ ℓ := by
    rw [hLogEq11]; nlinarith
  have hNormalizedLogHeightLe : Height.logHeight (coefficientVector4 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ projective_height_properties l1 Λ.N := by
    have := legendre_root_tuple_height_bound (ι l) Λ K1 liftHom l1 r hLiftImageEq hg
    rw [hLogEq11]; rw [hProductBound, hInvariantEq] at this
    rw [hLogSixMulN]; linarith
  obtain ⟨F, hF0, hFBound, hFAux⟩ := exists_auxiliary_polynomial (ι l) Λ ℓ K1 liftHom l1 r hLiftImageEq hg hNormalizedLogHeightLe hScaledHeightLeEll hEllLarge
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h; simpa using h
  have hMapFNeZero : MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 := by
    intro h
    exact hF0 (MvPolynomial.map_injective _ hinj (h.trans (map_zero _).symm))
  have hMapFDegreeLt : ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < leftKer ℓ := by
    intro i
    refine lt_of_le_of_lt ?_ (hFBound i)
    exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
      MvPolynomial.monomial_le_degreeOf i (MvPolynomial.support_map_subset _ _ hm)
  have hLatticeEndomorphismInt : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n :=
    hno l hReduction38 ι Λ.L1 Λ.eval_L1
  have hDataZ := multiplicity_degree_bound (ι l) Λ (leftKer ℓ) (Compat ℓ) (multiplicity_threshold_lt_order ℓ (by omega)) _ hMapFNeZero hMapFDegreeLt hFAux hLatticeEndomorphismInt
  rw [hProductBound] at hDataZ
  exact hDataZ.trans (projectorPairDet_pow_le ℓ (by omega))

theorem cyclic_order_le_height_bound (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) (hno : ModularUnlikelyIntersections.G.HasNoExtraEndomorphisms W) (hst : HasStableCyclicSubgroup W N) :
    (N : ℝ) ≤ isogenyHeightConstant * ((Module.finrank ℚ K : ℝ) * (1 + affineHeight2 W.j)) ^ isogenyHeightExponent := by
  obtain ⟨l, hReduction38⟩ := HeightReduction.exists_legendre_parameter W
  have := HeightReduction.add_le_mul_of_le _ _ _ _ Module.finrank_pos (HeightReduction.affineHeight_nonneg _)
    (legendre_affine_height_le_j_add_ten K W l hReduction38) (cyclic_subgroup_order_bound K W N l hReduction38 hno hst)
  unfold isogenyHeightConstant isogenyHeightExponent
  exact this

theorem cyclic_order_uniform_bound : ModularUnlikelyIntersections.G.UniformStableSubgroupBound := by
  intro A B hA hU K _ _ W _ N hno hS
  have hc : (1 : ℝ) ≤ isogenyHeightConstant := by unfold isogenyHeightConstant; exact one_le_pow₀ (by norm_num)
  have hκ : (1 : ℝ) ≤ isogenyHeightExponent := by unfold isogenyHeightExponent; norm_num
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hThresholdLe : (1024 : ℝ) ≤ (isogenyBoundFactor A B (Module.finrank ℚ K) : ℝ) := by
    exact_mod_cast auxiliary_bound_ge_1024 hA B hd
  have hdk := CyclicIsogenyBounds.F.HeightElimination2.degree_le_auxiliary_bound hA B (Module.finrank ℚ K)
  have hNoAux := cyclic_order_le_height_bound K W N hno hS
  have hIsogenyBound := CyclicIsogenyBounds.ExplicitBoundsAndTwoVarietyInputs.order_or_j_height_bound A B hA hU K W N hS
  generalize isogenyHeightConstant = c at hc hNoAux ⊢
  generalize isogenyHeightExponent = κ at hκ hNoAux ⊢
  generalize k1_2 = e at hIsogenyBound ⊢
  set k : ℝ := (isogenyBoundFactor A B (Module.finrank ℚ K) : ℝ) with hk
  have hX : 1 ≤ k ^ e := one_le_pow₀ (by linarith)
  have hPowAddTwo : k ^ (e + 2) = k ^ e * k ^ 2 := pow_add _ _ _
  rw [hPowAddTwo]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rcases hIsogenyBound with h1 | h2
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
  · have hLogEq11 : 0 ≤ affineHeight2 W.j := CyclicIsogenyBounds.F.HeightElimination2.affineHeight_nonneg _
    exact CyclicIsogenyBounds.F.HeightElimination2.order_bound_of_log_height_bound N c κ k (k ^ e) _ _ hN' hc hκ (by linarith) hX
      (by positivity) hdk hLogEq11 h2 hNoAux

theorem legendre_j_eq_base_j : ModularUnlikelyIntersections.G.LegendreJInvariantMatches := by
  intro K _ _ W _ l' hReduction38
  obtain ⟨changeOfVariables, hChangeEq⟩ := hReduction38
  have e1 : (CyclicIsogenyBounds.legendreCurveAt l').c₄ = (↑changeOfVariables.u⁻¹ : AlgebraicClosure K) ^ 4 *
      algebraMap K (AlgebraicClosure K) W.c₄ := by
    rw [← hChangeEq, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_c₄]
  have e2 : (CyclicIsogenyBounds.legendreCurveAt l').Δ = (↑changeOfVariables.u⁻¹ : AlgebraicClosure K) ^ 12 *
      algebraMap K (AlgebraicClosure K) W.Δ := by
    rw [← hChangeEq, WeierstrassCurve.variableChange_Δ, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_Δ]
  have hu : (↑changeOfVariables.u⁻¹ : AlgebraicClosure K) ≠ 0 := Units.ne_zero _
  have hΔ : algebraMap K (AlgebraicClosure K) W.Δ ≠ 0 :=
    (map_ne_zero _).2 W.isUnit_Δ.ne_zero
  rw [e1, e2, WeierstrassCurve.j, map_mul, map_pow]
  simp only [Units.val_inv_eq_inv_val, map_inv₀, WeierstrassCurve.coe_Δ']
  field_simp

end

end ModularUnlikelyIntersections.G.Iterate3

namespace ModularUnlikelyIntersections.G

theorem legendre_j_statement_holds : LegendreJInvariantMatches := Iterate3.legendre_j_eq_base_j

theorem cyclic_order_statement_holds : StableSubgroupOrderBound := Iterate3.cyclic_subgroup_order_bound

theorem cyclic_uniform_statement_holds : UniformStableSubgroupBound := Iterate3.cyclic_order_uniform_bound

end ModularUnlikelyIntersections.G
