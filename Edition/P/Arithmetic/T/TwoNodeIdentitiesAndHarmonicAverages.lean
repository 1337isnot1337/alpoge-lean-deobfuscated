/- Reading edition
Derives two-node Gram and squared distance identities from successive level comparisons
and combines geometric and numerical estimates to bound the weighted average approximation
error.
-/

import P.Arithmetic.L.LevelInductionApproximationFrameworkPart2

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace twoNodeIdentitiesOfConsistency

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem inner_box_of_compatible (x y : X) : pairing2 x (x ⊞₂ y) = norm2 x ^ 2 + pairing2 x y := by
  rw [pairing2, normOf_box_sq, dist_self_box, pairing2]; ring

theorem dist_box_double_sq (x y : X) : dist (x ⊞₂ y) ((2 : ℝ≥0) • x) ^ 2 = dist x y ^ 2 := by
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner x y, normOf_box_sq, normOf_smul, inner_smul_right2, inner_comm (x ⊞₂ y) x,
      inner_box_of_compatible]
  push_cast; ring
end Cone

section Span
variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {Γ Δ : Type}

theorem indep_box_dist_sq_and_gram {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {a b : W.M.F} (ha : InFixedPolar a)
    (hb : InFixedPolar b)
    (hab : InFixedPolar (a ⊞₂ b)) (fa : Invariant2 Z a) (fb : Invariant2 Z b) {x x' y y' : W.M.F}
    (hx : x ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hx' : x' ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hy : Invariant2 Z' y) (hy' : Invariant2 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ pairing2 (x ⊞₂ y) (x' ⊞₂ y') =
        pairing2 x x' + pairing2 y y' := by
  obtain ⟨B, hB, hB'⟩ := h.exists_representative_of_blocks
  have flat := flat_subcone_two_generators a b
  refine (subcone_adapted_product_formulas (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ hx hx' (hy.isAdapted_of_localOffBlock hB')
      (hy'.isAdapted_of_localOffBlock hB')).imp_right And.left
  rintro _ ⟨c, d, rfl⟩
  exact ⟨polar_weighted_box ha hb hab (fun q hq =>
      ⟨ha.gram_eq_zero_of_finite_support (fa.finitely_supported h.1) hq, hb.gram_eq_zero_of_finite_support (fb.finitely_supported h.1) hq⟩) c d,
    (on_closed_subcone B).1.box _ ((on_closed_subcone B).1.smul c _ (fa.on hB)) _ ((on_closed_subcone B).1.smul d _ (fb.on hB))⟩
end Span

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n j : ℕ} {η l : ℝ}

omit [Fact p.Prime] in
theorem nondegenerate_neg_second_line_zero {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 E₁ E₂)) :
    Uniform2 (pair2 (fun ω => -E₂ ω) (linearCombo E₁ E₂ 0)) := by
  have := Locality.uniform_comp_equiv h
    { toFun := fun q => (-q.2, q.1), invFun := fun q => (q.2, -q.1),
      left_inv := fun q => by simp, right_inv := fun q => by simp }
  convert this using 1
  funext ω
  simp [linearCombo, pair2]

theorem nondegenerate_line_neg_one_pairs {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 E₁ E₂)) :
    Uniform2 (pair2 E₂ (linearCombo E₁ E₂ (-1))) ∧ Uniform2 (pair2 (linearCombo E₁ E₂ 0) (linearCombo E₁ E₂ (-1))) := by
  obtain ⟨hNondegenerate11, secondVolume, ind⟩ := uniform_pair_iff.1 (WeightedStepFiberCompatibility.nondegenerate_line_point_pair h (-1))
  obtain ⟨hIndepLeft, indA⟩ := EquivariantIndependence.shift secondVolume ind.symm fun c => c
  have e : (fun ω => E₂ ω + linearCombo E₁ E₂ (-1) ω) = linearCombo E₁ E₂ 0 := funext fun ω => by simp [linearCombo]
  rw [e] at hIndepLeft indA
  exact ⟨uniform_pair_iff.2 ⟨secondVolume, hNondegenerate11, ind.symm⟩, uniform_pair_iff.2 ⟨hIndepLeft, hNondegenerate11, indA⟩⟩

variable (T : TowerConstants2 W n l η)

theorem two_node_sum_eq_scaled_level_sum (hj : j < n) (hle : Le (T.G j) (T.G (j + 1)))
    (hU : EquivariantPolarFamily fun E => T.G (j + 1) E ⊞₂ T.G j E)
    (hSumLeSelf : Le (fun E => T.G (j + 1) E ⊞₂ T.G j E) fun E => T.G (j + 1) E ⊞₂ T.G j E)
    {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) (σ : ℤ) :
    joinedRays T j E₁ E₂ 0 ⊞₂ joinedRays T j E₁ E₂ (-1) =
      lowerScaleNN η l • ((T.G (j + 1) (linearCombo E₁ E₂ σ) ⊞₂ T.G j (linearCombo E₁ E₂ σ)) ⊞₂
              (T.G (j + 1) E₂ ⊞₂ T.G j E₂)) := by
  set U : (SampleDomain → ZMod (p ^ n)) → W.M.F := fun E => T.G (j + 1) E ⊞₂ T.G j E
  set A := linearCombo E₁ E₂ 0
  set B := linearCombo E₁ E₂ (-1)
  obtain ⟨pairWitness, hAB⟩ := nondegenerate_line_neg_one_pairs hE
  obtain ⟨u₁, secondVolume, -⟩ := uniform_pair_iff.1 hE
  obtain ⟨hIndepLeft, hNondegenerate11, hAIndepB⟩ := uniform_pair_iff.1 hAB
  have h₀ : T.G (j + 1) A ⊞₂ T.G j E₂ = T.G (j + 1) A ⊞₂ T.G j B := by
    have := hle _ _ (nondegenerate_neg_second_line_zero hE)
    rw [T.G_neg_eq j hj.le E₂ secondVolume] at this
    rw [box_comm, ← this, box_comm]
    congr 2
    funext ω
    simp [B, linearCombo]; ring
  have h₁ : T.G (j + 1) B ⊞₂ T.G j E₂ = T.G (j + 1) B ⊞₂ T.G j A := by
    have := hle _ _ pairWitness
    rw [box_comm, ← this, box_comm]
    congr 2
    funext ω
    simp [A, linearCombo]
  have h₂ := (indep_product_formulas hAIndepB ((T.G_equivariant (j + 1) hj).inFixedPolar A hIndepLeft) ((T.G_equivariant j hj.le).inFixedPolar A hIndepLeft)
      (hU.inFixedPolar A hIndepLeft)
    ((T.G_equivariant (j + 1) hj).eqv.invariant_of_uniform hIndepLeft) ((T.G_equivariant j hj.le).eqv.invariant_of_uniform hIndepLeft) ((T.G_equivariant j hj.le).eqv.invariant_of_uniform hNondegenerate11)
    ((T.G_equivariant (j + 1) hj).eqv.invariant_of_uniform hNondegenerate11)).2.2
  have h₃ : U A ⊞₂ U B = U E₂ ⊞₂ U B := by
    rw [← hSumLeSelf _ _ pairWitness]
    congr 2
    funext ω
    simp [A, linearCombo]
  have step : ∀ t : ℤ, U (linearCombo E₁ E₂ (t + 1)) ⊞₂ U E₂ = U (linearCombo E₁ E₂ t) ⊞₂ U E₂ := fun t => by
    rw [← hSumLeSelf _ _ (WeightedStepFiberCompatibility.nondegenerate_line_point_pair hE t)]
    congr 2
    funext ω
    simp [linearCombo]; ring
  have shift : ∀ m : ℤ, U (linearCombo E₁ E₂ (σ + m)) ⊞₂ U E₂ = U (linearCombo E₁ E₂ σ) ⊞₂ U E₂ := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [← add_assoc, step, ih]
    | pred m ih => rw [← ih, ← step, show σ + (-(m : ℤ) - 1) + 1 = σ + -(m : ℤ) by ring]
  have hσ := shift (-1 - σ)
  rw [add_sub_cancel] at hσ
  simp only [joinedRays, LevelStepLifting.shiftedStep, LevelStepLifting.levelStep_one]
  rw [← smul_box, h₀, h₁, box_comm (T.G (j + 1) B), h₂, box_comm (T.G j B)]
  change lowerScaleNN η l • (U A ⊞₂ U B) = lowerScaleNN η l • (U (linearCombo E₁ E₂ σ) ⊞₂ U E₂)
  rw [h₃, box_comm, hσ]
end Tower

end twoNodeIdentitiesOfConsistency

theorem two_point_identities : twoNodeIdentitiesOfConsistency := by
  unfold twoNodeIdentitiesOfConsistency twoNodeIdentities
  intro cons p _ _ target3 n j η l S E₁ E₂ σ hSigma hSigmaAux hj hE
  obtain ⟨hle, hU, hSumLeSelf⟩ := cons S hSigma hSigmaAux hj
  obtain ⟨hNondegLeft, secondVolume, iL⟩ := uniform_pair_iff.1 (WeightedStepFiberCompatibility.nondegenerate_line_point_pair hE σ)
  rw [twoNodeIdentitiesOfConsistency.two_node_sum_eq_scaled_level_sum S.T hj hle hU hSumLeSelf hE σ]
  simp only [joinedRays, LevelStepLifting.shiftedStep, LevelStepLifting.levelStep_one]
  have hlo : 0 ≤ lo η l := by
    rw [lo]; nlinarith [hSigma.eta_lt_quarter, hSigma.two_le_l, hSigma.eta_pos]
  have hw : 0 ≤ windowLogWidth η := by linarith [hSigma.windowLogWidth_bounds.1, hSigma.eta_pos]
  have hN : ((lowerScaleNN η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ hlo
  have hNextNode := (S.T.G_norm_sq_and_gaussian_moments (j + 1) hj _ hNondegLeft).1
  have nb := (S.T.G_norm_sq_and_gaussian_moments j hj.le _ hNondegLeft).1
  have n₀ := (S.T.G_norm_sq_and_gaussian_moments j hj.le _ secondVolume).1
  have n₁ := (S.T.G_norm_sq_and_gaussian_moments (j + 1) hj _ secondVolume).1
  have hDistSqEq : dist (S.T.G j (linearCombo E₁ E₂ σ)) (S.T.G (j + 1) (linearCombo E₁ E₂ σ)) ^ 2 = windowLogWidth η := by
    simpa [geodesicPoint] using (S.T.growth_geodesic_moments_and_bounds j hj 0 ⟨le_rfl, zero_le_one⟩ _ hNondegLeft).2.2
  have d₀ : dist (S.T.G j E₂) (S.T.G (j + 1) E₂) ^ 2 = windowLogWidth η := by
    simpa [geodesicPoint] using (S.T.growth_geodesic_moments_and_bounds j hj 0 ⟨le_rfl, zero_le_one⟩ _ secondVolume).2.2
  have span := fun x x' y y' : S.W.M.F => twoNodeIdentitiesOfConsistency.indep_box_dist_sq_and_gram (x := x) (x' := x') (y := y)
      (y' := y') iL ((S.T.G_equivariant (j + 1) hj).inFixedPolar _ hNondegLeft) ((S.T.G_equivariant j hj.le).inFixedPolar _ hNondegLeft)
    (hU.inFixedPolar _ hNondegLeft) ((S.T.G_equivariant (j + 1) hj).eqv.invariant_of_uniform hNondegLeft) ((S.T.G_equivariant j hj.le).eqv.invariant_of_uniform hNondegLeft)
  have f₀ := (S.T.G_equivariant j hj.le).eqv.invariant_of_uniform secondVolume
  have fU := hU.eqv.invariant_of_uniform secondVolume
  have hq : lineNorm η l j ^ 2 = lo η l ^ 2 * ((2 * j + 1) * windowLogWidth η) := by
    rw [lineNorm, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [inner_smul_smul, (span _ _ _ _ ⟨1, 0, by simp⟩ ⟨1, 1, by simp⟩ f₀ fU).2, twoNodeIdentitiesOfConsistency.inner_box_of_compatible,
      box_comm (S.T.G (j + 1) E₂), twoNodeIdentitiesOfConsistency.inner_box_of_compatible, pairing2, pairing2, hN, hq, hNextNode, nb, n₀, n₁, dist_comm,
          hDistSqEq, d₀]
    push_cast
    ring
  · rw [smul_smul (2 : ℝ≥0) (lowerScaleNN η l), mul_comm (2 : ℝ≥0), ← smul_smul, MetricCone.dist_smul_smul, smul_box,
        mul_pow,
      (span _ _ _ _ ⟨1, 1, by simp⟩ ⟨2, 0, by simp⟩ fU ((stabilizer_fixed_closed_subcone E₂).1.smul 2 _ f₀)).1,
          twoNodeIdentitiesOfConsistency.dist_box_double_sq,
      box_comm (S.T.G (j + 1) E₂), twoNodeIdentitiesOfConsistency.dist_box_double_sq, hN, dist_comm, hDistSqEq, d₀]
    ring
end ArithmeticCore.E.Lifting6

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open AuxiliaryTheory.PrimeCoordinates.LevelStepLifting (negatedNodeIndex)

namespace harmonicLevelEstimate

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem norm_le_norm_add_dist (x y : X) : norm2 x ≤ norm2 y + dist x y := by
  unfold norm2
  linarith [dist_triangle x y 0]

variable [CompleteCATZeroSpace X]

theorem dist_sq_smul_box_le (h q V : X) (W : ℝ≥0) :
    dist h (W • q ⊞₂ V) ^ 2 ≤ dist h V ^ 2 - 2 * W * pairing2 h q + W ^ 2 * norm2 q ^ 2 + 2 * W * pairing2
        q V := by
  have h₁ := inner_add_le_inner_box h (W • q) V
  rw [inner_smul_right2] at h₁
  have h₂ := normOf_box_sq (W • q) V
  rw [normOf_smul, inner_smul_left2, mul_pow] at h₂
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, h₂]
  linarith

theorem norm_box_le_add (x y : X) {ν : ℝ} (hν : 0 ≤ ν) (hx : norm2 x = ν) (hy : norm2 y = ν) : norm2 (x ⊞₂ y) ≤
    2 * ν := by
  have h₁ := normOf_box_sq x y
  have h₂ := (le_abs_self _).trans (abs_inner_le_norm_mul_norm x y)
  rw [hx, hy] at h₁ h₂
  nlinarith [normOf_nonneg (x ⊞₂ y)]

end Cone

theorem le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem reciprocal_and_scale_bounds {t u L K : ℝ} (ht : 10 ^ 6 ≤ t) (htu : t * u = 1) (hK : t ^ 7 ≤ K)
    (hK' : K ≤ t ^ 7 + 1)
    (hL : t ^ 20 / 2 ≤ L) : 0 < u ∧ u ≤ 1 ∧ 1 ≤ K * u ^ 7 ∧ 10 ^ 6 ≤ K ∧ 44 * K ≤ L * u ^ 3 ∧
        44 * K ≤ L * u := by
  have hOneLeT : (1 : ℝ) ≤ t := by linarith
  have hu0 : 0 < u := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have h7 : t ≤ t ^ 7 := by simpa using pow_le_pow_right₀ hOneLeT (show 1 ≤ 7 by norm_num)
  have htLePowTen : t ≤ t ^ 10 := by simpa using pow_le_pow_right₀ hOneLeT (show 1 ≤ 10 by norm_num)
  have hKu : 1 ≤ K * u ^ 7 := by
    have := mul_le_mul_of_nonneg_right hK (pow_nonneg hu0.le 7)
    rwa [← mul_pow, htu, one_pow] at this
  have hKLeLCube : 44 * K ≤ L * u ^ 3 := by
    have e : t ^ 20 * u ^ 3 = t ^ 7 * t ^ 10 := by
      rw [show t ^ 20 = t ^ 7 * t ^ 10 * t ^ 3 by ring, mul_assoc, ← mul_pow, htu, one_pow, mul_one]
    have := mul_le_mul_of_nonneg_right hL (pow_nonneg hu0.le 3)
    have hSeventhPowerBound : 88 * t ^ 7 ≤ t ^ 7 * t ^ 10 / 2 := by nlinarith
    nlinarith
  have hu3 : u ^ 3 ≤ u := by nlinarith [pow_pos hu0 2]
  have hNonnegL : 0 ≤ L := by nlinarith [pow_pos hu0 3]
  exact ⟨hu0, hu1, hKu, by linarith, hKLeLCube, hKLeLCube.trans (mul_le_mul_of_nonneg_left hu3 hNonnegL)⟩

theorem weighted_pairing_lower_bound {u L K ν D μ S gamma2 weightedPairing normValue2 : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hK : 10 ^ 6 ≤ K)
    (hM3 : 44 * K ≤ L * u ^ 3) (hM : 44 * K ≤ L * u) (hHalfLe7 : L * u / 2 ≤ ν) (hNuLeL : ν ≤ L)
    (hD0 : 0 ≤ D)
    (hD : D ≤ 2 * (L * u) ^ 2) (hμ : ν - 3 * u ≤ μ) (hS : (2 + K / 2) * ν - (K + 2) * (6 * u) ≤ S)
    (hγ : μ * (S - D / (ν - 1)) ≤ gamma2) (hq : gamma2 - weightedPairing ≤ normValue2 * (3 * u)) (hNormUpper2 : normValue2 ≤ (2 + K / 2) * ν) :
    (2 + K / 2) * ν ^ 2 - D - L ^ 2 * u ^ 4 ≤ weightedPairing := by
  set M := L * u with hMDef
  set δ := D / (ν - 1) with hδ
  have hTwoLeNu : 2 ≤ ν := by nlinarith
  have hNuDeltaEq : ν * δ = D + δ := by
    rw [hδ]
    field_simp [show ν - 1 ≠ 0 by linarith]
    ring
  have hDeltaNonneg : 0 ≤ δ := div_nonneg hD0 (by linarith)
  have hDeltaLeEightM : δ ≤ 8 * M := by
    rw [hδ, div_le_iff₀ (by linarith)]
    nlinarith
  set k := 2 + K / 2 with hk
  set B := k * ν - (K + 2) * (6 * u) - δ with hB
  have hB0 : 0 ≤ B := by
    have h1 : K * M / 4 ≤ k * ν := by nlinarith
    have h2 : (K + 2) * (6 * u) ≤ 18 * K := by nlinarith
    nlinarith
  have hBLeKNu : B ≤ k * ν := by nlinarith
  have hμ0 : 0 ≤ μ := by nlinarith
  have e1 : μ * B ≤ gamma2 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hμ0) hγ
  have e2 : (ν - 3 * u) * B ≤ μ * B := mul_le_mul_of_nonneg_right hμ hB0
  have hScaledBound9 : 3 * u * B ≤ 3 * u * (k * ν) := mul_le_mul_of_nonneg_left hBLeKNu (by linarith)
  have hScaledBLe : normValue2 * (3 * u) ≤ k * ν * (3 * u) := mul_le_mul_of_nonneg_right hNormUpper2 (by linarith)
  have hScaledNuLe : (K + 2) * (6 * u) * ν ≤ (K + 2) * (6 * u) * L :=
      mul_le_mul_of_nonneg_left hNuLeL (by positivity)
  have hkTermLe : 6 * u * k * ν ≤ 6 * u * k * L := mul_le_mul_of_nonneg_left hNuLeL (by positivity)
  have hKMLeLCubeM : 44 * K * M ≤ L * u ^ 3 * M := mul_le_mul_of_nonneg_right hM3 (by linarith)
  have hLCubeMEq : L * u ^ 3 * M = L ^ 2 * u ^ 4 := by rw [hMDef]; ring
  have hSumLeKM : (K + 2) * (6 * u) * L + 8 * M + 6 * u * k * L ≤ 44 * K * M := by
    rw [hk, hMDef]
    nlinarith [mul_pos hu0 (show 0 < L by nlinarith)]
  have expand : (ν - 3 * u) * B = k * ν ^ 2 - (K + 2) * (6 * u) * ν - (D + δ) - 3 * u * B := by
    rw [← hNuDeltaEq, hB]; ring
  nlinarith

theorem normalized_error_sum_bound {t u L K A B : ℝ} (ht : 0 < t) (hu : u = t⁻¹) (hKu : 1 ≤ K * u ^ 7) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hA : A ^ 2 ≤ 2 * (K / 2) * (2 * L ^ 2 * u ^ 4))
    (hB : B ^ 2 ≤ 2 * L ^ 2 * u ^ 2) :
    (2 + K / 2)⁻¹ * (A + B) ≤ 3 * L * (u ^ 5 / √t + u ^ 8) := by
  have hu0 : 0 < u := hu ▸ inv_pos.2 ht
  have hs : (u ^ 5 / √t) ^ 2 = u ^ 11 := by
    rw [div_pow, Real.sq_sqrt ht.le, div_eq_mul_inv, ← hu]; ring
  have hs0 : 0 ≤ u ^ 5 / √t := by positivity
  set W := K / 2 with hW
  have hHalfLeWPow : 1 / 2 ≤ W * u ^ 7 := by rw [hW]; linarith
  have hWNonneg : 0 ≤ W := by positivity
  have hA' : A ≤ (2 + W) * (3 * L * (u ^ 5 / √t)) := by
    refine le_of_sq_le_sq_nonneg (by positivity) (hA.trans ?_)
    rw [mul_pow, mul_pow, hs]
    have h1 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h2 : 2 * W * (2 * L ^ 2 * u ^ 4) ≤ 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) := by
      have := mul_le_mul_of_nonneg_left hHalfLeWPow (show 0 ≤ 9 * L ^ 2 * u ^ 4 * W by positivity)
      nlinarith [sq_nonneg L, pow_pos hu0 4]
    have h3 : 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) = W ^ 2 * (3 * L) ^ 2 * u ^ 11 := by ring
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (3 * L) ^ 2 * u ^ 11 by positivity)
    nlinarith
  have hB' : B ≤ (2 + W) * (3 * L * u ^ 8) := by
    refine le_of_sq_le_sq_nonneg (by positivity) (hB.trans ?_)
    have h1 : 1 / 4 ≤ (W * u ^ 7) ^ 2 := by nlinarith
    have h2 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 9 * L ^ 2 * u ^ 2 by positivity)
    have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 9 * L ^ 2 * u ^ 16 by positivity)
    nlinarith [sq_nonneg L, pow_pos hu0 2]
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem scale_bounds_of_harmonicBalance {p n j : ℕ} {t η l : ℝ} (hR : HarmonicBalance p n t η l) (hj : j < n) :
    0 < t⁻¹ ∧ t⁻¹ ≤ 1 / 2 ∧ 1 ≤ (ceilSeventhPower t : ℝ) * t⁻¹ ^ 7 ∧ 10 ^ 6 ≤ (ceilSeventhPower t : ℝ) ∧
    44 * (ceilSeventhPower t : ℝ) ≤ lo η l * t⁻¹ ^ 3 ∧ 44 * (ceilSeventhPower t : ℝ) ≤ lo η l * t⁻¹ ∧ 0 ≤ lo η l ∧
    lo η l * t⁻¹ / 2 ≤ lineNorm η l j ∧ lineNorm η l j ≤ lo η l ∧ 0 ≤ scaleGapProduct η l ∧
    scaleGapProduct η l ≤ lo η l ^ 2 * windowLogWidth η + lo η l ^ 2 * t⁻¹ ^ 4 ∧ scaleGapProduct η l ≤
        2 * (lo η l * t⁻¹) ^ 2 ∧
    windowLogWidth η ≤ t⁻¹ ^ 2 ∧ ceilSeventhPower t + 2 ≤ p := by
  have hWindowBounds : LevelStepLifting.WindowScaleBounds η l := LevelStepLifting.windowScaleBounds_of_lt_quarter hR.par.eta_pos hR.par.eta_lt_quarter (by linarith [hR.par.two_le_l])
  have htPos : (0 : ℝ) < t := by linarith [hR.hundred_le_lam]
  have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ htPos.ne'
  have hPowLeCeil : t ^ 7 ≤ (ceilSeventhPower t : ℝ) := Nat.le_ceil _
  have hCeilLePowAddOne : (ceilSeventhPower t : ℝ) ≤ t ^ 7 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hHalfPowLeLo : t ^ 20 / 2 ≤ lo η l := le_trans (by linarith [hR.pow]) hWindowBounds.lamLower
  obtain ⟨hu0, hu1, hKu, hK, hM3, hM⟩ := reciprocal_and_scale_bounds hR.hundred_le_lam htu hPowLeCeil hCeilLePowAddOne hHalfPowLeLo
  have hu2 : t⁻¹ ≤ 1 / 2 := by nlinarith [hR.hundred_le_lam]
  have hw0 : t⁻¹ ^ 2 / 2 ≤ windowLogWidth η := by
    calc t⁻¹ ^ 2 / 2 = η / 2 := by rw [hR.width]
      _ ≤ windowLogWidth η := hWindowBounds.hLowerLe
  have hw1 : windowLogWidth η ≤ t⁻¹ ^ 2 := by
    calc windowLogWidth η ≤ η := hWindowBounds.windowLogWidth_le
      _ = t⁻¹ ^ 2 := hR.width
  have hNonnegL : 0 ≤ lo η l := by nlinarith [pow_pos hu0 3]
  have hHalfInvLeSqrt : t⁻¹ / 2 ≤ √((2 * j + 1) * windowLogWidth η) :=
      Real.le_sqrt_of_sq_le (by nlinarith [pow_pos hu0 2])
  have hSqrtLeOne : √((2 * j + 1) * windowLogWidth η) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hOrderLeTwoT : 2 * (j : ℝ) + 1 ≤ 2 * t := by linarith [hR.order]
    have := mul_le_mul hOrderLeTwoT hw1 (by linarith) (by linarith)
    nlinarith
  have hHalfLe7 : lo η l * t⁻¹ / 2 ≤ lineNorm η l j := by
    have := mul_le_mul_of_nonneg_left hHalfInvLeSqrt hNonnegL
    rw [lineNorm]
    linarith
  have hNuLeL : lineNorm η l j ≤ lo η l := by
    have := mul_le_mul_of_nonneg_left hSqrtLeOne hNonnegL
    rw [lineNorm]
    linarith
  have hD0 : 0 ≤ scaleGapProduct η l := by
    have : 0 ≤ upperWindow η l - lo η l := by unfold upperWindow lo; nlinarith [hR.par.eta_pos, hR.par.two_le_l]
    exact mul_nonneg hNonnegL this
  have hDUpper : scaleGapProduct η l ≤ lo η l ^ 2 * windowLogWidth η + lo η l ^ 2 * t⁻¹ ^ 4 := by
    have h₁ := mul_le_mul_of_nonneg_left hWindowBounds.len hNonnegL
    have h₂ : η * windowLogWidth η ≤ t⁻¹ ^ 4 := by
      have e : η * windowLogWidth η = t⁻¹ ^ 2 * windowLogWidth η := congrArg (· * windowLogWidth η) hR.width
      rw [e]
      nlinarith [pow_pos hu0 2]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (lo η l))
    rw [scaleGapProduct]
    nlinarith
  have hD : scaleGapProduct η l ≤ 2 * (lo η l * t⁻¹) ^ 2 := by
    have : lo η l ^ 2 * windowLogWidth η ≤ lo η l ^ 2 * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)
    have : lo η l ^ 2 * t⁻¹ ^ 4 ≤ lo η l ^ 2 * t⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hu0 2]) (sq_nonneg _)
    nlinarith
  have hKAddTwoLeP : ceilSeventhPower t + 2 ≤ p := by
    have hPowSevenLePowTwenty : t ^ 7 ≤ t ^ 20 := pow_le_pow_right₀ (by linarith [hR.hundred_le_lam]) (by norm_num)
    have h3 : (3 : ℝ) ≤ t ^ 7 := by linarith
    have : (ceilSeventhPower t : ℝ) + 2 ≤ p := by linarith [hR.pow, hR.par.lp]
    exact_mod_cast this
  exact ⟨hu0, hu2, hKu, hK, hM3, hM, hNonnegL, hHalfLe7, hNuLeL, hD0, hDUpper, hD, hw1, hKAddTwoLeP⟩

end harmonicLevelEstimate

open harmonicLevelEstimate in
theorem normalized_average_distance : harmonicLevelEstimate := by
  intro hT hH stepCount hSectionProperties hPairing p _ _ target3 n j t η l S E₁ E₂ σ hR hF hj hE
  obtain ⟨hu0, hu2, hKu, hK, hM3, hM, hNonnegL, hHalfLe7, hNuLeL, hD0, hDUpper, hD, hw1, hKAddTwoLeP⟩ := scale_bounds_of_harmonicBalance hR hj
  have htPos : (0 : ℝ) < t := by linarith [hR.hundred_le_lam]
  have hu1 : t⁻¹ ≤ 1 := by linarith
  set ν := lineNorm η l j with hν
  have hTwoLeNu : 2 ≤ ν := by nlinarith
  set q := joinedRays S.T j E₁ E₂ with hq
  have hSection := (hSectionProperties S hR hj hE).1
  obtain ⟨γ, μ, hγ⟩ := hT hR hTwoLeNu hSection
  have hThreeDiv : 3 / t = 3 * t⁻¹ := div_eq_mul_inv _ _
  have hμ : ν - 3 * t⁻¹ ≤ μ := by
    have := norm_le_norm_add_dist (q σ) (γ σ)
    rw [(hSection σ).1, (hγ σ).1, dist_comm] at this
    linarith [(hγ σ).2.1]
  set a : Fin (ceilSeventhPower t + 2) → S.W.M.F := fun v => exists_rounded_average v • q (negatedNodeIndex _ v) with ha
  have hCoordZero : ∀ v, (a v).firstMoment = 0 := fun v => by
    simp only [ha]
    rw [Filtration2.firstMoment_smul, (hSection _).2.1, mul_zero]
  have hMarginLower : ∀ v : Fin (ceilSeventhPower t + 2),
      (if (v : ℕ) < 2 then ν - 6 * t⁻¹ else ν / 2 - 6 * t⁻¹) ≤ μ - dist (a v) (γ (negatedNodeIndex _ v)) := by
    intro v
    have hGammaAtBranch := hγ (negatedNodeIndex _ v)
    have hqv := (hSection (negatedNodeIndex _ v)).1
    simp only [ha, exists_rounded_average]
    split_ifs with hWitness
    · rw [one_smul, dist_comm]
      linarith [hGammaAtBranch.2.1]
    · have hh := hH (γ (negatedNodeIndex _ v)) (q (negatedNodeIndex _ v)) (3 / t) ν (by rw [dist_comm]; exact hGammaAtBranch.2.1)
          (by linarith)
        (by rw [hGammaAtBranch.1]; linarith)
      rw [hqv, hGammaAtBranch.1] at hh
      have : (3 / t) ^ 2 / ν ≤ 6 * t⁻¹ := by
        rw [div_le_iff₀ (by linarith), hThreeDiv]
        nlinarith
      linarith
  have hsum : (2 + (ceilSeventhPower t : ℝ) / 2) * ν - ((ceilSeventhPower t : ℝ) + 2) * (6 * t⁻¹) ≤
      ∑ v, (μ - dist (a v) (γ (negatedNodeIndex _ v))) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v _ => hMarginLower v)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have two := stepCount a (ν / 2) σ hKAddTwoLeP fun v hWitness => by
    simp only [ha, exists_rounded_average, show ¬ (v : ℕ) < 2 by omega, ite_false]
    rw [normOf_smul, (hSection _).1]
    norm_num
    linarith
  have hV : a 0 ⊞₂ a 1 = q 0 ⊞₂ q (-1) := by simp [ha, exists_rounded_average, negatedNodeIndex]
  rw [hV] at two
  set V := q 0 ⊞₂ q (-1) with hVDef
  obtain ⟨hPairingLeft, hPairingRight⟩ := hPairing S σ hR.par hF hj hE
  have hNormBound : norm2 V ≤ 2 * ν := norm_box_le_add _ _ (by linarith) (hSection 0).1 (hSection (-1)).1
  obtain ⟨h, hh⟩ : ∃ h, h = fiberInterpInt p (negatedNodeIndex (ceilSeventhPower t + 2)) a σ := ⟨_, rfl⟩
  rw [← hh] at two
  rw [← hh]
  have hNormUpper2 : norm2 h ≤ (2 + (ceilSeventhPower t : ℝ) / 2) * ν := by
    have := norm_le_norm_add_dist h V
    linarith
  have hIq : pairing2 h (γ σ) - pairing2 h (q σ) ≤ norm2 h * (3 * t⁻¹) :=
    (inner_sub_le_norm_mul_dist h (γ σ) (q σ)).trans (mul_le_mul_of_nonneg_left (hThreeDiv ▸ (hγ σ).2.1) (normOf_nonneg h))
  have hGammaAtA := (hγ σ).2.2 a hCoordZero
  rw [← hh] at hGammaAtA
  have hip := weighted_pairing_lower_bound hu0 hu1 hK hM3 hM hHalfLe7 hNuLeL hD0 hD hμ hsum hGammaAtA hIq hNormUpper2
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0, W = (ceilSeventhPower t : ℝ≥0) / 2 := ⟨_, rfl⟩
  have hWr : (W : ℝ) = (ceilSeventhPower t : ℝ) / 2 := by rw [hW]; push_cast; ring
  have hLayoutSizeEq2 : total_layout_size_le t = W + 2 := by rw [hW, total_layout_size_le, add_comm]
  have hA := dist_sq_smul_box_le h (q σ) V W
  rw [(hSection σ).1, hPairingLeft, hWr] at hA
  have hA' : dist h (W • q σ ⊞₂ V) ^ 2 ≤ 2 * ((ceilSeventhPower t : ℝ) / 2) * (2 * lo η l ^ 2 * t⁻¹ ^ 4) := by
    have e1 := mul_le_mul_of_nonneg_left hip (show 0 ≤ (ceilSeventhPower t : ℝ) / 2 by positivity)
    have e2 : dist h V ^ 2 ≤ ((ceilSeventhPower t : ℝ) / 2 * ν) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (by linarith) 2
    have hScaledBound9 := mul_le_mul_of_nonneg_left hDUpper (show 0 ≤ (ceilSeventhPower t : ℝ) / 2 by positivity)
    linarith
  have hB : dist V ((2 : ℝ≥0) • q σ) ^ 2 ≤ 2 * lo η l ^ 2 * t⁻¹ ^ 2 := by
    rw [hPairingRight]
    linarith [mul_le_mul_of_nonneg_left hw1 (sq_nonneg (lo η l))]
  have hLayoutSizePos : (0 : ℝ) < total_layout_size_le t := by rw [hLayoutSizeEq2]; push_cast; positivity
  have hLayoutSizeEq : ((total_layout_size_le t : ℝ≥0) : ℝ) = 2 + (ceilSeventhPower t : ℝ) / 2 := by
    rw [hLayoutSizeEq2]; push_cast; rw [hWr]; ring
  have hdist : dist h (total_layout_size_le t • q σ) ≤ dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ) := by
    rw [hLayoutSizeEq2, ← smul_box_smul_same]
    refine (dist_triangle _ (W • q σ ⊞₂ V) _).trans (add_le_add le_rfl ?_)
    simpa using dist_box_le_add_dist (W • q σ) V (W • q σ) ((2 : ℝ≥0) • q σ)
  calc dist ((total_layout_size_le t)⁻¹ • h) (q σ) = ((total_layout_size_le t)⁻¹ : ℝ≥0) * dist h (total_layout_size_le t • q σ) := by
        conv_lhs => rw [← inv_smul_smul₀ (NNReal.coe_pos.1 hLayoutSizePos).ne' (q σ)]
        rw [MetricCone.dist_smul_smul]
    _ ≤ ((total_layout_size_le t)⁻¹ : ℝ≥0) * (dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ)) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
    _ ≤ 3 * lo η l * (inductionError t + t⁻¹ ^ 8) := by
        rw [NNReal.coe_inv, hLayoutSizeEq, inductionError]
        exact normalized_error_sum_bound htPos rfl hKu (by positivity) hNonnegL hA' hB

end ArithmeticCore.E.Lifting6

end

end
