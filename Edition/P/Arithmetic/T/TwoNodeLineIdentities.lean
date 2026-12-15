/- Reading edition
Derives exact Gram and squared distance formulas for the sum of line values at zero and
minus one from consistency of adjacent levels.
-/

import P.Arithmetic.L.LevelInductionApproximationFramework
import P.PrimeCoordinates.I.IndependenceAndGridBoundaryShifts

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace twoNodeIdentitiesOfConsistency

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem inner_box_of_compatible (x y : X) : pairing2 x (x ⊞₂ y) = norm2 x ^ 2 + pairing2 x y := by
  rw [pairing2, normOf_box_sq, dist_self_box, pairing2]; ring

theorem dist_box_double_sq (x y : X) : dist (x ⊞₂ y) ((2 : ℝ≥0) • x) ^ 2 = dist x y ^ 2 := by
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner x y, normOf_box_sq, normOf_smul, inner_smul_right2, inner_comm (x ⊞₂ y) x, inner_box_of_compatible]
  push_cast; ring
end Cone

section Span
variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {Γ Δ : Type}

theorem indep_box_dist_sq_and_gram {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {a b : W.M.F} (ha : InFixedPolar a) (hb : InFixedPolar b)
    (hab : InFixedPolar (a ⊞₂ b)) (fa : Invariant2 Z a) (fb : Invariant2 Z b) {x x' y y' : W.M.F}
    (hx : x ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b}) (hx' : x' ∈ {u | ∃ c d : ℝ≥0, u = c • a ⊞₂ d • b})
    (hy : Invariant2 Z' y) (hy' : Invariant2 Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧ pairing2 (x ⊞₂ y) (x' ⊞₂ y') = pairing2 x x' + pairing2 y y' := by
  obtain ⟨B, hB, hB'⟩ := h.exists_representative_of_blocks
  have flat := flat_subcone_two_generators a b
  refine (subcone_adapted_product_formulas (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ hx hx' (hy.agreeOff hB') (hy'.agreeOff hB')).imp_right And.left
  rintro _ ⟨c, d, rfl⟩
  exact ⟨polar_weighted_box ha hb hab (fun q hq => ⟨ha.gram_eq_zero_of_finite_support (fa.finitely_supported h.1) hq, hb.gram_eq_zero_of_finite_support (fb.finitely_supported h.1) hq⟩) c d,
    (on_closed_subcone B).1.box _ ((on_closed_subcone B).1.smul c _ (fa.on hB)) _ ((on_closed_subcone B).1.smul d _ (fb.on hB))⟩
end Span

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n j : ℕ} {η l : ℝ}

omit [Fact p.Prime] in
theorem nondegenerate_neg_second_line_zero {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 E₁ E₂)) :
    Uniform2 (pair2 (fun ω => -E₂ ω) (linearCombo E₁ E₂ 0)) := by
  have := Locality.nondegenerate_comp_equiv h
    { toFun := fun q => (-q.2, q.1), invFun := fun q => (q.2, -q.1),
      left_inv := fun q => by simp, right_inv := fun q => by simp }
  convert this using 1
  funext ω
  simp [linearCombo, pair2]

theorem nondegenerate_line_neg_one_pairs {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 E₁ E₂)) :
    Uniform2 (pair2 E₂ (linearCombo E₁ E₂ (-1))) ∧ Uniform2 (pair2 (linearCombo E₁ E₂ 0) (linearCombo E₁ E₂ (-1))) := by
  obtain ⟨hNondegenerate11, secondVolume, ind⟩ := nondegenerate_pair_iff.1 (WeightedStepFiberCompatibility.nondegenerate_line_point_pair h (-1))
  obtain ⟨hIndepLeft, indA⟩ := EquivariantIndependence.shift secondVolume ind.symm fun c => c
  have e : (fun ω => E₂ ω + linearCombo E₁ E₂ (-1) ω) = linearCombo E₁ E₂ 0 := funext fun ω => by simp [linearCombo]
  rw [e] at hIndepLeft indA
  exact ⟨nondegenerate_pair_iff.2 ⟨secondVolume, hNondegenerate11, ind.symm⟩, nondegenerate_pair_iff.2 ⟨hIndepLeft, hNondegenerate11, indA⟩⟩

variable (T : TowerConstants2 W n l η)

theorem two_node_sum_eq_scaled_level_sum (hj : j < n) (hle : Le (T.G j) (T.G (j + 1)))
    (hU : EquivariantPolarFamily fun E => T.G (j + 1) E ⊞₂ T.G j E)
    (hSumLeSelf : Le (fun E => T.G (j + 1) E ⊞₂ T.G j E) fun E => T.G (j + 1) E ⊞₂ T.G j E)
    {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) (σ : ℤ) :
    joinedRays T j E₁ E₂ 0 ⊞₂ joinedRays T j E₁ E₂ (-1) =
      lowerScaleNN η l • ((T.G (j + 1) (linearCombo E₁ E₂ σ) ⊞₂ T.G j (linearCombo E₁ E₂ σ)) ⊞₂ (T.G (j + 1) E₂ ⊞₂ T.G j E₂)) := by
  set U : (SampleDomain → ZMod (p ^ n)) → W.M.F := fun E => T.G (j + 1) E ⊞₂ T.G j E
  set A := linearCombo E₁ E₂ 0
  set B := linearCombo E₁ E₂ (-1)
  obtain ⟨pairWitness, hAB⟩ := nondegenerate_line_neg_one_pairs hE
  obtain ⟨u₁, secondVolume, -⟩ := nondegenerate_pair_iff.1 hE
  obtain ⟨hIndepLeft, hNondegenerate11, hAIndepB⟩ := nondegenerate_pair_iff.1 hAB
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
  have h₂ := (indep_product_formulas hAIndepB ((T.up_symmetric (j + 1) hj).outputNode A hIndepLeft) ((T.up_symmetric j hj.le).outputNode A hIndepLeft) (hU.outputNode A hIndepLeft)
    ((T.up_symmetric (j + 1) hj).eqv.perm_apply_eq_of_fixes_torsion hIndepLeft) ((T.up_symmetric j hj.le).eqv.perm_apply_eq_of_fixes_torsion hIndepLeft) ((T.up_symmetric j hj.le).eqv.perm_apply_eq_of_fixes_torsion hNondegenerate11)
    ((T.up_symmetric (j + 1) hj).eqv.perm_apply_eq_of_fixes_torsion hNondegenerate11)).2.2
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
  simp only [joinedRays, LevelStepLifting.component2, LevelStepLifting.levelStep_one]
  rw [← smul_box, h₀, h₁, box_comm (T.G (j + 1) B), h₂, box_comm (T.G j B)]
  change lowerScaleNN η l • (U A ⊞₂ U B) = lowerScaleNN η l • (U (linearCombo E₁ E₂ σ) ⊞₂ U E₂)
  rw [h₃, box_comm, hσ]
end Tower

end twoNodeIdentitiesOfConsistency

theorem two_point_identities : twoNodeIdentitiesOfConsistency := by
  unfold twoNodeIdentitiesOfConsistency twoNodeIdentities
  intro cons p _ _ hPrimeAux n j η l S E₁ E₂ σ hSigma hSigmaAux hj hE
  obtain ⟨hle, hU, hSumLeSelf⟩ := cons S hSigma hSigmaAux hj
  obtain ⟨hNondegLeft, secondVolume, iL⟩ := nondegenerate_pair_iff.1 (WeightedStepFiberCompatibility.nondegenerate_line_point_pair hE σ)
  rw [twoNodeIdentitiesOfConsistency.two_node_sum_eq_scaled_level_sum S.T hj hle hU hSumLeSelf hE σ]
  simp only [joinedRays, LevelStepLifting.component2, LevelStepLifting.levelStep_one]
  have hlo : 0 ≤ lo η l := by
    rw [lo]; nlinarith [hSigma.eta_lt_quarter, hSigma.routing_lower_bound, hSigma.hEtaNonneg3]
  have hw : 0 ≤ dyadicScale η := by linarith [hSigma.variance_le_two.1, hSigma.hEtaNonneg3]
  have hN : ((lowerScaleNN η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ hlo
  have hNextNode := (S.T.G_norm_sq_and_gaussian_moments (j + 1) hj _ hNondegLeft).1
  have nb := (S.T.G_norm_sq_and_gaussian_moments j hj.le _ hNondegLeft).1
  have n₀ := (S.T.G_norm_sq_and_gaussian_moments j hj.le _ secondVolume).1
  have n₁ := (S.T.G_norm_sq_and_gaussian_moments (j + 1) hj _ secondVolume).1
  have hDistSqEq : dist (S.T.G j (linearCombo E₁ E₂ σ)) (S.T.G (j + 1) (linearCombo E₁ E₂ σ)) ^ 2 = dyadicScale η := by
    simpa [geodesicPoint] using (S.T.growth_geodesic_moments_and_bounds j hj 0 ⟨le_rfl, zero_le_one⟩ _ hNondegLeft).2.2
  have d₀ : dist (S.T.G j E₂) (S.T.G (j + 1) E₂) ^ 2 = dyadicScale η := by
    simpa [geodesicPoint] using (S.T.growth_geodesic_moments_and_bounds j hj 0 ⟨le_rfl, zero_le_one⟩ _ secondVolume).2.2
  have span := fun x x' y y' : S.W.M.F => twoNodeIdentitiesOfConsistency.indep_box_dist_sq_and_gram (x := x) (x' := x') (y := y) (y' := y') iL ((S.T.up_symmetric (j + 1) hj).outputNode _ hNondegLeft) ((S.T.up_symmetric j hj.le).outputNode _ hNondegLeft)
    (hU.outputNode _ hNondegLeft) ((S.T.up_symmetric (j + 1) hj).eqv.perm_apply_eq_of_fixes_torsion hNondegLeft) ((S.T.up_symmetric j hj.le).eqv.perm_apply_eq_of_fixes_torsion hNondegLeft)
  have f₀ := (S.T.up_symmetric j hj.le).eqv.perm_apply_eq_of_fixes_torsion secondVolume
  have fU := hU.eqv.perm_apply_eq_of_fixes_torsion secondVolume
  have hq : lineNorm η l j ^ 2 = lo η l ^ 2 * ((2 * j + 1) * dyadicScale η) := by
    rw [lineNorm, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [inner_smul_smul, (span _ _ _ _ ⟨1, 0, by simp⟩ ⟨1, 1, by simp⟩ f₀ fU).2, twoNodeIdentitiesOfConsistency.inner_box_of_compatible,
      box_comm (S.T.G (j + 1) E₂), twoNodeIdentitiesOfConsistency.inner_box_of_compatible, pairing2, pairing2, hN, hq, hNextNode, nb, n₀, n₁, dist_comm, hDistSqEq, d₀]
    push_cast
    ring
  · rw [smul_smul (2 : ℝ≥0) (lowerScaleNN η l), mul_comm (2 : ℝ≥0), ← smul_smul, MetricCone.dist_smul_smul, smul_box, mul_pow,
      (span _ _ _ _ ⟨1, 1, by simp⟩ ⟨2, 0, by simp⟩ fU ((stabilizer_fixed_closed_subcone E₂).1.smul 2 _ f₀)).1, twoNodeIdentitiesOfConsistency.dist_box_double_sq,
      box_comm (S.T.G (j + 1) E₂), twoNodeIdentitiesOfConsistency.dist_box_double_sq, hN, dist_comm, hDistSqEq, d₀]
    ring
end ArithmeticCore.E.PrimeLifting
