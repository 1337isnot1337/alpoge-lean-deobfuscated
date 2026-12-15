/- Reading edition
Studies the partial inversion of a Siegel matrix in its first coordinate, showing it
preserves symmetry, has order four, and is realized by an element of the level-M group
when 4 divides M.
-/

module
public import P.AbelianHeights.P.PartialInversionJacobianPart2
public import P.AbelianHeights.T.ThetaPartialInversionTransform
public import P.AbelianHeights.T.ThetaChartAlgebraAndReductionActions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

private theorem partialInversion_isSymm {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ.IsSymm) :
    (partialInversionMatrix τ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · rfl
  · simp [partialInversionMatrix, hj, hτ.apply 0 j]
  · simp [partialInversionMatrix, hi, hτ.apply 0 i]
  · simp only [partialInversionMatrix, of_apply, hi, hj, ite_false]
    rw [hτ.apply i j, hτ.apply 0 i, hτ.apply 0 j]
    ring

private theorem corner_ne_zero_of_siegel {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : sourceSiegel τ) : τ 0 0 ≠ 0 := by
  intro h
  have hpos := hτ.2.diag_pos (i := 0)
  simp [h] at hpos

private theorem source_siegel_partial_inversion {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : sourceSiegel τ) :
    sourceSiegel (partialInversionMatrix τ) := by
  rw [← mobius_partialInversion (corner_ne_zero_of_siegel hτ)]
  exact symplecticMobius_mem_siegel partialInversionSymplectic_mem hτ

private theorem partialInversionFactor_ne_zero {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : sourceSiegel τ) :
    partialInversionFactor τ ≠ 0 := by
  rw [partialInversionFactor, Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (corner_ne_zero_of_siegel hτ))

private theorem partialInversion_twice {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    partialInversionMatrix (partialInversionMatrix τ) = of fun i j =>
      if i = 0 then (if j = 0 then τ 0 0 else -τ 0 j) else if j = 0 then -τ i 0 else τ i j := by
  ext i j
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · simp [partialInversionMatrix]
  · simp [partialInversionMatrix, hj]
    field_simp
  · simp [partialInversionMatrix, hi]
    field_simp
  · simp [partialInversionMatrix, hi, hj]
    field_simp
    ring

private theorem partialInversion_four_times {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    partialInversionMatrix (partialInversionMatrix (partialInversionMatrix (partialInversionMatrix τ))) = τ := by
  rw [partialInversion_twice h, partialInversion_twice (by simpa using h)]
  ext i j
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [hj]
  · simp [hi]
  · simp [hi, hj]

private theorem discriminantTwistRoot_pow {M : ℕ} (hM : M ≠ 0) : thetaRootOfUnity M ^ (6 * M ^ 2) = -I := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have h : ((6 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = Real.pi * I + Real.pi / 2 * I := by
    push_cast
    field_simp
    ring
  rw [thetaRootOfUnity, ← Complex.exp_nat_mul, h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

private theorem partialInversionFactor_sq (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    partialInversionFactor τ ^ 2 = (-I * τ 0 0)⁻¹ := by
  have h : ((2 : ℕ) : ℂ) * -(1 / 2 : ℂ) = -1 := by norm_num
  rw [partialInversionFactor, ← Complex.cpow_nat_mul, h, Complex.cpow_neg_one]

private theorem corner_inv_eq_factor_sq (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (τ 0 0)⁻¹ = -I * partialInversionFactor τ ^ 2 := by
  rw [partialInversionFactor_sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr I_ne_zero), one_mul]

private theorem partialInversionVector_det (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (Matrix.of fun j k => partialInversionVector τ (Pi.single j 1) k).det = (τ 0 0)⁻¹ := by
  rw [det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [partialInversionVector, Fin.succ_ne_zero]
  · intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      simp at hij
    have hji : j ≠ i := ne_of_lt hij
    simp [partialInversionVector, Pi.single_apply, hji, Ne.symm hi]

theorem exists_level_element_acting_as_partial_inversion {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) :
    ∃ Γ : ThetaChartTransformation (g + 1) M, ∀ τ, Γ.act τ = partialInversionMatrix τ := by
  have : NeZero M := ⟨hM.ne'⟩
  have h2 : 2 ∣ M := (Nat.dvd_of_mod_eq_zero (by norm_num : 4 % 2 = 0)).trans h4
  obtain ⟨e, he⟩ := thetaConstant_partialInversion (g := g) (M := M)
  have hsymm : ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, τ.IsSymm → (partialInversionMatrix τ).IsSymm :=
    fun τ hτ => partialInversion_isSymm hτ
  refine ⟨{
    map := reducedChartAction partialInversionMatrix partialInversionFactor
    contDiffOn := reducedChartAction_contDiffOn
    mapsTo := fun x hx => by
      show sourceSiegel (symmetricMatrixOfCoordinates (reducedChartAction partialInversionMatrix partialInversionFactor x))
      rw [evaluation_matrix_reduced_action hsymm]
      exact source_siegel_partial_inversion hx
    surjOn := fun y hy => by
      have hy' : sourceSiegel (symmetricMatrixOfCoordinates y) := hy
      have hσ : sourceSiegel (partialInversionMatrix (partialInversionMatrix (partialInversionMatrix (symmetricMatrixOfCoordinates y)))) :=
        source_siegel_partial_inversion (source_siegel_partial_inversion (source_siegel_partial_inversion hy'))
      obtain ⟨x, hx2, hxn⟩ := exists_siegelChart_point hσ
        (y none / partialInversionFactor (partialInversionMatrix (partialInversionMatrix (partialInversionMatrix (symmetricMatrixOfCoordinates y)))))
      refine ⟨x.1, x.2, funext fun o => ?_⟩
      cases o with
      | none =>
        rw [reduced_chart_action_none, hx2, hxn, div_mul_cancel₀ _ (partialInversionFactor_ne_zero hσ)]
      | some p =>
        have hm : symmetricMatrixOfCoordinates (reducedChartAction partialInversionMatrix partialInversionFactor x.1) = symmetricMatrixOfCoordinates y := by
          rw [evaluation_matrix_reduced_action hsymm, hx2, partialInversion_four_times (corner_ne_zero_of_siegel hy')]
        exact congrFun (symmetricMatrixOfCoords_injective hm) p
    act := partialInversionMatrix
    factor := partialInversionFactor
    map_eq2 := fun x => evaluation_matrix_reduced_action hsymm _ x.1
    map_none := fun x => reduced_chart_action_none _ _ x.1
    hNeZero40 := fun _ hτ => partialInversionFactor_ne_zero hτ
    perm := partialInversionCharPerm M
    perm3 := partialInversionCharPerm 2
    exponent := e
    slope2 := 6 * M ^ 2 * (g + 2)
    offset3 := 6 * M ^ 2
    preservesMembership := fun _ _ h => matchesHalfLevel_partialInversion h4 h
    preservesRelation := fun _ _ h => sameParity_partialInversion h2 h
    hPerm3 := fun τ hτ a => by
      rw [thetaConstant, thetaConstant, theta_eq_weightedTheta_zero, theta_eq_weightedTheta_zero]
      exact (he τ hτ a).1
    gradientDet_eq_det_mul := fun τ hτ E => ?_
    fderiv_eq2 := fun x => by
      rw [det_fderiv_reducedChartAction, pow_mul, discriminantTwistRoot_pow hM.ne'] }, fun _ => rfl⟩
  set G : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
    Matrix.of fun i k => weightedThetaSeries2 {k} M (partialInversionMatrix τ) 0 (partialInversionCharPerm M (E i))
  set L : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := Matrix.of fun j k => partialInversionVector τ (Pi.single j 1) k
  have hrows : (Matrix.of fun i j => weightedThetaSeries2 {j} M τ 0 (E i)) =
      Matrix.of fun i j => (thetaRootOfUnity M ^ e (E i) * partialInversionFactor τ) * (G * Lᵀ) i j := by
    ext i j
    rw [of_apply, (he τ hτ (E i)).2 j, of_apply, Matrix.mul_apply]
    simp only [G, L, of_apply, transpose_apply, mul_comm]
  have hProdEq : ∏ i, (thetaRootOfUnity M ^ e (E i) * partialInversionFactor τ) =
      thetaRootOfUnity M ^ (∑ i, e (E i)) * partialInversionFactor τ ^ (g + 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hG : G.det = gradientThetaDet M (partialInversionMatrix τ) (partialInversionCharPerm M ∘ E) := rfl
  rw [gradientThetaDet, hrows, det_mul_column, hProdEq, det_mul, det_transpose, ← hG,
    partialInversionVector_det, corner_inv_eq_factor_sq, ← discriminantTwistRoot_pow hM.ne']
  ring

end ArithmeticCore.AbelianHeights2
