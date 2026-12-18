/- Reading edition
Provides power regroupings, further determinant minor permutation identities, an
alternating cross term relation, logarithmic derivative differences, and the binary
polynomial bound when all coordinate valuations are equal.
-/

import P.Arithmetic.T.TwistedPermutationInvariance

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem mul_pow_nine_regroup (y N : Γ) : y * N ^ 9 = N * y * (N * N * N * N) ^ 2 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem four_mul_eq_mul_cube (N : Γ) : N * N * N * N = N * N ^ 3 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem le_of_mul_le_mul_right_ne_zero3 {a b c : Γ} (h : a * c ≤ b * c) (hc : c ≠ 0) : a ≤ b := by
  have h2 := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem detMinor_one_eq (a c : Fin 4 → F) :
    deletedRowDerivativeMinor D a c 1 = Matrix.det !![a 0, D (a 0), c 0; a 2, D (a 2), c 2; a 3, D (a 3), c 3] := by
  unfold deletedRowDerivativeMinor; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem detMinor_swapPairs_zero (x y : Fin 4 → F) :
    deletedRowDerivativeMinor D ![x 1, x 0, x 3, x 2] ![y 1, y 0, y 3, y 2] 0 = -deletedRowDerivativeMinor D x y 1 := by
  rw [detMinor_zero_eq, detMinor_one_eq]; simp [Matrix.det_fin_three] <;> ring
theorem crossTerm_permute_one_zero (δ : F → F) (b : Fin 4 → F) : OcticBounds.scaledDeletedRowMinor D δ (OcticBounds.kleinFourPermute 1 b) 0 = -OcticBounds.scaledDeletedRowMinor D δ b 1 := by
  show 4 * deletedRowDerivativeMinor D ![b 1, b 0, b 3, b 2] (δ ∘ ![b 1, b 0, b 3, b 2]) 0 = -(4 * deletedRowDerivativeMinor D b (δ ∘ b) 1)
  rw [comp_vecCons_four δ b 1 0 3 2, detMinor_swapPairs_zero]; ring

theorem crossTerm_alternating_sum (δ : F → F) (a : Fin 4 → F) :
    a 0 * OcticBounds.scaledDeletedRowMinor D δ a 0 - a 1 * OcticBounds.scaledDeletedRowMinor D δ a 1 + a 2 * OcticBounds.scaledDeletedRowMinor D δ a 2 - a 3 * OcticBounds.scaledDeletedRowMinor D δ a 3 = 0 := by
  simp only [OcticBounds.scaledDeletedRowMinor]
  rw [detMinor_zero_eq, detMinor_one_eq, detMinor_two_eq, detMinor_three_eq]
  simp [Matrix.det_fin_three] <;> ring

theorem logDiff_eq (a : Fin 4 → F) {i j : Fin 4} (hi : a i ≠ 0) (hj : a j ≠ 0) :
    la D a i j = D (a j) / a j - D (a i) / a i := by
  unfold la derivativeBracket
  first
  | (field_simp; ring)
  | field_simp
  | (rw [div_sub_div _ _ hj hi]; congr 1 <;> ring)

theorem maxValuation_of_equal (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (h : ∀ i, w (c i) = N) : supCoordValuation w c = N := by
  apply le_antisymm
  · show (Finset.univ.sup fun i => w (c i)) ≤ N
    exact Finset.sup_le fun i _ => (h i).le
  · calc N = w (c 0) := (h 0).symm
      _ ≤ supCoordValuation w c := coord_valuation_le_max w c 0
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem binary_polynomial_bound [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h2 : w 2 < 1) (hz : ζ ^ 8 = -1) (s : OcticBounds.NondegenerateSolution D a) (hO : OcticBounds.IsSelectionBound D w δ a ζ X)
    (hu' : ∀ i, w (a i) = supCoordValuation w a) :
    OcticBounds.normalizedCubicMinorSup D w δ a ≤ normalizedBracketSup D w a ∧ normalizedBracketSup D w a ^ 2 = X ∧ w ((la D a 0 1 + la D a 2 3) ^ 2) ≤ w 2 * X := by
  obtain ⟨hc, -⟩ := exponential_decay_bound w δ h2 hz s hO
  obtain ⟨hnR, hxi, hNotSmall⟩ := hO
  have hnc : ¬ ∃ q, OcticBounds.firstPairMaxRatio w (OcticBounds.selectedColumn a ζ q) < 1 := fun ⟨q, h⟩ => hc q h
  unfold OcticBounds.selectedPrimaryBoundSquared at hxi
  rw [dif_neg hnR, dif_neg hnc] at hxi
  unfold OcticBounds.selectedSecondaryBound at hNotSmall
  rw [dif_neg hnR, dif_neg hnc] at hNotSmall
  have hX2 : max (normalizedBracketSup D w a) (OcticBounds.normalizedCubicMinorSup D w δ a) ^ 2 = X :=
    eq_of_pow_eq_pow two_ne_zero (by rw [← pow_mul]; exact hxi)
  obtain ⟨N, hNe⟩ : ∃ N, supCoordValuation w a = N := ⟨_, rfl⟩
  have hu : ∀ i, w (a i) = N := fun i => (hu' i).trans hNe
  have hN : N ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).2 (s.ne 0)
  have h0 := s.ne 0
  have h1 := s.ne 1
  have h2' := s.ne 2
  have h3 := s.ne 3
  have hwP : w (a 0 * a 1 * a 2 * a 3) = N * N * N * N := by simp only [map_mul, hu]
  have hNPowNe : N * N * N * N ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hN hN) hN) hN
  have hFrameBound : ∀ k, N * w (OcticBounds.firstChartExpression D δ (OcticBounds.kleinFourPermute k a)) ≤ w 2 * X := by
    intro k
    have hNormEq : ∀ i, w (OcticBounds.kleinFourPermute k a i) = N := by
      fin_cases k <;> intro i <;> fin_cases i <;> first | exact hu _ | simp [OcticBounds.kleinFourPermute, swapPairs3, hu]
    have hA := maxValuation_of_equal w _ N hNormEq
    have h := (Finset.le_sup (f := fun k => OcticBounds.chartBound5 D w δ (OcticBounds.kleinFourPermute k a)) (Finset.mem_univ k)).trans hNotSmall
    unfold OcticBounds.chartBound5 at h
    rw [if_pos (by rw [hA]; exact hNormEq 0), hA] at h
    exact h
  obtain ⟨E, hSupEq⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) = E := ⟨_, rfl⟩
  have hep : normalizedBracketSup D w a = E / N ^ 2 := by unfold normalizedBracketSup; rw [hSupEq, hNe]
  have hla : ∀ i j, w (la D a i j) ≤ normalizedBracketSup D w a := by
    intro i j
    have hMinorLe : w (derivativeBracket D a i j) ≤ E := by
      rw [← hSupEq]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (i, j))
    unfold la
    rw [map_div₀, map_mul, hu, hu, ← pow_two, hep]
    exact (div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN))).2 (by rw [div_mul_cancel₀ E (pow_ne_zero 2 hN)]; exact hMinorLe)
  have hj : ∀ k, w (a k * OcticBounds.scaledDeletedRowMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) = OcticBounds.normalizedCubicMinor D w δ a k := by
    intro k
    unfold OcticBounds.normalizedCubicMinor
    rw [map_div₀, map_mul, hu, hwP, hNe, four_mul_eq_mul_cube, mul_div_mul_left _ _ hN]
  have hTermLe : ∀ k, w (a k * OcticBounds.scaledDeletedRowMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ≤ OcticBounds.normalizedCubicMinorSup D w δ a := fun k => by
    rw [hj]; exact Finset.le_sup (f := OcticBounds.normalizedCubicMinor D w δ a) (Finset.mem_univ k)
  have hS : ∀ (k : Fin 4) (T : F), (a k * OcticBounds.scaledDeletedRowMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T =
      OcticBounds.firstChartExpression D δ (OcticBounds.kleinFourPermute k a) * a k ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 →
      w ((a k * OcticBounds.scaledDeletedRowMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) ≤ w 2 * X := by
    intro k T e
    rw [e, map_div₀, map_mul, map_pow, map_pow, hu, hwP]
    refine (div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hNPowNe))).2 ?_
    rw [mul_pow_nine_regroup]
    exact mul_le_mul' (hFrameBound k) le_rfl
  have e0 : (a 0 * OcticBounds.scaledDeletedRowMinor D δ a 0 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 1 3 * la D a 2 3 =
      OcticBounds.firstChartExpression D δ (OcticBounds.kleinFourPermute 0 a) * a 0 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show OcticBounds.firstChartExpression D δ (OcticBounds.kleinFourPermute 0 a) = (OcticBounds.scaledDeletedRowMinor D δ a 0 ^ 2 + a 1 * a 2 * derivativeBracket D a 1 3 * derivativeBracket D a 2 3) /
      a 0 ^ 7 from rfl]
    unfold la
    first | (field_simp; ring) | field_simp
  have e1 : (a 1 * OcticBounds.scaledDeletedRowMinor D δ a 1 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 0 2 * la D a 3 2 =
      OcticBounds.firstChartExpression D δ (OcticBounds.kleinFourPermute 1 a) * a 1 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show OcticBounds.firstChartExpression D δ (OcticBounds.kleinFourPermute 1 a) = (OcticBounds.scaledDeletedRowMinor D δ (OcticBounds.kleinFourPermute 1 a) 0 ^ 2 +
      a 0 * a 3 * derivativeBracket D a 0 2 * derivativeBracket D a 3 2) / a 1 ^ 7 from rfl, crossTerm_permute_one_zero D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have e2 : (a 2 * OcticBounds.scaledDeletedRowMinor D δ a 2 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 3 1 * la D a 0 1 =
      OcticBounds.firstChartExpression D δ (OcticBounds.kleinFourPermute 2 a) * a 2 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show OcticBounds.firstChartExpression D δ (OcticBounds.kleinFourPermute 2 a) = (OcticBounds.scaledDeletedRowMinor D δ (OcticBounds.kleinFourPermute 2 a) 0 ^ 2 +
      a 3 * a 0 * derivativeBracket D a 3 1 * derivativeBracket D a 0 1) / a 2 ^ 7 from rfl, crossTerm_permute_two D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have hIdentity : (a 3 * OcticBounds.scaledDeletedRowMinor D δ a 3 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 2 0 * la D a 1 0 =
      OcticBounds.firstChartExpression D δ (OcticBounds.kleinFourPermute 3 a) * a 3 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show OcticBounds.firstChartExpression D δ (OcticBounds.kleinFourPermute 3 a) = (OcticBounds.scaledDeletedRowMinor D δ (OcticBounds.kleinFourPermute 3 a) 0 ^ 2 +
      a 2 * a 1 * derivativeBracket D a 2 0 * derivativeBracket D a 1 0) / a 3 ^ 7 from rfl, crossTerm_permute_three D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have s0 := hS 0 _ e0
  have s1 := hS 1 _ e1
  have s2 := hS 2 _ e2
  have hS3 := hS 3 _ hIdentity
  have hjs : ∀ k, w (a k * OcticBounds.scaledDeletedRowMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 ≤ max (w 2 * X) (normalizedBracketSup D w a ^ 2) := by
    have g : ∀ (k : Fin 4) (T : F) (i j i' j' : Fin 4), T = la D a i j * la D a i' j' →
        w ((a k * OcticBounds.scaledDeletedRowMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) ≤ w 2 * X →
        w (a k * OcticBounds.scaledDeletedRowMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 ≤ max (w 2 * X) (normalizedBracketSup D w a ^ 2) := by
      intro k T i j i' j' hT hs
      rw [← map_pow]
      have e : (a k * OcticBounds.scaledDeletedRowMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 =
          ((a k * OcticBounds.scaledDeletedRowMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) - T := by ring
      rw [e]
      refine (w.map_sub _ _).trans (max_le_max hs ?_)
      rw [hT, map_mul, pow_two]
      exact mul_le_mul' (hla i j) (hla i' j')
    intro k
    fin_cases k
    · exact g 0 _ 1 3 2 3 rfl s0
    · exact g 1 _ 0 2 3 2 rfl s1
    · exact g 2 _ 3 1 0 1 rfl s2
    · exact g 3 _ 2 0 1 0 rfl hS3
  have hjm : OcticBounds.normalizedCubicMinorSup D w δ a ≤ normalizedBracketSup D w a := by
    by_contra hlt
    push_neg at hlt
    have hXEq : X = OcticBounds.normalizedCubicMinorSup D w δ a ^ 2 := by rw [← hX2, max_eq_right hlt.le]
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (OcticBounds.normalizedCubicMinor D w δ a)
    have hk' : w (a k * OcticBounds.scaledDeletedRowMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) = OcticBounds.normalizedCubicMinorSup D w δ a := by
      rw [hj]; exact hk.symm
    have hJk := hjs k
    rw [hk', ← hXEq] at hJk
    have hXNe : X ≠ 0 := by
      rw [hXEq]; exact pow_ne_zero 2 (ne_of_gt (lt_of_le_of_lt zero_le' hlt))
    have hTwoXLt : w 2 * X < X := by simpa using mul_lt_mul_right_of_ne_zero2 h2 hXNe
    have hSqLt : normalizedBracketSup D w a ^ 2 < X := by rw [hXEq]; exact pow_lt_pow_left₀ hlt zero_le' two_ne_zero
    exact absurd hJk (not_le.2 (max_lt hTwoXLt hSqLt))
  have hSqEq : normalizedBracketSup D w a ^ 2 = X := by rw [← hX2, max_eq_left hjm]
  refine ⟨hjm, hSqEq, ?_⟩
  have hx : ∀ i j, la D a i j = D (a j) / a j - D (a i) / a i := fun i j => logDiff_eq D a (s.ne i) (s.ne j)
  have hTermLe5 : ∀ k, w (a k * OcticBounds.scaledDeletedRowMinor D δ a k / (a 0 * a 1 * a 2 * a 3)) ≤ normalizedBracketSup D w a := fun k => (hTermLe k).trans hjm
  have hee : normalizedBracketSup D w a * normalizedBracketSup D w a = X := by rw [← pow_two]; exact hSqEq
  set P := a 0 * a 1 * a 2 * a 3 with hP
  set term0 := a 0 * OcticBounds.scaledDeletedRowMinor D δ a 0 / P with hj0
  set term1 := a 1 * OcticBounds.scaledDeletedRowMinor D δ a 1 / P with hj1
  set term2 := a 2 * OcticBounds.scaledDeletedRowMinor D δ a 2 / P with hj2
  set term3 := a 3 * OcticBounds.scaledDeletedRowMinor D δ a 3 / P with hTripleBound3
  have hrel : term0 - term1 + term2 - term3 = 0 := by
    rw [hj0, hj1, hj2, hTripleBound3]
    linear_combination (1 / P) * crossTerm_alternating_sum D δ a
  have hSumSq : (la D a 0 1 + la D a 2 3) ^ 2 =
      (term0 ^ 2 + la D a 1 3 * la D a 2 3) + (term1 ^ 2 + la D a 0 2 * la D a 3 2) -
      (term2 ^ 2 + la D a 3 1 * la D a 0 1) - (term3 ^ 2 + la D a 2 0 * la D a 1 0) -
      2 * (term0 * term1 - term2 * term3) + 2 * (la D a 0 1 * (la D a 0 1 - la D a 0 2 + la D a 0 3)) := by
    simp only [hx]
    linear_combination (-(term0 - term1 - term2 + term3)) * hrel
  rw [hSumSq]
  refine w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_add_le s0 s1) s2) hS3) ?_) ?_
  · rw [map_mul]
    refine mul_le_mul' le_rfl ((w.map_sub_le ?_ ?_).trans hee.le)
    · rw [map_mul]; exact mul_le_mul' (hTermLe5 0) (hTermLe5 1)
    · rw [map_mul]; exact mul_le_mul' (hTermLe5 2) (hTermLe5 3)
  · rw [map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, ← hee]
    exact mul_le_mul' (hla 0 1) (w.map_add_le (w.map_sub_le (hla 0 1) (hla 0 2)) (hla 0 3))

theorem binaryPolynomial_holds : Statement2.BalancedCaseBound := by
  intro K F _ _ _ _ D w δ a ζ X h2 hz s hO hu
  exact binary_polynomial_bound w δ h2 hz s hO hu

end
end ArithmeticCore.GaussNorm
