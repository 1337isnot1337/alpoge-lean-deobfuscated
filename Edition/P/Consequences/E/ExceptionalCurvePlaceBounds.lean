/- Reading edition
Bounds the number of places where curve coordinates or differentiation fail to be regular,
and where a nonzero represented function has zero residue or excessive height.
-/

module
public import P.Consequences.D.DerivationAtRegularCurvePlaces
public import P.Consequences.S.SylvesterCofactorHeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.CurveHeightComparison
open ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}

lemma bad_place_count_le_growth_iterate (hG : Good G) (g : ℕ) :
    (1 + g + 2 * g * g) * (2 * g) ≤ G^[6] g := by
  have h1 : (1 + g + 2 * g * g) * (2 * g) ≤ (g + 2) ^ (g + 2) := by
    rcases Nat.lt_or_ge g 2 with hg | hg
    · interval_cases g <;> norm_num
    · calc (1 + g + 2 * g * g) * (2 * g) = 4 * g ^ 3 + 2 * g ^ 2 + 2 * g := by ring
        _ ≤ g ^ 4 + 8 * g ^ 3 + 24 * g ^ 2 + 32 * g + 16 := by
          nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
        _ = (g + 2) ^ 4 := by ring
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : G g ≤ G^[6] g := by
    simpa using (growth_closure_properties_hold G hG).2.2.2.1 1 6 g g (by norm_num) le_rfl
  exact h1.trans ((hG.2 g).trans h2)

omit [NumberField F] in
lemma degree_le_derivative {P : F[X][X]} {g : ℕ} (hP : DegreeLe2 P g) :
    DegreeLe2 (derivative P) g := by
  refine ⟨(natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hP.1), fun i => ?_⟩
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((i : F[X]) + 1).natDegree = 0 := by
    rw [← Nat.cast_succ]; exact natDegree_natCast _
  rw [this, add_zero]
  exact hP.2 _

lemma encard_irregular_places_le (hV : PlaceResidueProperties) (hG : Good G) {P : F[X][X]} {t y : K} {g : ℕ}
    (hM : importedIsModel P t y) (hP : DegreeLe2 P g) {D : Derivation F K K} (hD : D t = 1) :
    {O : points2 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ G^[6] g := by
  classical
  obtain ⟨hfin, hrank⟩ := importedIsModel.finite_dimensional_and_finrank_eq_degree hM
  have hStepError := hM.transcendental
  have hP0 : P ≠ 0 := by
    intro h
    have := hM.natDegree_pos
    simp [h] at this
  have hCoeffAux2 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hLeadDeg3 : P.leadingCoeff.natDegree ≤ g := hP.2 _
  obtain ⟨V, R, hSizePos2, hDegR, hLocal26⟩ :=
    exists_bounded_degree_eval_multiple hM hP (degree_le_derivative hP) (model_derivative_eval_ne_zero2 hM)
  have hNondeg : evalBivariate5 t y (V * derivative P) = evalBivariate5 t y (C R) := by
    simpa [evalBivariate5, eval₂_mul, eval₂_C] using hLocal26
  have hsub : {O : points2 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)} ⊆
      ({O : points2 F K | t ∉ O.1} ∪ {O | P.leadingCoeff.eval (residueValue O t) = 0}) ∪
        {O | R.eval (residueValue O t) = 0} := by
    intro O hO
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hO ⊢
    by_cases htMemO : t ∈ O.1
    swap
    · exact Or.inl (Or.inl htMemO)
    by_cases hl : P.leadingCoeff.eval (residueValue O t) = 0
    · exact Or.inl (Or.inr hl)
    have hY5 : y ∈ O.1 := y_mem_of_leading_coeff_ne_zero hV hM htMemO hl
    refine Or.inr ?_
    by_contra hR2
    apply hO
    refine ⟨htMemO, hY5, derivation_mem_of_derivative_unit hV hM hD htMemO hY5 fun hs => hR2 ?_⟩
    have e1 := (chart_eval_mem_and_value hV htMemO hY5 (V * derivative P)).2
    have e2 := (chart_eval_mem_and_value hV htMemO hY5 (C R)).2
    have e3 := (chart_eval_mem_and_value hV htMemO hY5 (derivative P)).2
    calc R.eval (residueValue O t) = (C R).evalEval (residueValue O t) (residueValue O y) := by rw [evalEval_C]
      _ = residueValue O (evalBivariate5 t y (C R)) := e2.symm
      _ = residueValue O (evalBivariate5 t y (V * derivative P)) := by rw [hNondeg]
      _ = (V * derivative P).evalEval (residueValue O t) (residueValue O y) := e1
      _ = V.evalEval (residueValue O t) (residueValue O y) *
          (derivative P).evalEval (residueValue O t) (residueValue O y) := evalEval_mul _   _ _ _
      _ = 0 := by rw [← e3, hs, mul_zero]
  have hn : finrank F⟮t⟯ K ≤ g := by rw [hrank]; exact hP.1
  have hCount : 2 * finrank F⟮t⟯ K + P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) +
      R.natDegree * (2 * finrank F⟮t⟯ K) ≤ G^[6] g := by
    refine le_trans ?_ (bad_place_count_le_growth_iterate hG g)
    have e : 2 * finrank F⟮t⟯ K + P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) +
        R.natDegree * (2 * finrank F⟮t⟯ K) =
        (1 + P.leadingCoeff.natDegree + R.natDegree) * (2 * finrank F⟮t⟯ K) := by ring
    rw [e]
    exact Nat.mul_le_mul (add_le_add (add_le_add le_rfl hLeadDeg3) hDegR) (Nat.mul_le_mul_left 2 hn)
  have h1 := encard_parameter_poles_le hV hStepError hfin
  have h2 := encard_poly_value_zeros_le hV hStepError hfin hCoeffAux2
  have h3 := encard_poly_value_zeros_le hV hStepError hfin hSizePos2
  refine (Set.encard_le_encard hsub).trans ?_
  refine (Set.encard_union_le _ _).trans ?_
  refine (add_le_add (Set.encard_union_le _ _) h3).trans ?_
  refine (add_le_add (add_le_add h1 h2) le_rfl).trans ?_
  rw [← Nat.cast_add, ← Nat.cast_add]
  exact ENat.natCast_le_natCast.mpr hCount

lemma value_mul_of_mem3 (hV : PlaceResidueProperties) {O : points2 F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : residueValue O (x * z) = residueValue O x * residueValue O z := by
  obtain ⟨φ, hφ, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  simpa using h

lemma cubic_bound_le_growth_iterate (hG : Good G) (g : ℕ) : 8 * (g + 1) ^ 3 ≤ G^[6] g := by
  have hmono : G^[2] g ≤ G^[6] g := (growth_closure_properties_hold G hG).2.2.2.1 2 6 g g (by norm_num) le_rfl
  have h2 : G^[2] g = G (G g) := rfl
  have hGLePow := hG.2 (G g)
  have hgGrowth := hG.2 g
  have hGrowthLe3 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
  have h4 : g + 4 ≤ G g + 2 := by omega
  have e1 : (g + 4) ^ 4 ≤ (g + 4) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have e2 : (g + 4) ^ (G g + 2) ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left h4 _
  have e3 : 8 * (g + 1) ^ 3 ≤ (g + 4) ^ 4 := by nlinarith [sq_nonneg (g + 1), sq_nonneg (g + 4)]
  omega

lemma encard_zero_or_large_height_le (hV : PlaceResidueProperties) (hG : Good G) {P : F[X][X]} {t y : K} {g : ℕ}
    {H : ℝ} (hM : importedIsModel P t y) (hP : DegreeLe2 P g) (hPointMem2 : height2 P ≤ H) {a : K}
    (ha : DegreeCompatible F t y g H a) (ha0 : a ≠ 0) :
    {O : points2 F K | residueValue O a = 0 ∨
      G^[6] g * (1 + H + ht (residueValue O t) + ht (residueValue O y)) < ht (residueValue O a)}.encard ≤ G^[6] g := by
  classical
  obtain ⟨A, B, hB0, hAConditions, hBAux, hAH, hB8, hrep⟩ := ha
  have hH : 0 ≤ H := (height_nonneg_and_coeff_ht_le P 0 0).1.trans hPointMem2
  obtain ⟨hfin, hrank⟩ := importedIsModel.finite_dimensional_and_finrank_eq_degree hM
  have hng : finrank F⟮t⟯ K ≤ g := hrank ▸ hP.1
  have hStepError := hM.transcendental
  have hBt : aeval t B ≠ 0 := fun h => hStepError ⟨B, hB0, h⟩
  have hCB : evalBivariate5 t y (C B) = aeval t B := by simp [evalBivariate5]
  have hExpansion3 : aeval t B * a = evalBivariate5 t y A := hrep
  have hNonneg : evalBivariate5 t y A ≠ 0 := by rw [← hExpansion3]; exact mul_ne_zero hBt ha0
  obtain ⟨V, R, hSizePos2, hRAux, hLocal26⟩ := exists_bounded_degree_eval_multiple hM hP hAConditions hNonneg
  have hEval6 : evalBivariate5 t y (C R) = aeval t R := by simp [evalBivariate5]
  have hP0 : P ≠ 0 := by
    intro h
    have := hM.natDegree_pos
    simp [h] at this
  have hCoeffAux2 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hLeadCoeffDeg : P.leadingCoeff.natDegree ≤ g := hP.2 _
  have hA : DegreeHeightBound2 A g H := ⟨hAConditions, hAH⟩
  have hBs : DegreeHeightBound2 (C B) g H := size_bound_C hBAux hB8 hH
  have hEightLe := cubic_bound_le_growth_iterate hG g
  have hsub : {O : points2 F K | residueValue O a = 0 ∨
      G^[6] g * (1 + H + ht (residueValue O t) + ht (residueValue O y)) < ht (residueValue O a)} ⊆
      ({O | t ∉ O.1} ∪ {O | P.leadingCoeff.eval (residueValue O t) = 0}) ∪
      ({O | B.eval (residueValue O t) = 0} ∪ {O | R.eval (residueValue O t) = 0}) := by
    intro O hO
    by_cases htMemO : t ∈ O.1
    swap
    · exact Or.inl (Or.inl htMemO)
    by_cases hlc : P.leadingCoeff.eval (residueValue O t) = 0
    · exact Or.inl (Or.inr hlc)
    by_cases hMatVec : B.eval (residueValue O t) = 0
    · exact Or.inr (Or.inl hMatVec)
    by_cases hR2 : R.eval (residueValue O t) = 0
    · exact Or.inr (Or.inr hR2)
    exfalso
    have hY5 := y_mem_of_leading_coeff_ne_zero hV hM htMemO hlc
    obtain ⟨hInO, hAv⟩ := chart_eval_mem_and_value hV htMemO hY5 A
    obtain ⟨hBSubset, hBv⟩ := chart_eval_mem_and_value hV htMemO hY5 (C B)
    obtain ⟨hMemIff10, -⟩ := chart_eval_mem_and_value hV htMemO hY5 V
    obtain ⟨-, hRAux9⟩ := chart_eval_mem_and_value hV htMemO hY5 (C R)
    rw [hCB, evalEval_C] at hBv
    rw [hCB] at hBSubset
    rw [hEval6, evalEval_C] at hRAux9
    have hEvalNe15 : A.evalEval (residueValue O t) (residueValue O y) ≠ 0 := by
      intro h0
      apply hR2
      rw [← hRAux9, ← hLocal26, value_mul_of_mem3 hV hMemIff10 hInO, hAv, h0, mul_zero]
    obtain ⟨hSubset25, hBLift⟩ := inv_mem_and_point_eval_inv hV hBSubset (by rw [hBv]; exact hMatVec)
    have haEq : a = (aeval t B)⁻¹ * evalBivariate5 t y A := by
      rw [← hExpansion3, ← mul_assoc, inv_mul_cancel₀ hBt, one_mul]
    have hva : residueValue O a = (B.eval (residueValue O t))⁻¹ * A.evalEval (residueValue O t) (residueValue O y) := by
      rw [haEq, value_mul_of_mem3 hV hSubset25 hInO, hBLift, hBv, hAv]
    rcases hO with h0 | hhi
    · rw [hva] at h0
      exact mul_ne_zero (inv_ne_zero hMatVec) hEvalNe15 h0
    · rw [hva] at hhi
      have hx := ht_nonneg4 (residueValue O t)
      have hz := ht_nonneg4 (residueValue O y)
      have e1 := ht_mul_le2 (B.eval (residueValue O t))⁻¹ (A.evalEval (residueValue O t) (residueValue O y))
      rw [ht_inv2] at e1
      have e2 := ht_eval_eval_le hBs (residueValue O t) (residueValue O y)
      rw [evalEval_C] at e2
      have e3 := ht_eval_eval_le hA (residueValue O t) (residueValue O y)
      have hlog : Real.log (g + 1) ≤ g := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < g + 1 by positivity)
        linarith
      set c : ℝ := ((G^[6] g : ℕ) : ℝ) with hc
      have hCLower6 : (8 * (g + 1) ^ 3 : ℝ) ≤ c := by rw [hc]; exact_mod_cast hEightLe
      have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      have k1_2 : (4 * g : ℝ) ≤ c := by nlinarith
      have k2 : (2 * (g + 1) ^ 2 : ℝ) ≤ c := by nlinarith
      have hLower8 : (2 * (g + 1) ^ 2 * g : ℝ) ≤ c := by nlinarith
      have rho_inv_mul_rho := mul_le_mul_of_nonneg_right k2 hH
      have hBound2_2 := mul_le_mul_of_nonneg_right hLower8 hx
      have hMul2 := mul_le_mul_of_nonneg_right hLower8 hz
      nlinarith
  have h1 := encard_parameter_poles_le hV hStepError hfin
  have h2 := encard_poly_value_zeros_le hV hStepError hfin hCoeffAux2
  have h3 := encard_poly_value_zeros_le hV hStepError hfin hB0
  have h4 := encard_poly_value_zeros_le hV hStepError hfin hSizePos2
  refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans
    ((add_le_add ((Set.encard_union_le _ _).trans (add_le_add h1 h2))
      ((Set.encard_union_le _ _).trans (add_le_add h3 h4))).trans ?_))
  norm_cast
  set n := finrank F⟮t⟯ K
  have f2 : P.leadingCoeff.natDegree * (2 * n) ≤ g * (2 * g) := Nat.mul_le_mul hLeadCoeffDeg (by omega)
  have hCombined3 : B.natDegree * (2 * n) ≤ g * (2 * g) := Nat.mul_le_mul hBAux (by omega)
  have hConstraint : R.natDegree * (2 * n) ≤ 2 * g * g * (2 * g) := Nat.mul_le_mul hRAux (by omega)
  have hSpec12 : 2 * g + g * (2 * g) + (g * (2 * g) + 2 * g * g * (2 * g)) ≤ 8 * (g + 1) ^ 3 := by
    nlinarith [sq_nonneg g]
  omega

end ArithmeticResults.Curves2.CurveHeightComparison
