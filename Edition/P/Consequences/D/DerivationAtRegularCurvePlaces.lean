/- Reading edition
Uses polynomial decompositions and local divisibility by powers of the shifted parameter
to prove that differentiation preserves the valuation ring when the model derivative has
nonzero residue.
-/

module
public import P.Consequences.C.CurveResiduesAndResultantBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.CurveHeightComparison
open ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

lemma value_mul6 (hV : PlaceResidueProperties) {O : points2 F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : residueValue O (x * z) = residueValue O x * residueValue O z := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  exact h

lemma value_sub3 (hV : PlaceResidueProperties) {O : points2 F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : residueValue O (x - z) = residueValue O x - residueValue O z := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_sub φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  exact h

omit [NumberField F] in
lemma exists_chart_eval_of_mem_adjoin {t y x : K} (hx : x ∈ Algebra.adjoin F {t, y}) :
    ∃ w : F[X][X], x = evalBivariate5 t y w := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨C X, by simp [evalBivariate5]⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨X, by simp [evalBivariate5]⟩
  | algebraMap c => exact ⟨C (C c), by simp [evalBivariate5]⟩
  | add x z _ _ hx hz =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p + q, by simp [evalBivariate5]⟩
  | mul x z _ _ hx hz =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hz
    exact ⟨p * q, by simp [evalBivariate5]⟩

omit [NumberField F] in
lemma exists_common_degree_bound (A B : F[X][X]) : ∃ d, DegreeLe2 A d ∧ DegreeLe2 B d := by
  refine ⟨A.natDegree + B.natDegree + ∑ i ∈ Finset.range (A.natDegree + 1), (A.coeff i).natDegree +
    ∑ i ∈ Finset.range (B.natDegree + 1), (B.coeff i).natDegree, ⟨by omega, fun i => ?_⟩,
    ⟨by omega, fun i => ?_⟩⟩
  · by_cases hi : i ≤ A.natDegree
    · have := Finset.single_le_sum (s := Finset.range (A.natDegree + 1))
        (f := fun i => (A.coeff i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (show i < A.natDegree + 1 by omega))
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  · by_cases hi : i ≤ B.natDegree
    · have := Finset.single_le_sum (s := Finset.range (B.natDegree + 1))
        (f := fun i => (B.coeff i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (show i < B.natDegree + 1 by omega))
      omega
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp

omit [NumberField F] in
lemma exists_chart_eval_derivative_term {t y : K} {D : Derivation F K K} (hD : D t = 1)
    (w : F[X][X]) : ∃ w' : F[X][X],
      D (evalBivariate5 t y w) = evalBivariate5 t y w' + evalBivariate5 t y (derivative w) * D y := by
  induction w using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    refine ⟨p' + q', ?_⟩
    simp only [evalBivariate5, eval₂_add, map_add] at hp' hq' ⊢
    rw [hp', hq']
    ring
  | monomial n c =>
    refine ⟨monomial n (derivative c), ?_⟩
    simp only [evalBivariate5, eval₂_monomial, derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.map_aeval, hD,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, mul_one]
    ring

omit [NumberField F] in
lemma decompose_at_zero_with_derivative (a b : F) (w : F[X][X]) (hw : w.evalEval a b = 0) :
    ∃ w₁ w₂ : F[X][X], w = C (X - C a) * w₁ + (X - C (C b)) * w₂ ∧
      w₂.evalEval a b = (derivative w).evalEval a b := by
  set evalPoly := w.map (evalRingHom a) with hwa
  have h1 : C (X - C a) ∣ w - evalPoly.map C := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    simp only [coeff_sub, coeff_map, hwa, coe_evalRingHom]
    exact X_sub_C_dvd_sub_C_eval
  obtain ⟨w₁, hw₁⟩ := h1
  have hb : evalPoly.eval b = 0 := by
    rw [← hw, hwa, eval_map, evalEval, ← coe_evalRingHom, eval, Polynomial.hom_eval₂]
    simp
  obtain ⟨w₂, hw₂⟩ : X - C b ∣ evalPoly := by rw [dvd_iff_isRoot]; exact hb
  have hFactor : evalPoly.map C = (X - C (C b)) * w₂.map C := by
    rw [hw₂, Polynomial.map_mul]
    simp
  have hw' : w = C (X - C a) * w₁ + (X - C (C b)) * w₂.map C := by
    rw [← hFactor, ← hw₁]
    ring
  refine ⟨w₁, w₂.map C, hw', ?_⟩
  conv_rhs => rw [hw']
  simp [evalEval, derivative_mul]

lemma clear_local_parameter_power_denominator (hV : PlaceResidueProperties) {P : F[X][X]} {t y : K}
    (hM : importedIsModel P t y) {O : points2 F K} (htMem23 : t ∈ O.1) (hyMem52 : y ∈ O.1)
    (hs : residueValue O (evalBivariate5 t y (derivative P)) ≠ 0) (k : ℕ) :
    ∀ w : F[X][X], ∀ o ∈ O.1, evalBivariate5 t y w = (t - algebraMap F K (residueValue O t)) ^ k * o →
      ∃ u v : F[X][X], residueValue O (evalBivariate5 t y v) ≠ 0 ∧
        evalBivariate5 t y w * evalBivariate5 t y v = (t - algebraMap F K (residueValue O t)) ^ k * evalBivariate5 t y u := by
  set a := residueValue O t with ha
  set b := residueValue O y with hb
  have hcst : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  have hSubMem : t - algebraMap F K a ∈ O.1 := sub_mem htMem23 (hcst a)
  have hSubNeZero4 : t - algebraMap F K a ≠ 0 := by
    intro h
    apply hM.transcendental
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap a
  have hValZero : residueValue O (t - algebraMap F K a) = 0 := by
    rw [value_sub3 hV htMem23 (hcst a), ((hV F K).1 O).choose_spec.2.1 a, ha, sub_self]
  have homogeneousEvaluation : ∀ w : F[X][X], evalBivariate5 t y w ∈ O.1 ∧
      residueValue O (evalBivariate5 t y w) = w.evalEval a b := fun w => chart_eval_mem_and_value hV htMem23 hyMem52 w
  have hP0 : evalBivariate5 t y P = 0 := hM.root
  obtain ⟨p₁, p₂, hP, hp₂⟩ := decompose_at_zero_with_derivative a b P (by
    rw [← (homogeneousEvaluation P).2, hP0]
    obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
    have := hφ 0
    rw [map_zero] at this
    exact this.symm)
  have hValNe : residueValue O (evalBivariate5 t y p₂) ≠ 0 := by
    rw [(homogeneousEvaluation p₂).2, hp₂, ← (homogeneousEvaluation (derivative P)).2]
    exact hs
  have hEvalSplit : evalBivariate5 t y P = (t - algebraMap F K a) * evalBivariate5 t y p₁ +
      (y - algebraMap F K b) * evalBivariate5 t y p₂ := by
    conv_lhs => rw [hP]
    simp [evalBivariate5]
  induction k with
  | zero =>
    intro w o _ _
    refine ⟨w, 1, ?_, by simp [evalBivariate5]⟩
    rw [(homogeneousEvaluation 1).2]
    simp
  | succ k ih =>
    intro w o ho hw
    have hwv : w.evalEval a b = 0 := by
      rw [← (homogeneousEvaluation w).2, hw, value_mul6 hV (pow_mem hSubMem _) ho, pow_succ,
        value_mul6 hV (pow_mem hSubMem _) hSubMem, hValZero]
      simp
    obtain ⟨w₁, w₂, hw', -⟩ := decompose_at_zero_with_derivative a b w hwv
    have hEvalSplitW : evalBivariate5 t y w = (t - algebraMap F K a) * evalBivariate5 t y w₁ +
        (y - algebraMap F K b) * evalBivariate5 t y w₂ := by
      conv_lhs => rw [hw']
      simp [evalBivariate5]
    have key : (t - algebraMap F K a) * evalBivariate5 t y (w₁ * p₂ - w₂ * p₁) =
        (t - algebraMap F K a) * ((t - algebraMap F K a) ^ k * (o * evalBivariate5 t y p₂)) := by
      have e1 : evalBivariate5 t y (w₁ * p₂ - w₂ * p₁) = evalBivariate5 t y w₁ * evalBivariate5 t y p₂ -
          evalBivariate5 t y w₂ * evalBivariate5 t y p₁ := by simp [evalBivariate5]
      rw [e1]
      linear_combination (-(evalBivariate5 t y p₂)) * hEvalSplitW + (evalBivariate5 t y w₂) * hEvalSplit -
        (evalBivariate5 t y w₂) * hP0 + (evalBivariate5 t y p₂) * hw
    obtain ⟨u, v, hWitness, huv⟩ := ih (w₁ * p₂ - w₂ * p₁) (o * evalBivariate5 t y p₂)
      (mul_mem ho (homogeneousEvaluation p₂).1) (mul_left_cancel₀ hSubNeZero4 key)
    refine ⟨u, p₂ * v, ?_, ?_⟩
    · have e2 : evalBivariate5 t y (p₂ * v) = evalBivariate5 t y p₂ * evalBivariate5 t y v := by simp [evalBivariate5]
      rw [e2, value_mul6 hV (homogeneousEvaluation p₂).1 (homogeneousEvaluation v).1]
      exact mul_ne_zero hValNe hWitness
    · have e2 : evalBivariate5 t y (p₂ * v) = evalBivariate5 t y p₂ * evalBivariate5 t y v := by simp [evalBivariate5]
      have e1 : evalBivariate5 t y (w₁ * p₂ - w₂ * p₁) = evalBivariate5 t y w₁ * evalBivariate5 t y p₂ -
          evalBivariate5 t y w₂ * evalBivariate5 t y p₁ := by simp [evalBivariate5]
      rw [e2, pow_succ]
      rw [e1] at huv
      linear_combination (evalBivariate5 t y p₂ * evalBivariate5 t y v) * hEvalSplitW -
        (evalBivariate5 t y w₂ * evalBivariate5 t y v) * hEvalSplit + (evalBivariate5 t y w₂ * evalBivariate5 t y v) * hP0 +
        (t - algebraMap F K a) * huv

lemma derivation_mem_of_derivative_unit (hV : PlaceResidueProperties) {P : F[X][X]} {t y : K} (hM : importedIsModel P t y)
    {D : Derivation F K K} (hD : D t = 1) {O : points2 F K} (htMem23 : t ∈ O.1) (hyMem52 : y ∈ O.1)
    (hs : residueValue O (evalBivariate5 t y (derivative P)) ≠ 0) : ∀ f ∈ O.1, D f ∈ O.1 := by
  intro f hf
  set a := residueValue O t with ha
  have hcst : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  have homogeneousEvaluation : ∀ w : F[X][X], evalBivariate5 t y w ∈ O.1 ∧
      residueValue O (evalBivariate5 t y w) = w.evalEval a (residueValue O y) := fun w => chart_eval_mem_and_value hV htMem23 hyMem52 w
  have hSubNeZero4 : t - algebraMap F K a ≠ 0 := by
    intro h
    apply hM.transcendental
    rw [sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap a
  have hDyMem : D y ∈ O.1 := by
    obtain ⟨P', hP'⟩ := exists_chart_eval_derivative_term (y := y) hD P
    have hP0 : evalBivariate5 t y P = 0 := hM.root
    rw [hP0, map_zero] at hP'
    have hinv := (inv_mem_and_point_eval_inv hV (homogeneousEvaluation (derivative P)).1 hs).1
    have hDerivNe : evalBivariate5 t y (derivative P) ≠ 0 := by
      intro h0
      apply hs
      rw [h0]
      obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
      have := hφ 0
      rw [map_zero] at this
      exact this.symm
    have : D y = -(evalBivariate5 t y P') * (evalBivariate5 t y (derivative P))⁻¹ := by
      field_simp
      linear_combination -hP'
    rw [this]
    exact mul_mem (neg_mem (homogeneousEvaluation P').1) hinv
  have hDMem : ∀ w : F[X][X], D (evalBivariate5 t y w) ∈ O.1 := by
    intro w
    obtain ⟨w', hw'⟩ := exists_chart_eval_derivative_term (y := y) hD w
    rw [hw']
    exact add_mem (homogeneousEvaluation w').1 (mul_mem (homogeneousEvaluation _).1 hDyMem)
  have hfMem : f ∈ F⟮t, y⟯ := by rw [hM.adjoin_eq]; trivial
  obtain ⟨r, hr, s, hs', rfl⟩ := (IntermediateField.mem_adjoin_iff_div).1 hfMem
  obtain ⟨u₀, rfl⟩ := exists_chart_eval_of_mem_adjoin hr
  obtain ⟨v₀, rfl⟩ := exists_chart_eval_of_mem_adjoin hs'
  by_cases hv₀ : evalBivariate5 t y v₀ = 0
  · rw [hv₀, div_zero, map_zero]
    exact zero_mem _
  obtain ⟨d, hNatDegEq, hMulAux⟩ := exists_common_degree_bound P v₀
  obtain ⟨V, R, hR, -, hEvalRel⟩ := exists_bounded_degree_eval_multiple hM hNatDegEq hMulAux hv₀
  obtain ⟨R₁, hR₁, hNotDvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd R hR a
  have hEvalNeZero26 : R₁.eval a ≠ 0 := by
    intro h
    exact hNotDvd (dvd_iff_isRoot.2 h)
  set m := R.rootMultiplicity a
  set f := evalBivariate5 t y u₀ / evalBivariate5 t y v₀ with hF4
  have hfR : evalBivariate5 t y (u₀ * V) =
      (t - algebraMap F K a) ^ m * (f * aeval t R₁) := by
    have e : evalBivariate5 t y (u₀ * V) = evalBivariate5 t y u₀ * evalBivariate5 t y V := by simp [evalBivariate5]
    have e2 : aeval t R = (t - algebraMap F K a) ^ m * aeval t R₁ := by
      conv_lhs => rw [hR₁]
      simp
    rw [e, hF4]
    field_simp
    linear_combination (evalBivariate5 t y u₀) * hEvalRel + (evalBivariate5 t y u₀) * e2
  have hEvalMem10 : aeval t R₁ ∈ O.1 := by
    have := (homogeneousEvaluation (C R₁)).1
    simpa [evalBivariate5] using this
  obtain ⟨u, v, hWitness, huv⟩ := clear_local_parameter_power_denominator hV hM htMem23 hyMem52 hs m (u₀ * V)
    (f * aeval t R₁) (mul_mem hf hEvalMem10) hfR
  set q := evalBivariate5 t y (C R₁ * v) with hq
  have hqEq : q = aeval t R₁ * evalBivariate5 t y v := by rw [hq]; simp [evalBivariate5]
  have hqv : residueValue O q ≠ 0 := by
    rw [(homogeneousEvaluation _).2]
    simp only [evalEval, eval_mul, eval_C]
    rw [← evalEval, ← (homogeneousEvaluation v).2]
    exact mul_ne_zero hEvalNeZero26 hWitness
  have hfq : f * q = evalBivariate5 t y u := by
    rw [hfR] at huv
    rw [hqEq]
    apply mul_left_cancel₀ (pow_ne_zero m hSubNeZero4)
    linear_combination huv
  have hqProp := (inv_mem_and_point_eval_inv hV (homogeneousEvaluation _).1 hqv).1
  have hQNeZero : q ≠ 0 := by
    intro h0
    apply hqv
    rw [h0]
    obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
    have := hφ 0
    rw [map_zero] at this
    exact this.symm
  have hDf : D f = (D (evalBivariate5 t y u) - f * D q) * q⁻¹ := by
    have h1 := congrArg D hfq
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    field_simp
    linear_combination h1
  rw [hDf]
  exact mul_mem (sub_mem (hDMem u) (mul_mem hf (hDMem _))) hqProp

end ArithmeticResults.Curves2.CurveHeightComparison
