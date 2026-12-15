/- Reading edition
Relates evaluation of integer polynomials over ℂ to monomial sums and integer evaluation,
then finds a bounded integer point near which the polynomial stays nonzero for all tiny
nonzero extra variables.
-/

import P.Siegel.S.SiegelPeriodComparisonStatements

set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Metric

namespace IntNonvanishing

variable {d : Type}

def project2 (m : Option d →₀ ℕ) : d →₀ ℕ := Finsupp.comapDomain some m (Option.some_injective d).injOn

theorem reduceInteger_apply (m : Option d →₀ ℕ) (i : d) : project2 m i = m (some i) := by
  simp [project2, Finsupp.comapDomain_apply]

theorem eval_map_int_eq_sum [Fintype d] (p : MvPolynomial d ℤ) (x : d → ℂ) :
    MvPolynomial.eval x (complexify2 p) = ∑ m ∈ p.support, ((p.coeff m : ℤ) : ℂ) * ∏ i, x i ^ m i := by
  rw [complexify2, MvPolynomial.eval_eq', MvPolynomial.support_map_of_injective _ (RingHom.injective_int _)]
  simp [MvPolynomial.coeff_map]

theorem eval_map_int_at_int [Fintype d] (p : MvPolynomial d ℤ) (a : d → ℤ) :
    MvPolynomial.eval (fun i => (a i : ℂ)) (complexify2 p) = ((MvPolynomial.eval a p : ℤ) : ℂ) := by
  rw [eval_map_int_eq_sum, MvPolynomial.eval_eq']
  push_cast
  rfl

theorem exists_int_point_nonvanishing_near [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ) (hX : 2 ≤ X) (hS : IsHeightBounded3 X h) (h0 : h ≠ 0) :
    ∃ (a : d → ℤ) (ε : ℝ), 0 < ε ∧ (∀ i, |(a i : ℝ)| ≤ X) ∧ ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ z : ℂ, z ≠ 0 →
      ‖z‖ ≤ Real.exp (-X ^ 3) → MvPolynomial.eval (fun i => Option.elim i z y) (complexify2 h) ≠ 0 := by
  classical
  obtain ⟨hSupportCondition, hsum⟩ := hS
  set S := h.support with hS4
  have hSn : S.Nonempty := Finset.nonempty_iff_ne_empty.2 (fun e => h0 (MvPolynomial.support_eq_empty.1 e))
  set minNoneExponent := S.inf' hSn (fun m => m none) with hkReal
  obtain ⟨m0, hmZeroMem, hm0⟩ := Finset.exists_mem_eq_inf' hSn (fun m => m none)
  set S0 := S.filter (fun m => m none = minNoneExponent) with hS0
  have hmZeroMemFilter : m0 ∈ S0 := Finset.mem_filter.2 ⟨hmZeroMem, hm0.symm⟩
  set J : MvPolynomial d ℤ := ∑ m ∈ S0, MvPolynomial.monomial (project2 m) (h.coeff m) with hIndexJ
  have hReduceInj : ∀ m ∈ S0, ∀ m' ∈ S0, project2 m = project2 m' → m = m' := by
    intro m hm m' hm' e
    ext i
    cases i with
    | none => rw [(Finset.mem_filter.1 hm).2, (Finset.mem_filter.1 hm').2]
    | some i =>
      have := DFunLike.congr_fun e i
      rwa [reduceInteger_apply, reduceInteger_apply] at this
  have hCoeffJEq : J.coeff (project2 m0) = h.coeff m0 := by
    rw [hIndexJ, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single m0]
    · simp
    · intro m hm hNonzero
      rw [if_neg]
      intro e
      exact hNonzero (hReduceInj m hm m0 hmZeroMemFilter e)
    · intro hn
      exact absurd hmZeroMemFilter hn
  have hJNeZero : J ≠ 0 := by
    intro e
    have k := hCoeffJEq
    rw [e, MvPolynomial.coeff_zero] at k
    exact (MvPolynomial.mem_support_iff.1 hmZeroMem) k.symm
  set N := ⌊X⌋₊ with hN
  have hTotalDegreeLeN : h.totalDegree ≤ N := Nat.le_floor hSupportCondition
  have hSumExponentsLeN : ∀ m ∈ S, ∑ i : d, m (some i) ≤ N := by
    intro m hm
    have k := MvPolynomial.le_totalDegree hm
    have k2 : ∑ i : d, m (some i) ≤ m.sum fun _ e => e := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option]
      omega
    exact k2.trans ((le_of_eq_of_le (by rfl) k).trans hTotalDegreeLeN)
  have hDegreeOfLtCard : ∀ i, J.degreeOf i < ((Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)).card := by
    intro i
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    rw [MvPolynomial.degreeOf_le_iff]
    intro s hs
    have hMemSupportUnion := MvPolynomial.support_sum hs
    rw [Finset.mem_biUnion] at hMemSupportUnion
    obtain ⟨m, hm, hMemMonomialSupport⟩ := hMemSupportUnion
    have := MvPolynomial.support_monomial_subset hMemMonomialSupport
    rw [Finset.mem_singleton] at this
    subst this
    rw [reduceInteger_apply]
    have k := hSumExponentsLeN m (Finset.mem_filter.1 hm).1
    exact (Finset.single_le_sum (f := fun i : d => m (some i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans k
  obtain ⟨a, ha, hEvalNeZero⟩ : ∃ a : d → ℤ, (∀ i, a i ∈ (Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)) ∧
      MvPolynomial.eval a J ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hJNeZero (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset J _ hDegreeOfLtCard hc)
  have hAbsALeX : ∀ i, |(a i : ℝ)| ≤ X := by
    intro i
    obtain ⟨n, hn, e⟩ := Finset.mem_image.1 (ha i)
    rw [← e, Finset.mem_range] at *
    have : (n : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 hn
    push_cast
    rw [abs_of_nonneg (by positivity)]
    exact this.trans (Nat.floor_le (by linarith))
  set aComplex : d → ℂ := fun i => (a i : ℂ) with hStageLe
  have hOneLeEvalNorm : 1 ≤ ‖MvPolynomial.eval aComplex (complexify2 J)‖ := by
    rw [hStageLe, eval_map_int_at_int, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hEvalNeZero
  have hcont : Continuous fun y : d → ℂ => MvPolynomial.eval y (complexify2 J) := MvPolynomial.continuous_eval _
  obtain ⟨δ, hδ, hEvalClose⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := aComplex)) (1 / 2) (by norm_num)
  refine ⟨a, min δ 1, lt_min hδ one_pos, hAbsALeX, fun y hy z hZNeZero hz => ?_⟩
  have hDistYLeRadius : dist y aComplex < δ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy1 : dist y aComplex < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hHalfLeEvalNorm : 1 / 2 ≤ ‖MvPolynomial.eval y (complexify2 J)‖ := by
    have k := hEvalClose hDistYLeRadius
    rw [dist_eq_norm] at k
    have k2 := norm_sub_norm_le (MvPolynomial.eval aComplex (complexify2 J)) (MvPolynomial.eval y (complexify2 J))
    rw [norm_sub_rev] at k2
    linarith
  have hyb : ∀ i, ‖y i‖ ≤ Real.exp X := by
    intro i
    have k1_2 : ‖y i - aComplex i‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm (y - aComplex) i) (by rwa [← dist_eq_norm])
    have k2 : ‖aComplex i‖ ≤ X := by
      rw [hStageLe]
      simp only [Complex.norm_intCast]
      exact hAbsALeX i
    have hLower8 : ‖y i‖ ≤ ‖y i - aComplex i‖ + ‖aComplex i‖ := by
      have := norm_add_le (y i - aComplex i) (aComplex i)
      rwa [sub_add_cancel] at this
    have hPowEq19 := Real.add_one_le_exp X
    linarith
  have hNormZLeOne : ‖z‖ ≤ 1 := hz.trans (by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ X ^ 3 := pow_nonneg (by linarith) 3
    linarith)
  set F : (Option d →₀ ℕ) → ℂ := fun m => ((h.coeff m : ℤ) : ℂ) * (z ^ m none * ∏ i, y i ^ m (some i)) with hF
  have hEvalHEqSum : MvPolynomial.eval (fun i => Option.elim i z y) (complexify2 h) = ∑ m ∈ S, F m := by
    rw [eval_map_int_eq_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hF, Fintype.prod_option]
    simp
  have hEvalJEqSum : MvPolynomial.eval y (complexify2 J) = ∑ m ∈ S0, ((h.coeff m : ℤ) : ℂ) * ∏ i, y i ^ m (some i) := by
    rw [hIndexJ, complexify2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [reduceInteger_apply]
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun m => m none = minNoneExponent) F).symm
  set T := ∑ m ∈ S.filter (fun m => ¬ m none = minNoneExponent), F m with hT
  have hE : MvPolynomial.eval (fun i => Option.elim i z y) (complexify2 h) = z ^ minNoneExponent * MvPolynomial.eval y (complexify2 J) + T := by
    rw [hEvalHEqSum, hsplit, hEvalJEqSum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [hF]
    rw [(Finset.mem_filter.1 hm).2]
    ring
  set B : ℝ := Real.exp X ^ N with hB
  have hB1 : 1 ≤ B := one_le_pow₀ (Real.one_le_exp (by linarith))
  have hT : ‖T‖ ≤ ‖z‖ ^ (minNoneExponent + 1) * B * Real.exp X := by
    rw [hT]
    refine (norm_sum_le _ _).trans ?_
    have k : ∀ m ∈ S.filter (fun m => ¬ m none = minNoneExponent), ‖F m‖ ≤ |((h.coeff m : ℤ) : ℝ)| * (‖z‖ ^ (minNoneExponent + 1) * B) := by
      intro m hm
      obtain ⟨hMMemS, hNonzero⟩ := Finset.mem_filter.1 hm
      have hMinLeExponent : minNoneExponent ≤ m none := Finset.inf'_le _ hMMemS
      have hgt : minNoneExponent + 1 ≤ m none := by omega
      rw [hF, norm_mul, norm_mul, norm_pow, norm_prod, Complex.norm_intCast]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hNormZLeOne hgt) ?_ (by positivity) (by positivity)
      calc ∏ i, ‖y i ^ m (some i)‖ = ∏ i, ‖y i‖ ^ m (some i) := by simp [norm_pow]
        _ ≤ ∏ i, Real.exp X ^ m (some i) := by
          gcongr with i
          exact hyb i
        _ = Real.exp X ^ ∑ i, m (some i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ B := pow_le_pow_right₀ (Real.one_le_exp (by linarith)) (hSumExponentsLeN m hMMemS)
    refine (Finset.sum_le_sum k).trans ?_
    rw [← Finset.sum_mul]
    have k2 : ∑ m ∈ S.filter (fun m => ¬ m none = minNoneExponent), |((h.coeff m : ℤ) : ℝ)| ≤ Real.exp X :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans hsum
    calc (∑ m ∈ S.filter (fun m => ¬ m none = minNoneExponent), |((h.coeff m : ℤ) : ℝ)|) * (‖z‖ ^ (minNoneExponent + 1) * B)
        ≤ Real.exp X * (‖z‖ ^ (minNoneExponent + 1) * B) := mul_le_mul_of_nonneg_right k2 (by positivity)
      _ = ‖z‖ ^ (minNoneExponent + 1) * B * Real.exp X := by ring
  have hScaledNormZLtHalf : ‖z‖ * B * Real.exp X < 1 / 2 := by
    have k1_2 : B ≤ Real.exp (X * X) := by
      rw [hB, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
      nlinarith
    have k2 : ‖z‖ * B * Real.exp X ≤ Real.exp (-X ^ 3) * Real.exp (X * X) * Real.exp X :=
      mul_le_mul_of_nonneg_right (mul_le_mul hz k1_2 (by positivity) (by positivity)) (by positivity)
    have hLower8 : Real.exp (-X ^ 3) * Real.exp (X * X) * Real.exp X ≤ Real.exp (-2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [sq_nonneg X, mul_nonneg (by linarith : (0 : ℝ) ≤ X - 2) (by positivity : (0 : ℝ) ≤ X ^ 2 + X + 1)]
    have hPowEq19 : Real.exp (-2) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    linarith
  rw [hE]
  intro e
  have k1_2 : ‖z ^ minNoneExponent * MvPolynomial.eval y (complexify2 J)‖ = ‖T‖ := by
    rw [eq_neg_of_add_eq_zero_left e, norm_neg]
  rw [norm_mul, norm_pow] at k1_2
  have hNormZPowPos : 0 < ‖z‖ ^ minNoneExponent := pow_pos (norm_pos_iff.2 hZNeZero) _
  have k2 : ‖z‖ ^ minNoneExponent * (1 / 2) ≤ ‖z‖ ^ minNoneExponent * ‖MvPolynomial.eval y (complexify2 J)‖ :=
    mul_le_mul_of_nonneg_left hHalfLeEvalNorm hNormZPowPos.le
  have hLower8 : ‖z‖ ^ (minNoneExponent + 1) * B * Real.exp X = ‖z‖ ^ minNoneExponent * (‖z‖ * B * Real.exp X) := by ring
  have hPowEq19 : ‖z‖ ^ minNoneExponent * (‖z‖ * B * Real.exp X) < ‖z‖ ^ minNoneExponent * (1 / 2) := mul_lt_mul_of_pos_left hScaledNormZLtHalf hNormZPowPos
  linarith


end IntNonvanishing

theorem nonvanishing_near_int_point : SmallParameterNonvanishing := fun d _ h X hX hS h0 => IntNonvanishing.exists_int_point_nonvanishing_near h X hX hS h0

end Siegel2.uniformHeightOrSubspace
