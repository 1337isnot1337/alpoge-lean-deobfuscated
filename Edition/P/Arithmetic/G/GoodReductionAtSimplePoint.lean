/- Reading edition
Proves elementary evaluation and integer-valuation lemmas and shows a plane model has good
reduction at a place where x − a is a uniformizer, y − b is small, and the point is
unique.
-/

module
public import P.Arithmetic.P.PlaneModelsAndSeparatingParameters
public import P.AdditionalResults.F.FunctionFieldNormOrdersAndResidues

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [hasGraphSizeBound k L]

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
private theorem aevalAeval_aeval_eq_eval (x : L) (c : k[X]) (p : k[X][Y]) :
    aevalAeval x (aeval x c) p = aeval x (p.eval c) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval_add, map_add, hp, hq]
  | monomial n q => simp [← C_mul_X_pow_eq_monomial]

private theorem lt_exp_neg_one_of_lt_one_of_ne {v : ℤᵐ⁰} (h1 : v < 1) (h2 : v ≠ WithZero.exp (-1)) :
    v < WithZero.exp (-1) := by
  rcases eq_or_ne v 0 with rfl | h0
  · exact zero_lt_iff.2 WithZero.exp_ne_zero
  rw [← WithZero.exp_log h0] at h1 h2 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  rw [WithZero.exp_lt_exp]
  have : WithZero.log v ≠ -1 := fun e => h2 (by rw [e])
  omega

private theorem mul_exp_neg_one_lt {v : ℤᵐ⁰} (h1 : v < 1) : v * WithZero.exp (-1) < WithZero.exp (-1) := by
  rcases eq_or_ne v 0 with rfl | h0
  · simp
  rw [← WithZero.exp_log h0] at h1 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  rw [← WithZero.exp_add, WithZero.exp_lt_exp]
  omega

theorem IsPlaneModel.good_reduction_of_unique_point {x y : L} {G : k[X][Y]} (h : IsPlaneModel x y G)
    (P : Place2 k L) {a b : k} (hx : P.ord2 (x - algebraMap k L a) = 1)
    (hy : P.1 (y - algebraMap k L b) < 1)
    (hsep : ∀ Q : Place2 k L, Q.1 (x - algebraMap k L a) < 1 → Q.1 (y - algebraMap k L b) < 1 → Q = P) :
    IsRegularChartAt x y G P := by
  have hx0 : x - algebraMap k L a ≠ 0 := fun e => by simp [e, Place2.ord2] at hx
  have hxv : P.1 (x - algebraMap k L a) = WithZero.exp (-1) := by rw [P.v_eq_sum_V hx0, hx]
  have hSubLt : P.1 (x - algebraMap k L a) < 1 := by
    rw [hxv, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hValLeOne : P.1 x ≤ 1 := val_le_one_of_sub_constant_lt_one P hSubLt
  refine ⟨hValLeOne, (valuation_aevalAeval_le_one P hValLeOne (val_le_one_of_sub_constant_lt_one P hy) _).eq_of_not_lt fun hlt => ?_⟩
  have hconst : ∀ {z : L} {c : k}, P.1 z < 1 → P.1 (z - algebraMap k L c) < 1 → c = 0 :=
    fun {z c} hz hLt26 => by
      by_contra hc
      have := P.1.map_sub_lt hz hLt26
      rw [sub_sub_cancel, P.2.2 c hc] at this
      exact lt_irrefl _ this
  obtain ⟨la, hla⟩ : ∃ la : k, P.1 (y - (algebraMap k L b + algebraMap k L la *
      (x - algebraMap k L a))) = WithZero.exp (-1) := by
    by_cases h1 : P.1 (y - algebraMap k L b) = WithZero.exp (-1)
    · exact ⟨0, by simpa using h1⟩
    · refine ⟨1, ?_⟩
      rw [map_one, one_mul, ← sub_sub,
        Valuation.map_sub_eq_of_lt_right _ (hxv ▸ lt_exp_neg_one_of_lt_one_of_ne hy h1), hxv]
  set c : k[X] := C b + C la * (X - C a) with hc
  have hcx : aeval x c = algebraMap k L b + algebraMap k L la * (x - algebraMap k L a) := by
    simp [hc]
  rw [← hcx] at hla
  set u := y - aeval x c with hu
  have hUOne : P.ord2 u = 1 := by simp [Place2.ord2, hla]
  have hcb : P.1 (aeval x c - algebraMap k L b) < 1 := by
    rw [hcx, add_sub_cancel_left, map_mul]
    exact (mul_le_of_le_one_left' (valuation_constant_le_one P la)).trans_lt hSubLt
  obtain ⟨r, hr⟩ := binomExpansion (G.map (C : k[X] →+* k[X][Y])) (C c) (Y - C c)
  rw [add_sub_cancel, eval_map, eval₂_C_X, derivative_map, eval_map, eval_map, eval₂_hom,
    eval₂_hom] at hr
  have e1 := congrArg (aevalAeval x y) hr
  simp only [map_add, map_mul, map_sub, map_pow, aevalAeval_C, aevalAeval_Y, h.aeval_eq_zero] at e1
  rw [← hu] at e1
  have hg' : P.1 (aeval x ((derivative G).eval c)) < 1 := by
    have := valuation_aevalAeval_sub_base_lt_one P hSubLt hcb (derivative G)
    have h0 := hconst hlt (valuation_aevalAeval_sub_base_lt_one P hSubLt hy (derivative G))
    rwa [h0, aevalAeval_aeval_eq_eval, map_zero, sub_zero] at this
  have hEvalLt : P.1 (aeval x (G.eval c)) < WithZero.exp (-1) := by
    have : aeval x (G.eval c) = -(aeval x ((derivative G).eval c) * u + aevalAeval x y r * u ^ 2) := by
      linear_combination -e1
    rw [this, Valuation.map_neg]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, hla]
      exact mul_exp_neg_one_lt hg'
    · rw [map_mul, map_pow, hla]
      refine (mul_le_of_le_one_left' (valuation_aevalAeval_le_one P hValLeOne (val_le_one_of_sub_constant_lt_one P hy) r)).trans_lt ?_
      rw [← WithZero.exp_nsmul, WithZero.exp_lt_exp]; norm_num
  have hK : k⟮x⟯ ≠ ⊥ := fun e =>
    (transcendental_iff_not_constant.1 h.transcendental) (IntermediateField.mem_bot.1 (adjoin_simple_eq_bot_iff.1 e))
  have : hasGraphSizeBound k k⟮x⟯ := hasGraphSizeBound.sub2 _ hK
  have := h.finite_dimensional
  let m : FunctionFieldMorphism k k⟮x⟯ k L := FunctionFieldMorphism.baseChange3 k⟮x⟯.val
  have hxm : m.φ (AdjoinSimple.gen k x - algebraMap k _ a) = x - algebraMap k L a := by
    simp [m, FunctionFieldMorphism.baseChange3]
  have hQ : ∀ Q : Place2 k L, m.upper_companion Q = m.upper_companion P → Q ≠ P → Q.ord2 u = 0 := fun Q hQP hNonzero => by
    have hQx : Q.1 (x - algebraMap k L a) < 1 := by
      rw [← hxm, valuation_map_lt_one_iff2, hQP, ← valuation_map_lt_one_iff2, hxm]; exact hSubLt
    have hYLeOne : Q.1 y ≤ 1 := valuation_root_le_one_of_monic Q h.monic h.aeval_eq_zero (val_le_one_of_sub_constant_lt_one Q hQx)
    have hSubValOne : Q.1 (y - algebraMap k L b) = 1 :=
      (Q.1.map_sub_le hYLeOne (valuation_constant_le_one Q b)).antisymm (not_lt.1 fun hl => hNonzero (hsep Q hQx hl))
    have hEvalValLtOne2 : Q.1 (aeval x c - algebraMap k L b) < 1 := by
      rw [hcx, add_sub_cancel_left, map_mul]
      exact (mul_le_of_le_one_left' (valuation_constant_le_one Q la)).trans_lt hQx
    have : Q.1 u = 1 := by
      rw [hu, show y - aeval x c = (y - algebraMap k L b) - (aeval x c - algebraMap k L b) by ring,
        Valuation.map_sub_eq_of_lt_left _ (by rw [hSubValOne]; exact hEvalValLtOne2), hSubValOne]
    simp [Place2.ord2, this]
  have hsum := order_norm_eq_sum_fiber m (m.upper_companion P) u
  rw [Finset.sum_eq_single P (fun Q hQMem hNonzero => hQ Q ((m.finite_preimage _).mem_toFinset.1 hQMem) hNonzero)
    (fun hP => absurd ((m.finite_preimage _).mem_toFinset.2 rfl) hP), hUOne] at hsum
  have he : m.e P = 1 := by
    have := m.order_map P (AdjoinSimple.gen k x - algebraMap k _ a)
    rw [hxm, hx] at this
    exact Int.eq_one_of_mul_eq_one_right (m.ramification_index_pos P).le this.symm
  have hnm : P.ord2 (m.φ (m.digitIndex u)) = 1 := by rw [m.order_map, he, hsum, one_mul]
  have hiu : IsIntegral k⟮x⟯ u := Algebra.IsIntegral.isIntegral u
  have hu' : u = y - algebraMap k⟮x⟯ L (aeval (AdjoinSimple.gen k x) c) := by
    rw [hu, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hNormEq : m.φ (m.digitIndex u) = ((-1) ^ (minpoly k⟮x⟯ u).natDegree * aeval x (G.eval c)) ^
      finrank k⟮x⟯⟮u⟯ L := by
    have hCoeffZero : algebraMap k⟮x⟯ L ((minpoly k⟮x⟯ u).coeff 0) = aeval x (G.eval c) := by
      rw [hu', minpoly.sub_algebraMap, coeff_zero_eq_eval_zero, eval_comp, h.minpoly_eq_map_aeval]
      simp only [eval_add, eval_X, eval_C, zero_add]
      rw [← coe_aeval_eq_eval, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply,
        AdjoinSimple.algebraMap_gen, aeval_map_adjoin_gen_eq_aevalAeval, aevalAeval_aeval_eq_eval]
    change algebraMap k⟮x⟯ L (Algebra.norm k⟮x⟯ u) = _
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hiu,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen, minpoly_gen,
      adjoin.powerBasis_dim, map_pow, map_mul, map_pow, map_neg, map_one, hCoeffZero]
  have hNonzero : m.φ (m.digitIndex u) ≠ 0 := fun e => by simp [e, Place2.ord2] at hnm
  have h1 := P.v_eq_sum_V hNonzero
  rw [hnm, hNormEq, map_pow, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul] at h1
  rcases Nat.eq_zero_or_pos (finrank k⟮x⟯⟮u⟯ L) with h0 | h0
  · rw [h0, pow_zero] at h1
    simpa using congrArg WithZero.log h1
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt h0
    have hv1 : P.1 (aeval x (G.eval c)) ≤ 1 := hEvalLt.le.trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num)
    rw [hn, zero_add, pow_succ] at h1
    exact lt_irrefl _ (h1 ▸ (mul_le_of_le_one_left' (pow_le_one' hv1 n)).trans_lt hEvalLt)

end ArithmeticCore.FrobeniusProjectiveFiltration
