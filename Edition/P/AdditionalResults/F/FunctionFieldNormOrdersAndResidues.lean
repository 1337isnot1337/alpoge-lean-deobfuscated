/- Reading edition
Computes the order of a norm as a sum over places, derives its ramification-weighted
residue product, and identifies the pushforward of a principal divisor.
-/

module
public import P.AdditionalResults.P.PlaceFibersAndRamifiedDivisorPullback

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace coordinateData.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [hasGraphSizeBound k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [hasGraphSizeBound k'' G]
open Polynomial

omit [hasGraphSizeBound k F] in
theorem val_coeff_mul_pow_le_of_eval_le (P : Place2 k F) (p : F[X]) (y : F) {γ : ℤᵐ⁰}
    (h : ∀ c : k, P.1 (p.eval (algebraMap k F c * y)) ≤ γ) (j : ℕ) : P.1 (p.coeff j * y ^ j) ≤ γ := by
  let W : Submodule k F :=
    { carrier := {z | P.1 z ≤ γ}
      add_mem' a b := P.1.map_add_le a b
      zero_mem' := by simp
      smul_mem' c z hz := by
        rcases eq_or_ne c 0 with rfl | hc
        · simp
        · simpa [Algebra.smul_def, P.2.2 c hc] using hz }
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
  have : ∑ i ∈ Finset.range (p.natDegree + 1), monomial i (l (p.coeff i * y ^ i)) = 0 :=
    Polynomial.funext fun c => by
      rw [eval_zero, ← (Submodule.mem_dualAnnihilator l).1 hl _ (h c), eval_eq_sum_range (p := p),
        map_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_monomial, mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_pow, map_pow,
        mul_left_comm]
  have := congrArg (coeff · j) this
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, coeff_zero] at this
  split_ifs at this with c
  · exact this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, map_zero]

variable (m : FunctionFieldMorphism k F k' E) {P : Place2 k F}

omit [IsAlgClosed k] [hasGraphSizeBound k F] [IsAlgClosed k'] [hasGraphSizeBound k' E] in
theorem finrank_induced_algebra_eq_degree : letI := m.φ.toAlgebra; finrank F E = m.indexWeight := by
  let _ := m.φ.toAlgebra
  exact Algebra.finrank_eq_of_equiv_equiv m.φ.rangeRestrictFieldEquiv (RingEquiv.refl E) rfl

theorem finite_dimensional_induced_algebra : letI := m.φ.toAlgebra; FiniteDimensional F E := by
  let _ := m.φ.toAlgebra
  exact finite_of_finrank_pos (finrank_induced_algebra_eq_degree m ▸ m.degree_pos2)

omit [IsAlgClosed k] [hasGraphSizeBound k F] [IsAlgClosed k'] [hasGraphSizeBound k' E] in
theorem norm_mul3 (f g : E) : m.digitIndex (f * g) = m.digitIndex f * m.digitIndex g := map_mul _ f g

theorem norm_ne_zero {f : E} (h : f ≠ 0) : m.digitIndex f ≠ 0 := by
  let _ := m.φ.toAlgebra
  have := finite_dimensional_induced_algebra m
  exact Algebra.norm_ne_zero_iff.2 h

theorem val_lt_one_of_map_lt_one {Q : Place2 k' E} {a : F} (h : Q.1 (m.φ a) < 1) : (m.upper_companion Q).1 a < 1 := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  rw [← Place2.order_pos_iff_valuation_lt_one _ ((_root_.map_ne_zero _).2 a0), m.order_map] at h
  exact (Place2.order_pos_iff_valuation_lt_one _ a0).1 ((mul_pos_iff_of_pos_left (m.ramification_index_pos Q)).1 h)

theorem norm_integral_and_lt_one_of_fiber {f : E} (hf : ∀ Q, m.upper_companion Q = P → Q.1 f ≤ 1) :
    P.1 (m.digitIndex f) ≤ 1 ∧ ∀ Q, m.upper_companion Q = P → Q.1 f < 1 → P.1 (m.digitIndex f) < 1 := by
  let _ := m.φ.toAlgebra
  have := finite_dimensional_induced_algebra m
  let O := P.1.valuationSubring
  let _ := (m.φ.comp O.subtype).toAlgebra
  have : IsScalarTower O F E := .of_algebraMap_eq fun _ => rfl
  let A : Subalgebra k' E := { (m.φ.comp O.subtype).range.toSubsemiring with
    algebraMap_mem' a := ⟨⟨algebraMap k F (m.σ.symm a), (P.order_nonneg_iff_valuation_le_one2 _).1 (P.order_algebraMap _).ge⟩,
      (m.comm _).trans (by simp)⟩ }
  let _ : Algebra O A := (m.φ.comp O.subtype).rangeRestrict.toAlgebra
  have : IsScalarTower O A E := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral O A :=
    Algebra.isIntegral_of_surjective (m.φ.comp O.subtype).rangeRestrict_surjective
  have hi : IsIntegral O f := isIntegral_trans f (isIntegral_of_valuation_bounds A
    (fun Q h => hf Q (m.image_eq_of_preserves_regularity fun a ha => h _ ⟨⟨a, ha⟩, rfl⟩))
    ⟨m.φ P.u, ⟨⟨_, (P.order_nonneg_iff_valuation_le_one2 _).1 (zero_le_one.trans P.uniformizer_spec.2.1.ge)⟩, rfl⟩, transcendental_iff_not_constant.2 fun ⟨a, ha⟩ => by
      obtain ⟨Q, rfl⟩ := m.induced_place_surjective P
      exact (m.ramification_index_pos Q).ne ((Q.order_algebraMap a).symm.trans (congrArg _ ha))⟩)
  have e : P.1 (m.digitIndex f) = P.1 ((minpoly O f).coeff 0 : F) ^ finrank F⟮f⟯ E := by
    have hi' := Algebra.IsIntegral.isIntegral (R := F) f
    rw [FunctionFieldMorphism.digitIndex, Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hi',
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen, minpoly_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' F hi]
    simp
  refine ⟨e ▸ pow_le_one' ((minpoly O f).coeff 0).2 _, fun Q hQ h => ?_⟩
  rw [e]
  refine pow_lt_one' (hQ ▸ val_lt_one_of_map_lt_one m ?_) finrank_pos.ne'
  have := congrArg (aeval f) (minpoly O f).X_mul_divX_add
  rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_neg_eq] at this
  change Q.1 (algebraMap O E _) < 1
  rw [← this, Valuation.map_neg, map_mul]
  refine mul_lt_one_of_lt_of_le h ?_
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (((m.over_iff_image_eq Q P).2 hQ _).2 ((minpoly O f).divX.coeff i).2)
    (pow_le_one' (hf Q hQ) _)

theorem val_norm_eq_one_of_fiber {f : E} (hf : ∀ Q, m.upper_companion Q = P → Q.1 f = 1) : P.1 (m.digitIndex f) = 1 := by
  obtain ⟨Q, hQ⟩ := m.induced_place_surjective P
  have hfNeZero3 : f ≠ 0 := fun e => by simpa [e] using hf Q hQ
  have : P.1 (m.digitIndex f) * P.1 (m.digitIndex f⁻¹) = 1 := by
    rw [← map_mul, ← norm_mul3, mul_inv_cancel₀ hfNeZero3, FunctionFieldMorphism.digitIndex, map_one, map_one]
  exact (norm_integral_and_lt_one_of_fiber m fun Q h => (hf Q h).le).1.antisymm (this.ge.trans
    (mul_le_of_le_one_right' (norm_integral_and_lt_one_of_fiber m fun Q h => by simp [hf Q h]).1))

theorem sum_ramification_eq_degree (P : Place2 k F) : ∑ Q ∈ (m.finite_preimage P).toFinset, m.e Q = m.indexWeight :=
  (finsum_mem_eq_finite_toFinset_sum _ (m.finite_preimage P)).symm.trans (m.finsum_ramification_eq_degree P)

theorem order_norm_eq_sum_fiber (P : Place2 k F) (f : E) :
    P.ord2 (m.digitIndex f) = ∑ Q ∈ (m.finite_preimage P).toFinset, Q.ord2 f := by
  classical
  let _ := m.φ.toAlgebra
  have := finite_dimensional_induced_algebra m
  rcases eq_or_ne f 0 with rfl | hfNeZero3
  · simp [FunctionFieldMorphism.digitIndex, Place2.ord2]
  set S := (m.finite_preimage P).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.upper_companion Q = P := (m.finite_preimage P).mem_toFinset
  choose t ht using fun Q => approx S 0 fun Q' => if Q = Q' then -1 else 0
  simp only [Pi.zero_apply, sub_zero] at ht
  have t0 : ∀ Q ∈ S, t Q ≠ 0 := fun Q h e =>
    WithZero.exp_ne_zero ((ht Q Q h).symm.trans (by rw [e, map_zero]))
  have pr : ∀ (a : Place2 k' E → ℤ), ∀ T ⊆ S, ∏ Q ∈ T, t Q ^ a Q ≠ 0 ∧
      P.ord2 (m.digitIndex (∏ Q ∈ T, t Q ^ a Q)) = ∑ Q ∈ T, a Q * P.ord2 (m.digitIndex (t Q)) ∧
      ∀ Q' ∈ S, Q'.ord2 (∏ Q ∈ T, t Q ^ a Q) = ∑ Q ∈ T, if Q = Q' then a Q else 0 := fun a T hT => by
    induction T using Finset.induction_on with
    | empty => simp [FunctionFieldMorphism.digitIndex, Place2.ord2]
    | insert Q T h ih =>
      obtain ⟨i0, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := ih ((Finset.subset_insert _ _).trans hT)
      have n := zpow_ne_zero (a Q) (t0 Q (hT (Finset.mem_insert_self _ _)))
      simp only [Finset.prod_insert h, Finset.sum_insert h]
      refine ⟨mul_ne_zero n i0, ?_, fun Q' h' => ?_⟩
      · rw [norm_mul3, P.order_mul3 (norm_ne_zero m n) (norm_ne_zero m i0), one_le_I_two, ← P.order_zpow2]
        exact congrArg (P.ord2 · + _) (map_zpow' (Algebra.norm F) Algebra.norm_inv _ _)
      · rw [Q'.order_mul3 n i0, alpha_add_three_le_two_pow_I_two Q' h', Q'.order_zpow2, Place2.ord2, ht Q Q' h']
        split_ifs <;> simp
  have key : ∀ f ≠ 0, P.ord2 (m.digitIndex f) = ∑ Q ∈ S, Q.ord2 f * P.ord2 (m.digitIndex (t Q)) := fun f hfNeZero3 => by
    obtain ⟨i0, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := pr (·.ord2 f) S subset_rfl
    have := val_norm_eq_one_of_fiber m (P := P) (f := f / ∏ Q ∈ S, t Q ^ Q.ord2 f) fun Q h => by
      rw [map_div₀, Q.v_eq_sum_V hfNeZero3, Q.v_eq_sum_V i0, alpha_add_three_le_two_pow_I_two Q (hS.2 h), Finset.sum_ite_eq', if_pos (hS.2 h),
        div_self WithZero.exp_ne_zero]
    rw [← div_mul_cancel₀ f i0, norm_mul3, P.order_mul3 (norm_ne_zero m (div_ne_zero hfNeZero3 i0)) (norm_ne_zero m i0), one_le_I_two,
      Place2.ord2, this, div_mul_cancel₀ f i0]
    simp
  have k := key _ ((_root_.map_ne_zero m.φ).2 P.uniformizer_spec.2.2)
  rw [show m.digitIndex (m.φ P.u) = _ from Algebra.norm_algebraMap P.u, finrank_induced_algebra_eq_degree, ← zpow_natCast, P.order_zpow2,
    P.uniformizer_spec.2.1, mul_one, ← sum_ramification_eq_degree m P, Finset.sum_congr rfl fun Q h =>
      show Q.ord2 (m.φ P.u) * _ = m.e Q * P.ord2 (m.digitIndex (t Q)) by
        rw [FunctionFieldMorphism.e, hS.1 h]] at k
  have one : ∀ Q ∈ S, 1 ≤ P.ord2 (m.digitIndex (t Q)) := fun Q h =>
    (P.order_pos_iff_valuation_lt_one (norm_ne_zero m (t0 Q h))).2 ((norm_integral_and_lt_one_of_fiber m fun Q' h' => by
      rw [ht Q Q' (hS.2 h'), ← WithZero.exp_zero, WithZero.exp_le_exp]
      split_ifs <;> simp).2 Q (hS.1 h) (by
      rw [ht Q Q h, if_pos rfl, ← WithZero.exp_zero, WithZero.exp_lt_exp]; simp))
  have := (Finset.sum_eq_sum_iff_of_le fun Q h =>
    le_mul_of_one_le_right (m.ramification_index_pos Q).le (one Q h)).1 k
  rw [key f hfNeZero3]
  exact Finset.sum_congr rfl fun Q h => by
    rw [mul_left_cancel₀ (m.ramification_index_pos Q).ne' ((this Q h).symm.trans (mul_one _).symm), mul_one]

theorem exists_monic_norm_residue_polynomial {f : E} (hf : ∀ Q, m.upper_companion Q = P → Q.1 f ≤ 1) : ∃ χ : k[X], χ.Monic ∧
    χ.natDegree = m.indexWeight ∧ (∀ c, χ.eval c = P.ev (m.digitIndex (m.φ (algebraMap k F c) - f))) ∧
    ∀ c (n : ℕ), (∀ c', P.1 (m.digitIndex (m.φ (algebraMap k F c' * P.u + algebraMap k F c) - f)) ≤
      WithZero.exp (-n : ℤ)) → (X - C c) ^ n ∣ χ := by
  let _ := m.φ.toAlgebra
  have := finite_dimensional_induced_algebra m
  let p := (Algebra.lmul F E f).charpoly
  have ev : ∀ x, p.eval x = m.digitIndex (m.φ x - f) := fun x => by
    rw [LinearMap.eval_charpoly, ← (Algebra.lmul F E).commutes, ← map_sub]
    rfl
  have hConstLe7 : ∀ c, P.1 (algebraMap k F c) ≤ 1 := fun c => (P.order_nonneg_iff_valuation_le_one2 _).1 (P.order_algebraMap _).ge
  obtain ⟨q, hLifts, hNatDeg, hMonic⟩ := lifts_and_natDegree_eq_and_monic
    (f := P.1.valuationSubring.subtype) ((lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, show P.1 (p.coeff j) ≤ 1 by
      simpa only [one_pow, mul_one] using val_coeff_mul_pow_le_of_eval_le P p 1 (fun c => by
        rw [ev, mul_one, m.comm]
        exact (norm_integral_and_lt_one_of_fiber m fun Q h => Q.1.map_sub_le ((Q.order_nonneg_iff_valuation_le_one2 _).1 (Q.order_algebraMap _).ge)
          (hf Q h)).1) j⟩, rfl⟩) (LinearMap.charpoly_monic _)
  obtain ⟨ρ, hρ⟩ := P.exists_residue_ring_hom
  have r : ∀ c, ρ ⟨_, hConstLe7 c⟩ = c := fun c => (hρ _).trans (P.ev_eq_of_residue (by simp))
  refine ⟨q.map ρ, hMonic.map ρ, by rw [hMonic.natDegree_map, hNatDeg, LinearMap.charpoly_natDegree, finrank_induced_algebra_eq_degree],
    fun c => ?_, fun c n h => X_sub_C_pow_dvd_iff.2 (X_pow_dvd_iff.2 fun j hj => ?_)⟩
  · rw [← ev, ← hLifts]
    conv_lhs => rw [← r c, eval_map_apply, hρ]
    exact congrArg _ (eval_map_apply P.1.valuationSubring.subtype ⟨_, hConstLe7 c⟩).symm
  · have := val_coeff_mul_pow_le_of_eval_le P (p.comp (X + C (algebraMap k F c))) P.u (fun c' => by simpa [ev] using h c') j
    have e : p.comp (X + C (algebraMap k F c)) =
        (q.comp (X + C ⟨_, hConstLe7 c⟩)).map P.1.valuationSubring.subtype := by simp [map_comp, hLifts]
    have e' : (q.map ρ).comp (X + C c) = (q.comp (X + C ⟨_, hConstLe7 c⟩)).map ρ := by simp [map_comp, r]
    rw [e, coeff_map, map_mul, map_pow, P.uniformizer_spec.1, ← WithZero.exp_nsmul,
      ← le_div_iff₀ WithZero.exp_pos, ← WithZero.exp_sub] at this
    rw [e', coeff_map, hρ]
    refine P.ev_eq_of_residue (((congrArg P.1 (by rw [map_zero, sub_zero]; rfl)).trans_le this).trans_lt ?_)
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    simp
    omega

theorem ev_norm_prod_of_ramification_bound {f : E} (hf : ∀ Q, m.upper_companion Q = P → Q.1 f ≤ 1)
    (h : ∀ Q, m.upper_companion Q = P → Q.1 (f - algebraMap k' E (Q.ev f)) ≤ WithZero.exp (-m.e Q)) :
    m.σ (P.ev (m.digitIndex f)) = ∏ Q ∈ (m.finite_preimage P).toFinset, Q.ev f ^ m.e Q := by
  classical
  obtain ⟨χ, c1, c2, hValLt3, hCoeffBound⟩ := exists_monic_norm_residue_polynomial m (P := P) (f := -f) (by simpa using hf)
  set S := (m.finite_preimage P).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.upper_companion Q = P := (m.finite_preimage P).mem_toFinset
  have hCastToNatE : ∀ Q, ((m.e Q).toNat : ℤ) = m.e Q := fun Q => Int.toNat_of_nonneg (m.ramification_index_pos Q).le
  let c := fun Q : Place2 k' E => -m.σ.symm (Q.ev f)
  have d : ∏ Q ∈ S, (X - C (c Q)) ^ (m.e Q).toNat ∣ χ := by
    rw [← Finset.prod_fiberwise_of_maps_to fun Q h => Finset.mem_image_of_mem c h,
      Finset.prod_congr rfl fun a _ => (Finset.prod_congr rfl fun Q h => by
        rw [(Finset.mem_filter.1 h).2]).trans (Finset.prod_pow_eq_pow_sum ..)]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ n => (pairwise_coprime_X_sub_C
      Function.injective_id n).pow) fun a _ => hCoeffBound a _ fun c' => ?_
    set g := m.φ (algebraMap k F c' * P.u + algebraMap k F a) - -f with hg
    rcases eq_or_ne g 0 with z | hGammaNeZero2
    · let _ := m.φ.toAlgebra
      have := finite_dimensional_induced_algebra m
      simp [z, FunctionFieldMorphism.digitIndex]
    have hConstLe7 : ∀ (Q : Place2 k' E) a, Q.1 (algebraMap k' E a) ≤ 1 := fun Q a =>
      (Q.order_nonneg_iff_valuation_le_one2 _).1 (Q.order_algebraMap _).ge
    have u : ∀ Q ∈ S, Q.1 (m.φ (algebraMap k F c' * P.u)) ≤ WithZero.exp (-m.e Q) := fun Q k => by
      rw [map_mul, map_mul, m.comm, Q.v_eq_sum_V ((_root_.map_ne_zero m.φ).2 P.uniformizer_spec.2.2), ← hS.1 k]
      exact mul_le_of_le_one_left' (hConstLe7 Q _)
    rw [P.v_eq_sum_V (norm_ne_zero m hGammaNeZero2), WithZero.exp_le_exp, neg_le_neg_iff, order_norm_eq_sum_fiber, Nat.cast_sum,
      Finset.sum_filter]
    refine Finset.sum_le_sum fun Q k => ?_
    split_ifs with e
    · rw [hCastToNatE, ← neg_le_neg_iff (α := ℤ), ← WithZero.exp_le_exp, ← Q.v_eq_sum_V hGammaNeZero2, hg, map_add, ← e, m.comm (c Q),
        map_neg, RingEquiv.apply_symm_apply, map_neg, sub_neg_eq_add, add_assoc, neg_add_eq_sub]
      exact Q.1.map_add_le (u Q k) (h Q (hS.1 k))
    · rw [Q.order_nonneg_iff_valuation_le_one2, hg, map_add, m.comm a]
      refine Q.1.map_sub_le (Q.1.map_add_le ((u Q k).trans ?_) (hConstLe7 Q _)) (by simpa using hf Q (hS.1 k))
      rw [← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]
      exact (m.ramification_index_pos Q).le
  have := congrArg (eval 0) (eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _) c1 d (by
      rw [c2, natDegree_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _]
      simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
      exact_mod_cast ((sum_ramification_eq_degree m P).symm.trans (Finset.sum_congr rfl fun Q _ => (hCastToNatE Q).symm)).le))
  rw [hValLt3, map_zero, map_zero, zero_sub, neg_neg] at this
  rw [this, eval_prod, map_prod]
  exact Finset.prod_congr rfl fun Q _ => by simp [c, ← zpow_natCast, hCastToNatE]

theorem ev_norm_eq_one_of_congr_one {f : E} (hf : ∀ Q, m.upper_companion Q = P → Q.1 (f - 1) < 1) : P.ev (m.digitIndex f) = 1 := by
  obtain ⟨χ, c1, -, hValLt3, -⟩ := exists_monic_norm_residue_polynomial m (P := P) (f := 1 - f) fun Q h =>
    (Q.1.map_sub_swap _ _).trans_le (hf Q h).le
  have := hValLt3 1
  rw [map_one, map_one, sub_sub_cancel, (IsAlgClosed.splits χ).eval_eq_prod_roots_of_monic c1] at this
  refine this.symm.trans (Multiset.prod_eq_one fun x hx => ?_)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  refine sub_eq_self.2 (by_contra fun a0 => ?_)
  have u := val_norm_eq_one_of_fiber m (P := P) (f := m.φ (algebraMap k F a) - (1 - f)) fun Q h => by
    have := Q.2.2 _ ((_root_.map_ne_zero m.σ).2 a0)
    rw [m.comm, Q.1.map_sub_eq_of_lt_left (by rw [this, Q.1.map_sub_swap]; exact hf Q h), this]
  exact ((P.ev_eq_zero_iff_lt_one u.le).1 ((hValLt3 a).symm.trans (isRoot_of_mem_roots ha))).ne u

theorem FunctionFieldMorphism.push_principal_divisor_eq_div_norm (m : FunctionFieldMorphism k F k' E) (f : E) : m.push (principalDivisorOfFunction k' f) = principalDivisorOfFunction k (m.digitIndex f) := by
  classical
  ext P
  rw [principal_divisor_apply, order_norm_eq_sum_fiber, FunctionFieldMorphism.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter, ← principal_divisor_apply]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

theorem FunctionFieldMorphism.norm_regular_and_ev_eq_prod (m : FunctionFieldMorphism k F k' E) (P : Place2 k F) {f : E} (hf : ∀ Q, m.upper_companion Q = P → Q.1 f ≤ 1) :
    P.1 (m.digitIndex f) ≤ 1 ∧ m.σ (P.ev (m.digitIndex f)) = ∏ᶠ (Q) (_ : m.upper_companion Q = P), Q.ev f ^ m.e Q := by
  refine ⟨(norm_integral_and_lt_one_of_fiber m hf).1, Eq.trans ?_ (finprod_mem_eq_finite_toFinset_prod _ (m.finite_preimage P)).symm⟩
  have hS : ∀ {Q}, Q ∈ (m.finite_preimage P).toFinset ↔ m.upper_companion Q = P := (m.finite_preimage P).mem_toFinset
  by_cases z : ∃ Q, m.upper_companion Q = P ∧ Q.ev f = 0
  · obtain ⟨Q, a, b⟩ := z
    rw [(P.ev_eq_zero_iff_lt_one (norm_integral_and_lt_one_of_fiber m hf).1).2 ((norm_integral_and_lt_one_of_fiber m hf).2 Q a ((Q.ev_eq_zero_iff_lt_one (hf Q a)).1 b)),
      map_zero, Finset.prod_eq_zero (hS.2 a) (by rw [b, zero_zpow _ (m.ramification_index_pos Q).ne'])]
  push Not at z
  obtain ⟨g, hg⟩ := approx (m.finite_preimage P).toFinset (fun Q => algebraMap k' E (Q.ev f))
    fun Q => -m.e Q
  have g1 : ∀ Q, m.upper_companion Q = P → Q.1 (g - algebraMap k' E (Q.ev f)) < 1 := fun Q h => by
    rw [hg Q (hS.2 h), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]
    exact m.ramification_index_pos Q
  have g2 : ∀ Q, m.upper_companion Q = P → Q.1 g = 1 := fun Q h => by
    have := Q.2.2 _ (z Q h)
    rw [← sub_add_cancel g, Q.1.map_add_eq_of_lt_right ((g1 Q h).trans_eq this.symm), this]
  obtain ⟨Q, hQ⟩ := m.induced_place_surjective P
  have hGammaNeZero2 : g ≠ 0 := fun e => by simpa [e] using g2 Q hQ
  have hRatioSubOneLtOne : ∀ Q, m.upper_companion Q = P → Q.1 (f / g - 1) < 1 := fun Q h => by
    rw [div_sub_one hGammaNeZero2, map_div₀, g2 Q h, div_one, ← sub_sub_sub_cancel_right]
    exact Q.1.map_sub_lt (Q.valuation_sub_ev_lt_one (hf Q h)) (g1 Q h)
  rw [← div_mul_cancel₀ f hGammaNeZero2, norm_mul3, P.ev_mul (norm_integral_and_lt_one_of_fiber m fun Q h => by
      simpa [g2 Q h] using hf Q h).1 (val_norm_eq_one_of_fiber m g2).le, ev_norm_eq_one_of_congr_one m hRatioSubOneLtOne, one_mul,
    ev_norm_prod_of_ramification_bound m (fun Q h => (g2 Q h).le) fun Q h => by rw [Q.ev_eq_of_residue (g1 Q h), hg Q (hS.2 h)],
    div_mul_cancel₀ f hGammaNeZero2]
  exact Finset.prod_congr rfl fun Q h => by rw [Q.ev_eq_of_residue (g1 Q (hS.1 h))]

end coordinateData.V

end
