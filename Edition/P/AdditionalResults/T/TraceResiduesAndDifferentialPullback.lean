/- Reading edition
Constructs a trace map with ramification-weighted residue sums and lifts a differential in
characteristic zero to the pullback divisor plus the ramification divisor.
-/

module
public import P.AdditionalResults.F.FunctionFieldNormOrdersAndResidues

@[expose] public section

open Module IntermediateField Polynomial
open scoped WithZero NNReal
noncomputable section
namespace coordinateData.V

variable {k F k' E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [hasGraphSizeBound k' E]

theorem exists_linear_extension_vanishing {K A V : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup V]
    [Module K V] (g : A →ₗ[K] V) (l : A →ₗ[K] K) (S : Submodule K V)
    (h : ∀ a, g a ∈ S → l a = 0) : ∃ ω : V →ₗ[K] K, (∀ a, ω (g a) = l a) ∧ ∀ s ∈ S, ω s = 0 := by
  obtain ⟨φ, hφ⟩ := (LinearMap.range_dualMap_eq_dualAnnihilator_ker (S.mkQ ∘ₗ g)).ge
    ((Submodule.mem_dualAnnihilator l).2 fun a ha => h a ((Submodule.Quotient.mk_eq_zero S).1 ha))
  exact ⟨φ ∘ₗ S.mkQ, fun a => LinearMap.congr_fun hφ a, fun s hs => by
    simp [(Submodule.Quotient.mk_eq_zero S).2 hs]⟩

theorem nextCoeff_map_of_monic {A B : Type} [CommRing A] [CommRing B] [Nontrivial B] (f : A →+* B) {q : A[X]}
    (h : q.Monic) : (q.map f).nextCoeff = f q.nextCoeff := by
  rw [nextCoeff, nextCoeff, h.natDegree_map]
  split_ifs <;> simp

theorem exists_trace_with_residue_formula (m : FunctionFieldMorphism k F k' E) : ∃ T : E →+ F, (∀ a x, T (m.φ a * x) = a * T x) ∧
    ∀ (p : Place2 k F) (y : E), (∀ Q, m.upper_companion Q = p → Q.1 y ≤ 1) → p.1 (T y) ≤ 1 ∧ m.σ (p.ev (T y)) =
      ∑ Q ∈ (m.finite_preimage p).toFinset, (m.e Q : k') * Q.ev y := by
  classical
  let _ := m.φ.toAlgebra
  have := m.finite_pairs
  have : Module.Finite F E := Module.Finite.of_equiv_equiv (A₁ := m.φ.fieldRange) (B₁ := E)
    m.φ.rangeRestrictFieldEquiv.symm (RingEquiv.refl E) (RingHom.ext fun x =>
      congrArg Subtype.val (m.φ.rangeRestrictFieldEquiv.apply_symm_apply x))
  refine ⟨(Algebra.trace F E).toAddMonoidHom, fun a x => (Algebra.trace F E).map_smul a x,
    fun p y hy => ?_⟩
  let χ := LinearMap.charpoly (Algebra.lmul F E y)
  have ev : ∀ c : k, p.1 (χ.eval (algebraMap k F c)) ≤ 1 ∧ m.σ (p.ev (χ.eval (algebraMap k F c))) =
      ∏ Q ∈ (m.finite_preimage p).toFinset, (m.σ c - Q.ev y) ^ (m.e Q).toNat := fun c => by
    have e : χ.eval (algebraMap k F c) = m.digitIndex (algebraMap k' E (m.σ c) - y) := by
      rw [LinearMap.eval_charpoly, ← m.comm, FunctionFieldMorphism.digitIndex, Algebra.norm_apply,
        map_sub (Algebra.lmul F E)]
      exact congrArg (fun f => LinearMap.det (f - Algebra.lmul F E y))
        ((Algebra.lmul F E).commutes _).symm
    have c1 : ∀ (Q : Place2 k' E) a, Q.1 (algebraMap k' E a) ≤ 1 := fun Q a =>
      (Q.order_nonneg_iff_valuation_le_one2 _).1 (Q.order_algebraMap a).ge
    obtain ⟨h₁, h₂⟩ := m.norm_regular_and_ev_eq_prod p (f := algebraMap k' E (m.σ c) - y) fun Q hQ =>
      Q.1.map_sub_le (c1 Q _) (hy Q hQ)
    rw [e, h₂]
    erw [finprod_mem_eq_finite_toFinset_prod _ (m.finite_preimage p)]
    refine ⟨h₁, Finset.prod_congr rfl fun Q hQ => ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (m.ramification_index_pos Q).le, Q.ev_eq_of_residue (a := m.σ c - Q.ev y) (by
      rw [map_sub (algebraMap k' E), sub_sub_sub_cancel_left, Q.1.map_sub_swap]
      exact Q.valuation_sub_ev_lt_one (hy Q ((m.finite_preimage p).mem_toFinset.1 hQ)))]
  have cs : ∀ c : k, C (algebraMap k F c) ∈ lifts p.1.valuationSubring.subtype := fun c =>
    C_mem_lifts p.1.valuationSubring.subtype ⟨_, (p.order_nonneg_iff_valuation_le_one2 _).1 (p.order_algebraMap c).ge⟩
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq k (χ.natDegree + 1)
  have li : χ ∈ lifts p.1.valuationSubring.subtype := by
    rw [Lagrange.eq_interpolate (s := s) (v := algebraMap k F) (f := χ)
      (algebraMap k F).injective.injOn (degree_le_natDegree.trans_lt (by
        rw [hs]; exact_mod_cast Nat.lt_succ_self _)), Lagrange.interpolate_apply]
    refine sum_mem fun i _ => mul_mem (C_mem_lifts p.1.valuationSubring.subtype ⟨_, (ev i).1⟩)
      (prod_mem fun j _ => ?_)
    rw [Lagrange.basisDivisor, ← map_sub, ← map_inv₀, sub_eq_add_neg X, ← map_neg, ← map_neg]
    exact mul_mem (cs _) (add_mem (X_mem_lifts _) (cs _))
  obtain ⟨q, q₁, -, q₂⟩ := lifts_and_natDegree_eq_and_monic li (LinearMap.charpoly_monic _)
  obtain ⟨φ, hφ⟩ := p.exists_residue_ring_hom
  have e₁ : Algebra.trace F E y = -(q.nextCoeff : F) := by
    rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace F (Module.Free.chooseBasis F E),
      Matrix.trace_eq_neg_charpoly_nextCoeff, ← LinearMap.charpoly_def]
    exact congrArg _ ((congrArg _ q₁.symm).trans (nextCoeff_map_of_monic _ q₂))
  have e₂ : q.map ((m.σ : k →+* k').comp φ) =
      ∏ Q ∈ (m.finite_preimage p).toFinset, (X - C (Q.ev y)) ^ (m.e Q).toNat :=
    Polynomial.funext fun c => by
      obtain ⟨c, rfl⟩ := m.σ.surjective c
      let c' : p.1.valuationSubring := ⟨algebraMap k F c, (p.order_nonneg_iff_valuation_le_one2 _).1 (p.order_algebraMap c).ge⟩
      have z : ((m.σ : k →+* k').comp φ) c' = m.σ c := congrArg m.σ ((hφ _).trans (p.ev_eq_of_residue (by
        simp [c'])))
      have z' : ((q.eval c' : p.1.valuationSubring) : F) = χ.eval (algebraMap k F c) := by
        rw [← q₁]
        exact (eval_map_apply p.1.valuationSubring.subtype c').symm
      rw [← z, eval_map_apply, z, RingHom.comp_apply, hφ, z', RingHom.coe_coe, (ev c).2]
      simp [eval_prod]
  have e₃ := congrArg nextCoeff e₂
  rw [nextCoeff_map_of_monic _ q₂, Monic.nextCoeff_prod _ _ fun Q _ => (monic_X_sub_C _).pow _] at e₃
  change p.1 (Algebra.trace F E y) ≤ 1 ∧ m.σ (p.ev (Algebra.trace F E y)) = _
  refine ⟨by rw [e₁, Valuation.map_neg]; exact q.nextCoeff.2, ?_⟩
  rw [e₁, ← NegMemClass.coe_neg, ← hφ, map_neg, map_neg]
  refine (congrArg _ e₃).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [(monic_X_sub_C _).nextCoeff_pow, nextCoeff_X_sub_C, smul_neg, neg_neg, nsmul_eq_mul,
    ← Int.cast_natCast, Int.toNat_of_nonneg (m.ramification_index_pos Q).le]

theorem exists_differential_pull_add_ramification [CharZero k'] (m : FunctionFieldMorphism k F k' E) {functional : (Place2 k F → F) →ₗ[k] k} {W₀ : Divisor3 k F}
    (h : IsDifferentialWithDivisor functional W₀) {W : Divisor3 k' E} (hW : ∀ Q, W Q = m.e Q * W₀ (m.upper_companion Q) + (m.e Q - 1)) :
    ∃ ω, IsDifferentialWithDivisor ω W := by
  classical
  obtain ⟨T, T₁, T₂⟩ := exists_trace_with_residue_formula m
  have v₁ : ∀ (Q : Place2 k' E) (x : E), Q.1 (m.φ ((m.upper_companion Q).u ^ (W₀ (m.upper_companion Q) + 1)) * x) =
      WithZero.exp (-(W Q + 1)) * Q.1 x := fun Q x => by
    rw [map_mul, Q.v_eq_sum_V ((_root_.map_ne_zero _).2 (zpow_ne_zero _ (m.upper_companion Q).uniformizer_spec.2.2)), m.order_map,
      Place2.order_zpow2, (m.upper_companion Q).uniformizer_spec.2.1, hW]
    congr 3
    ring
  have v₂ : ∀ (p : Place2 k F) (x : E), p.1 (T (m.φ (p.u ^ (W₀ p + 1)) * x)) =
      WithZero.exp (-(W₀ p + 1)) * p.1 (T x) := fun p x => by
    rw [T₁, map_mul, p.v_eq_sum_V (zpow_ne_zero _ p.uniformizer_spec.2.2), Place2.order_zpow2, p.uniformizer_spec.2.1, mul_one]
  have lt : ∀ (a : ℤ) (x : ℤᵐ⁰), WithZero.exp (-(a + 1)) * x < 1 ↔ x ≤ WithZero.exp a := fun a x => by
    rw [WithZero.exp_neg, inv_mul_lt_iff₀ WithZero.exp_pos, mul_one, WithZero.exp_add,
      WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero]
  let g : (Place2 k F → E) →ₗ[k'] (Place2 k' E → E) := LinearMap.funLeft k' E m.upper_companion
  let l : (Place2 k F → E) →ₗ[k'] k' :=
    { toFun := fun β => m.σ (functional fun p => T (β p))
      map_add' := fun a b => by
        rw [← map_add, ← map_add]
        exact congrArg _ (congrArg _ (_root_.funext fun p => T.map_add _ _))
      map_smul' := fun c a => by
        obtain ⟨c, rfl⟩ := m.σ.surjective c
        rw [RingHom.id_apply, smul_eq_mul, ← map_mul, ← smul_eq_mul, ← map_smul]
        refine congrArg _ (congrArg _ (_root_.funext fun p => ?_))
        rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, Algebra.smul_def, ← m.comm, T₁] }
  obtain ⟨ω, ω₁, ω₂⟩ := exists_linear_extension_vanishing g l (boundedAdeleSpace W) fun β hβ => by
    refine (_root_.map_eq_zero m.σ).2 ((h.kill W₀).2 le_rfl _ fun p => ?_)
    have s : ∀ Q, m.upper_companion Q = p → Q.1 (m.φ (p.u ^ (W₀ p + 1)) * β p) < 1 := by
      rintro Q rfl
      rw [v₁, lt]
      exact hβ Q
    obtain ⟨a, b⟩ := T₂ p _ fun Q hQ => (s Q hQ).le
    rw [Finset.sum_eq_zero fun Q hQ => by
      have := s Q ((m.finite_preimage p).mem_toFinset.1 hQ)
      rw [(Q.ev_eq_zero_iff_lt_one this.le).2 this, mul_zero], _root_.map_eq_zero, p.ev_eq_zero_iff_lt_one a, v₂, lt] at b
    exact b
  refine ⟨ω, fun f => (ω₁ fun _ => f).trans ((congrArg m.σ (h.const (T f))).trans (map_zero _)),
    fun D => ⟨fun hD => ?_, fun hD α hα => ω₂ α fun Q =>
      (hα Q).trans (WithZero.exp_le_exp.2 (hD Q))⟩⟩
  intro P
  by_contra! c
  obtain ⟨x, hx⟩ := approx (m.finite_preimage (m.upper_companion P)).toFinset 0
    fun Q => if Q = P then W P + 1 else W Q
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hx
  have x₁ : P.1 x = WithZero.exp (W P + 1) := (hx P rfl).trans (by rw [if_pos rfl])
  have x₂ : ∀ Q ≠ P, m.upper_companion Q = m.upper_companion P → Q.1 x = WithZero.exp (W Q) := fun Q a b =>
    (hx Q b).trans (by rw [if_neg a])
  have s₁ : P.1 (m.φ ((m.upper_companion P).u ^ (W₀ (m.upper_companion P) + 1)) * x) = 1 := by
    rw [v₁, x₁, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  have s₂ : ∀ Q ≠ P, m.upper_companion Q = m.upper_companion P → Q.1 (m.φ ((m.upper_companion P).u ^ (W₀ (m.upper_companion P) + 1)) * x) < 1 :=
    fun Q a b => by rw [← b, v₁, lt, x₂ Q a b]
  obtain ⟨a, b⟩ := T₂ (m.upper_companion P) (m.φ ((m.upper_companion P).u ^ (W₀ (m.upper_companion P) + 1)) * x) fun Q hQ => by
    by_cases e : Q = P
    · rw [e]
      exact s₁.le
    · exact (s₂ Q e hQ).le
  rw [Finset.sum_eq_single P (fun Q hQ e => by
    have := s₂ Q e ((m.finite_preimage _).mem_toFinset.1 hQ)
    rw [(Q.ev_eq_zero_iff_lt_one this.le).2 this, mul_zero]) (by simp)] at b
  have t₁ : WithZero.exp (W₀ (m.upper_companion P)) < (m.upper_companion P).1 (T x) := by
    rw [← not_le, ← lt, ← v₂, ← Place2.ev_eq_zero_iff_lt_one _ a]
    intro z
    rw [z, map_zero] at b
    exact mul_ne_zero (Int.cast_ne_zero.2 (m.ramification_index_pos P).ne')
      (mt (P.ev_eq_zero_iff_lt_one s₁.le).1 s₁.not_lt) b.symm
  have t₀ : T x ≠ 0 := fun z => by simp [z] at t₁
  have := (h.kill (W₀ + point2 (m.upper_companion P))).1 (fun α hα => ?_) (m.upper_companion P)
  · simp at this
  have c₁ : (m.upper_companion P).1 (α (m.upper_companion P) / T x) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_le.trans_lt t₁)]
    refine (hα _).trans ?_
    rw [(m.upper_companion P).v_eq_sum_V t₀, WithZero.exp_lt_exp] at t₁
    rw [(m.upper_companion P).v_eq_sum_V t₀, WithZero.exp_le_exp]
    simpa using t₁
  have c₂ : ∀ Q, m.upper_companion Q = m.upper_companion P → Q.1 (m.φ (α (m.upper_companion P) / T x) * x) ≤ Q.1 x := fun Q hQ => by
    rw [map_mul]
    exact mul_le_of_le_one_left' (((m.over_iff_image_eq Q _).2 hQ _).2 c₁)
  generalize hz : m.φ (α (m.upper_companion P) / T x) * x = z at c₂
  have e₁ : ω (g (Pi.single (m.upper_companion P) z)) = 0 := by
    rw [← sub_add_cancel (g _) (Pi.single P z), map_add, ω₂, hD, zero_add]
    · intro Q
      by_cases e : Q = P
      · subst e
        rw [Pi.single_eq_same]
        exact (c₂ Q rfl).trans (x₁.trans_le (WithZero.exp_le_exp.2 c))
      · simp [e]
    · intro Q
      change Q.1 ((Pi.single (m.upper_companion P) z : Place2 k F → E) (m.upper_companion Q) - (Pi.single P z : Place2 k' E → E) Q) ≤ _
      by_cases e : Q = P
      · simp [e]
      by_cases e' : m.upper_companion Q = m.upper_companion P
      · rw [e', Pi.single_eq_same, Pi.single_eq_of_ne e, sub_zero]
        exact (c₂ Q e').trans (x₂ Q e e').le
      · simp [e, e']
  rw [ω₁] at e₁
  have e₂ : (fun p => T ((Pi.single (m.upper_companion P) z : Place2 k F → E) p)) =
      Pi.single (m.upper_companion P) (α (m.upper_companion P)) := _root_.funext fun p => by
    by_cases e : p = m.upper_companion P
    · rw [e, Pi.single_eq_same, Pi.single_eq_same, ← hz, T₁, div_mul_cancel₀ _ t₀]
    · simp [e]
  rw [← sub_add_cancel α (Pi.single (m.upper_companion P) (α (m.upper_companion P))), map_add, ← e₂,
    (_root_.map_eq_zero m.σ).1 e₁, add_zero, e₂]
  refine (h.kill W₀).2 le_rfl _ fun p => ?_
  by_cases e : p = m.upper_companion P
  · simp [e]
  · simpa [e, Ne.symm e] using hα p

end coordinateData.V

end
