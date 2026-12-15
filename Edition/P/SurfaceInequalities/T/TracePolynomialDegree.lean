/- Reading edition
Shows algebraic elements over an algebraically closed field are constants, traces of
integral elements are polynomials, and derives degree bounds for trace polynomials from
pole conditions.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open Module ValuedFunctionFields IntermediateField Polynomial
open scoped Classical

namespace TracePolynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem exists_const_of_is_algebraic [IsAlgClosed k] {y : K} (h : IsAlgebraic k y) :
    ∃ c : k, algebraMap k K c = y := by
  have hi : IsIntegral k y := h.isIntegral
  have h1 : (minpoly k y).natDegree = 1 := by
    have := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
    rw [degree_eq_natDegree (minpoly.ne_zero hi)] at this
    exact_mod_cast this
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h1
  exact ⟨c, hc⟩

theorem frame_x_ne_const2 (X : Frame k K) (c : k) : X.x ≠ algebraMap k K c := by
  intro h
  have h1 := X.hD
  rw [h, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem transcendental_of_ne_algebra_map2 [IsCurveFunctionField k K] {y : K} (h : ∀ c : k, y ≠ algebraMap k K c) :
    Transcendental k y := by
  have := IsCurveFunctionField.isAlgClosed2 (k := k) (F := K)
  intro ha
  obtain ⟨c, hc⟩ := exists_const_of_is_algebraic ha
  exact h c hc.symm

theorem coe_aeval_gen2 (y : K) (p : k[X]) : ((aeval (AdjoinSimple.gen k y) p : k⟮y⟯) : K) = aeval y p :=
  (aeval_algHom_apply k⟮y⟯.val (AdjoinSimple.gen k y) p).symm

theorem exists_poly_trace_of_integral {y : K} (hy : Transcendental k y) [FiniteDimensional k⟮y⟯ K] {ψ : K}
    (hψ : ψ ∈ integralClosure (Algebra.adjoin k {y}) K) :
    ∃ p : k[X], aeval (AdjoinSimple.gen k y) p = Algebra.trace k⟮y⟯ K ψ := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have : IsIntegrallyClosed (Algebra.adjoin k {y}) :=
    IsIntegrallyClosed.of_equiv (Polynomial.algEquivOfTranscendental k y hy).toRingEquiv
  have hi : IsIntegral (Algebra.adjoin k {y}) (Algebra.trace k⟮y⟯ K ψ) :=
    Algebra.isIntegral_trace hψ
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hmem : (a : K) ∈ (aeval y : k[X] →ₐ[k] K).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact a.2
  obtain ⟨p, hp⟩ := hmem
  refine ⟨p, Subtype.ext ?_⟩
  rw [coe_aeval_gen2, ← ha]
  exact hp

theorem trace_congr_of_eq {L L' : IntermediateField k K} (h : L = L') (a : K) :
    ((Algebra.trace L K a : L) : K) = ((Algebra.trace L' K a : L') : K) := by
  subst h
  rfl

theorem nat_degree_le_of_inv_relation {y : K} (hy : Transcendental k y) {p q : k[X]} {m : ℕ}
    (h : aeval y p * y⁻¹ ^ m = aeval y⁻¹ q) : p.natDegree ≤ m := by
  have hy0 : y ≠ 0 := fun h0 => hy (by rw [h0]; exact isAlgebraic_zero)
  let _ : Invertible y⁻¹ := invertibleOfNonzero (inv_ne_zero hy0)
  have hr := eval₂_reflect_mul_pow (algebraMap k K) y⁻¹ q.natDegree q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have hReflect : p * X ^ q.natDegree = reflect q.natDegree q * X ^ m := by
    apply transcendental_iff_injective.mp hy
    simp only [map_mul, map_pow, aeval_X] at h ⊢
    simp only [aeval_def] at h hr ⊢
    rw [← hr, inv_pow, inv_pow] at h
    field_simp at h
    linear_combination h
  by_cases hp0 : p = 0
  · simp [hp0]
  have h1 := congrArg natDegree hReflect
  rw [natDegree_mul_X_pow _ hp0] at h1
  have h2 : (reflect q.natDegree q * X ^ m).natDegree ≤ q.natDegree + m :=
    (natDegree_mul_le).trans (add_le_add (natDegree_reflect_le.trans (by simp)) (natDegree_X_pow_le m))
  omega

theorem upper_tail_mul_inv_pow [IsCurveFunctionField k K] (hC : FunctionFieldInputs) (X : Frame k K) {φ : K}
    (hφ : ∀ y : Place5 k K, y.OrderAtLeast3 0 X.x → y.OrderAtLeast3 0 φ) {m : ℕ}
    (hm : ∀ y : Place5 k K, ¬y.OrderAtLeast3 0 X.x → y.OrderAtLeast3 (m * y.order3 X.x) φ) (y : Place5 k K)
    (hy : y.OrderAtLeast3 0 X.x⁻¹) : y.OrderAtLeast3 0 (φ * X.x⁻¹ ^ m) := by
  by_cases h0 : y.OrderAtLeast3 0 X.x
  · simpa using y.bounded_mul67 hC.existence3 (hφ y h0) (y.regular_pow3 hC hy m)
  have hx0 : X.x ≠ 0 := fun h => h0 (Or.inl h)
  have ht : y.OrderAtLeast3 (-(m * y.order3 X.x)) (X.x⁻¹ ^ m) := by
    rw [y.upperTail_iff_of_ne_zero (pow_ne_zero _ (inv_ne_zero hx0)), y.order_pow18 hC.existence3 (inv_ne_zero hx0),
      y.valuation_order_inv hC.existence3 hx0]
    simp
  simpa using y.bounded_mul67 hC.existence3 (hm y h0) ht

end TracePolynomial

open TracePolynomial in
theorem trace_polynomial_proof : TracePolynomialStep := by
  intro hC k K _ _ _ _ X φ hφ
  have hx := frame_x_ne_const2 X
  have : FiniteDimensional k⟮X.x⟯ K := (hC.poleDegree k K X.x hx).1
  have hex := exists_poly_trace_of_integral (transcendental_of_ne_algebra_map2 hx)
    ((hC.matrixBase k K X.x φ hx).mpr hφ)
  have hIs : TracePolyRepresents X φ := Classical.epsilon_spec hex
  refine ⟨hIs, fun m hm => ?_⟩
  have hx0 : X.x ≠ 0 := fun h => hx 0 (by simp [h])
  have ht : ∀ c : k, X.x⁻¹ ≠ algebraMap k K c := by
    intro c h
    apply hx c⁻¹
    rw [map_inv₀, ← h, inv_inv]
  have : FiniteDimensional k⟮X.x⁻¹⟯ K := (hC.poleDegree k K X.x⁻¹ ht).1
  obtain ⟨q, hq⟩ := exists_poly_trace_of_integral (transcendental_of_ne_algebra_map2 ht)
    ((hC.matrixBase k K X.x⁻¹ _ ht).mpr (upper_tail_mul_inv_pow hC X hφ hm))
  have hF : k⟮X.x⁻¹⟯ = k⟮X.x⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact inv_mem (mem_adjoin_simple_self k X.x)
    · rw [adjoin_simple_le_iff]
      simpa using inv_mem (mem_adjoin_simple_self k X.x⁻¹)
  have hSmulEq : φ * X.x⁻¹ ^ m = ((AdjoinSimple.gen k X.x)⁻¹ ^ m : k⟮X.x⟯) • φ := by
    rw [Algebra.smul_def, mul_comm]
    simp
  have key : aeval X.x (translateWitt X φ) * X.x⁻¹ ^ m = aeval X.x⁻¹ q := by
    rw [← coe_aeval_gen2 X.x⁻¹ q, hq, trace_congr_of_eq hF, hSmulEq, LinearMap.map_smul, smul_eq_mul,
      IntermediateField.coe_mul, ← hIs, coe_aeval_gen2]
    simp [mul_comm]
  exact nat_degree_le_of_inv_relation (transcendental_of_ne_algebra_map2 hx) key

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
