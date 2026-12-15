/- Reading edition
Shows that Witt-coordinate derivations satisfy a Leibniz rule, preserve the subalgebra
avoiding a top variable, and conjugate to split gadgets, with weight bounds for iterated
derivation powers and p-th power identities.
-/

module
public import P.CoordinateModels.O.OneVariableSplittingOfPolynomials

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.OneVariableSplitting
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

section ring
variable {K : Type} [CommRing K] {y : CoordIndex dep}

theorem derivation_single_mul (x : CoordIndex dep) (Q R : CoordPolynomial K dep) :
    D p K (Finsupp.single x 1) (Q * R) =
      Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  simp only [diff_single_eq_sum_pderiv x (Q * R), diff_single_eq_sum_pderiv x Q, diff_single_eq_sum_pderiv x R, pderiv_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Fintype.sum_congr _ _ fun u => by ring

omit [Fintype ι] in
theorem deriv_X_mem_avoiding (hy : y.1.2 + 1 = dep y.1.1) (x u : CoordIndex dep) :
    D p K (Finsupp.single x 1) (X u) ∈ IsAdapted K y := by
  refine supported_mono ?_ (diff_single_X_triangular x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have hu := u.2
  rw [← h1] at hu
  omega

theorem deriv_mem_avoiding (hy : y.1.2 + 1 = dep y.1.1) (x : CoordIndex dep) {a : CoordPolynomial K dep}
    (ha : a ∈ IsAdapted K y) : D p K (Finsupp.single x 1) a ∈ IsAdapted K y := by
  have h1 := derivation_single_mul (p := p) x (1 : CoordPolynomial K dep) 1
  rw [mul_one, one_mul] at h1
  have h0 : D p K (Finsupp.single x 1) 1 = 0 := by linear_combination -h1
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact deriv_X_mem_avoiding hy x u
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, h0, smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [derivation_single_mul]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem deriv_last_eq_pderiv (hy : y.1.2 + 1 = dep y.1.1) (Q : CoordPolynomial K dep) :
    D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [diff_single_eq_sum_pderiv, Fintype.sum_eq_single y, (diff_single_X_triangular y y).1 rfl, one_mul]
  intro u hu
  refine mul_eq_zero_of_left ((diff_single_X_triangular y u).2.1 (or_iff_not_imp_left.2 fun h => ?_)) _
  have hl := not_not.1 h
  have hu' := u.2
  rw [hl] at hu'
  exact lt_of_le_of_ne (by omega) fun e => hu (Subtype.ext (Prod.ext hl e))

variable (K y) in
def conj (E : Module.End K (CoordPolynomial K dep)) : Polynomial (IsAdapted K y) →+ Polynomial (IsAdapted K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]

omit [Fintype ι] in
theorem conj_apply2 (E : Module.End K (CoordPolynomial K dep)) (f : Polynomial (IsAdapted K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl

omit [Fintype ι] in
theorem conj_iterate (E : Module.End K (CoordPolynomial K dep)) (i : ℕ) (Q : CoordPolynomial K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  have h : Function.Semiconj (θ K y) E (conj K y E) := fun Q => by rw [conj_apply2, fromPoly_toPoly]
  rw [← (h.iterate_right i).eq, Module.End.pow_apply]

theorem conj_isSplitGadget (hy : y.1.2 + 1 = dep y.1.1) (x : CoordIndex dep) :
    IsSplitGadget (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by simp only [conj_apply2, map_mul, derivation_single_mul, map_add, toPoly_fromPoly]
  const a := ⟨⟨_, deriv_mem_avoiding hy x a.2⟩, by rw [conj_apply2, fromPoly_C]; exact toPoly_coe ⟨_, _⟩⟩
  var := ⟨⟨_, deriv_X_mem_avoiding hy x y⟩, by rw [conj_apply2, fromPoly_X]; exact toPoly_coe ⟨_, _⟩⟩

theorem deriv_pow_mem_exactWeight {ω : ι → ℝ} {γ : ℝ} {Q : CoordPolynomial K dep} (h : Q ∈ exactWeight p dep K ω γ) (I : WittMultiIndex dep)
    (i : ℕ) : (D p K I ^ i) Q ∈ exactWeight p dep K ω (γ - i * indexWeight p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have e : γ - ↑(i + 1) * indexWeight p ω I = γ - i * indexWeight p ω I - indexWeight p ω I := by push_cast; ring
    rw [pow_succ', Module.End.mul_apply, e]
    exact diff_mem_weight_eq I ih

omit [Fintype ι] [DecidableEq ι] in
theorem coordWeight_last_slot (hy : y.1.2 + 1 = dep y.1.1) : coordWeight p y = 1 := by
  rw [coordWeight, hy]
  exact div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

theorem indexWeight_of_scaled_degree {ω : ι → ℝ} {I J : WittMultiIndex dep} {k : ℕ} (h : slotDegree p J = k • slotDegree p I) :
    indexWeight p ω J = k * indexWeight p ω I := by
  rw [indexWeight_eq_sum, indexWeight_eq_sum, h, Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun l => by simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
end ring

variable {K : Type} [Field K] [Infinite K]

theorem deriv_pow_mem_ideal_span (I : WittMultiIndex dep) (i : ℕ) {c : ℝ} (h : i * indexWeight p 1 I ≤ c) (Q : CoordPolynomial K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : WittMultiIndex dep, indexWeight p 1 J ≤ c ∧ x = D p K J Q} := by
  have hS : {E | ∃ J : WittMultiIndex dep, slotDegree p J = i • slotDegree p I ∧ E = D p K J} ⊆
      ((Ideal.span {x | ∃ J : WittMultiIndex dep, indexWeight p 1 J ≤ c ∧ x = D p K J Q}).restrictScalars K).comap
        (LinearMap.applyₗ Q) := by
    rintro _ ⟨J, hJMem, rfl⟩
    show D p K J Q ∈ Ideal.span _
    exact Ideal.subset_span ⟨J, (indexWeight_of_scaled_degree hJMem).trans_le h, rfl⟩
  exact Submodule.span_le.2 hS (deriv_pow_mem_span_scaled (p := p) (K := K) I i)

theorem exists_deriv_pow_eq_pderiv [CharP K p] {y : CoordIndex dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : CoordIndex dep, coordWeight p x * p = 1 ∧
      ∀ Q : CoordPolynomial K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, _ | j⟩, hj⟩ := y
  · exact (hy0 rfl).elim
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · rw [← coordWeight_last_slot (p := p) hy]
    simp only [coordWeight, div_mul_eq_mul_div, ← pow_succ]
  · rw [deriv_single_pow_p_eq_next l j 1 hj]
    exact deriv_last_eq_pderiv hy Q

end AuxiliaryTheory.CoordinateModels.WittPolynomials.OneVariableSplitting
