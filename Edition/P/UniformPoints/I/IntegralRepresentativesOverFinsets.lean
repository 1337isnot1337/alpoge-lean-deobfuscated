/- Reading edition
Shows elements of generated algebras and fields are eventually integral polynomial
expressions over finite coefficient sets, with derivative-nonvanishing relations and
derivation formulas for algebraic elements.
-/

import Mathlib
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.IntegralFinsetRepresentation
open MvPolynomial Filter Set
variable {k K σ : Type} [Field k] [Field K] [Algebra k K]
abbrev appendConstants (T : Finset k) (x : σ → K) : T ⊕ σ → K := Sum.elim (fun t => algebraMap k K t.1) x
theorem eventually_exists_int_polynomial_of_mem_adjoin {x : σ → K} {t : K} (h : t ∈ Algebra.adjoin k (range x)) : ∀ᶠ T : Finset k in atTop, ∃ P : MvPolynomial (T ⊕ σ) ℤ, aeval (appendConstants T x) P = t := by
  induction h using Algebra.adjoin_induction with
  | mem t m => exact .of_forall fun T => m.elim fun i e => ⟨X (.inr i), (aeval_X _ _).trans e⟩
  | algebraMap c => exact (eventually_ge_atTop {c}).mono fun T m => ⟨X (.inl ⟨c, m (Finset.mem_singleton_self c)⟩), aeval_X _ _⟩
  | add _ _ _ _ a b => exact (a.and b).mono fun T ⟨⟨P, p⟩, Q, q⟩ => ⟨P + Q, by rw [map_add, p, q]⟩
  | mul _ _ _ _ a b => exact (a.and b).mono fun T ⟨⟨P, p⟩, Q, q⟩ => ⟨P * Q, by rw [map_mul, p, q]⟩
theorem rational_expression_subfield_membership {x : σ → K} {t : K} (h : t ∈ IntermediateField.adjoin k (range x)) :
    ∀ᶠ T : Finset k in atTop, ∃ P Q : MvPolynomial (T ⊕ σ) ℤ, aeval (appendConstants T x) P ≠ 0 ∧ aeval (appendConstants T x) Q = aeval (appendConstants T x) P * t := by
  obtain ⟨r, a, s, b, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 h
  by_cases z : s = 0
  · exact .of_forall fun T => ⟨1, 0, by simp, by simp [z]⟩
  · exact ((eventually_exists_int_polynomial_of_mem_adjoin a).and (eventually_exists_int_polynomial_of_mem_adjoin b)).mono fun T ⟨⟨P, p⟩, Q, q⟩ => ⟨Q, P, q ▸ z, by rw [p, q, mul_div_cancel₀ _ z]⟩
theorem exists_simple_root_of_map_eval_eq_zero [CharZero K] {A : Type} [CommRing A] (φ : A →+* K) (u : K) (p : Polynomial A) (h : p.map φ ≠ 0) (z : (p.map φ).eval u = 0) :
    ∃ q : Polynomial A, (q.map φ).eval u = 0 ∧ (q.derivative.map φ).eval u ≠ 0 := by
  induction n : (p.map φ).natDegree using Nat.strong_induction_on generalizing p with
  | _ m ih =>
    by_cases d : (p.derivative.map φ).eval u = 0
    · have c : (p.map φ).natDegree ≠ 0 := fun c => h (by rw [Polynomial.eq_C_of_natDegree_eq_zero c] at z ⊢; rw [(Polynomial.eval_C).symm.trans z, map_zero])
      exact ih _ (by rw [← n, ← Polynomial.derivative_map]; exact Polynomial.natDegree_derivative_lt c) p.derivative
        (fun o => c (Polynomial.derivative_eq_zero.1 ((Polynomial.derivative_map _ _).trans o))) d rfl
    · exact ⟨p, z, d⟩
theorem opt (x : σ → K) (u : K) (p : Polynomial (MvPolynomial σ ℤ)) : ∃ R : MvPolynomial (Option σ) ℤ, aeval (fun o : Option σ => o.elim u x) R = (p.map (aeval x).toRingHom).eval u ∧
    aeval (fun o : Option σ => o.elim u x) (pderiv none R) = (p.derivative.map (aeval x).toRingHom).eval u := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q a b => exact a.elim fun R r => b.elim fun S s => ⟨R + S, by simp only [map_add, Polynomial.map_add, Polynomial.eval_add, r.1, r.2, s.1, s.2, and_self]⟩
  | monomial n a =>
    have z : pderiv none (rename some a) = 0 := pderiv_eq_zero_of_notMem_vars fun m => by
      obtain ⟨i, -, e⟩ := mem_vars_rename _ _ m
      cases e
    exact ⟨rename some a * X none ^ n, by simp [aeval_rename, Function.comp_def], by simp [z, aeval_rename, Function.comp_def, Polynomial.derivative_monomial, mul_assoc]⟩
theorem derivation_aeval_int [Fintype σ] (D : Derivation k K K) (x : σ → K) (R : MvPolynomial σ ℤ) : D (aeval x R) = ∑ o, aeval x (pderiv o R) * D (x o) := by
  classical
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q a b => simp only [map_add, a, b, add_mul, Finset.sum_add_distrib]
  | mul_X p i a => simp [a, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (aeval x)]
theorem eventually_exists_implicit_derivative_relation [CharZero K] [Fintype σ] [DecidableEq σ] {x : σ → K} {D : σ → Derivation k K K} (d : ∀ a i, D a (x i) = if a = i then 1 else 0) {u : K}
    (h : IsAlgebraic (Algebra.adjoin k (range x)) u) : ∀ᶠ T : Finset k in atTop, ∃ (R : MvPolynomial (Option (T ⊕ σ)) ℤ) (v : T → K), aeval (fun o : Option _ => o.elim u (appendConstants T x)) R = 0 ∧
      aeval (fun o : Option _ => o.elim u (appendConstants T x)) (pderiv none R) ≠ 0 ∧ ∀ a, aeval (fun o : Option _ => o.elim u (appendConstants T x)) (pderiv (some a) R) +
        Sum.elim v (D · u) a * aeval (fun o : Option _ => o.elim u (appendConstants T x)) (pderiv none R) = 0 := by
  obtain ⟨p, p0, z⟩ := h
  refine (((p.map (algebraMap _ K)).coeffs.eventually_all (p := fun c (T : Finset k) => ∃ P : MvPolynomial (T ⊕ σ) ℤ, aeval (appendConstants T x) P = c)).2 fun c m => eventually_exists_int_polynomial_of_mem_adjoin ?_).mono fun T l => ?_
  · obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 m
    rw [Polynomial.coeff_map]
    exact (p.coeff n).2
  obtain ⟨q, e⟩ := (Polynomial.mem_lifts (f := (aeval (appendConstants T x) : MvPolynomial _ ℤ →ₐ[ℤ] K).toRingHom) _).1 ((Polynomial.lifts_iff_coeffs_subset_range _).2 l)
  obtain ⟨q, a, b⟩ := exists_simple_root_of_map_eval_eq_zero _ u q (e ▸ (Polynomial.map_ne_zero_iff Subtype.val_injective).2 p0) (e ▸ (Polynomial.eval_map_algebraMap _ _).trans z)
  obtain ⟨R, r1, r2⟩ := opt (appendConstants T x) u q
  rw [← r1] at a
  rw [← r2] at b
  refine ⟨R, fun t => -aeval (fun o : Option _ => o.elim u (appendConstants T x)) (pderiv (some (.inl t)) R) / _, a, b, Sum.forall.2 ⟨fun t => by rw [Sum.elim_inl, div_mul_cancel₀ _ b, add_neg_cancel], fun i => ?_⟩⟩
  have := derivation_aeval_int (D i) (fun o : Option _ => o.elim u (appendConstants T x)) R
  rw [a, map_zero, Fintype.sum_option, Fintype.sum_sum_type] at this
  simp only [Option.elim, Sum.elim_inl, Sum.elim_inr, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, zero_add, d, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
  exact ((add_comm _ _).trans (congrArg (· + _) (mul_comm _ _))).trans this.symm
theorem exists_zero_padded_enumeration (T : Finset k) {n : ℕ} (h : T.card ≤ n) : ∃ (a : Fin n → k) (s : T ↪ Fin n), (∀ t, a (s t) = t) ∧ ∀ l, a l = 0 ∨ a l ∈ T := by
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α := T) (β := Fin n) (by simpa using h)
  refine ⟨Function.extend s Subtype.val 0, s, s.injective.extend_apply _ _, fun l => ?_⟩
  by_cases e : ∃ t, s t = l
  · obtain ⟨t, rfl⟩ := e
    exact .inr ((s.injective.extend_apply _ _ t).symm ▸ t.2)
  · exact .inl (Function.extend_apply' _ _ _ e)
end UniformPoints2.IntegralFinsetRepresentation
