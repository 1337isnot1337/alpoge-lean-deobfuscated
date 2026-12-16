/- Reading edition
Shows that for a sufficiently large valuation at y, comparisons of valuations of bivariate
polynomial evaluations with small coefficients stabilize under suitable unit rescaling.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.CongruenceOrbitProjectors
open Polynomial
variable {V : ValuationSubring ℂ} {Z : Set ℂ} {a b x y y' : ℂ} {m n : ℕ}

variable (V Z y) in
def Control : Prop := 1 ≤ V.valuation y ∧ ∀ a ∈ Z, ∀ b ∈ Z, b ≠ 0 → V.valuation a < V.valuation b * V.valuation y
theorem Control.scaled_adjoint_product_nonneg (h : Control V Z y) (n : ℕ) : 0 < V.valuation y ^ n := pow_pos (zero_lt_one.trans_le h.1) n
theorem Control.valuation_mul_pow_lt_of_lt (h : Control V Z y) (u : a ∈ Z) (v : b ∈ Z) (z : b ≠ 0) (l : m < n) :
    V.valuation a * V.valuation y ^ m < V.valuation b * V.valuation y ^ n :=
  (mul_lt_mul_of_pos_right (h.2 a u b v z) (h.scaled_adjoint_product_nonneg m)).trans_le (by
    rw [mul_assoc, ← pow_succ']; exact mul_le_mul' le_rfl (pow_le_pow_right₀ h.1 l))
theorem Control.top (h : Control V Z y) {F : ℂ[X]} (k : ∀ i, F.coeff i ∈ Z) :
    V.valuation (F.eval y) = V.valuation F.leadingCoeff * V.valuation y ^ F.natDegree := by
  by_cases z : F = 0
  · simp [z]
  have c := leadingCoeff_ne_zero.2 z
  rw [eval_eq_sum_range, Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right, map_mul, map_pow, leadingCoeff]
  refine V.valuation.map_sum_lt ?_ fun i l => ?_
  · rw [map_mul, map_pow]; exact mul_ne_zero ((_root_.map_ne_zero _).2 c) (h.scaled_adjoint_product_nonneg _).ne'
  · simp only [map_mul, map_pow]; exact h.valuation_mul_pow_lt_of_lt (k i) (k _) c (Finset.mem_range.1 l)
theorem Control.composeLeft (h : Control V Z y) (h' : Control V Z y') {F G : ℂ[X]} (k : ∀ i, F.coeff i ∈ Z) (l : ∀ i, G.coeff i ∈ Z)
    (e : V.valuation (F.eval y) ≤ V.valuation (G.eval y)) : V.valuation (F.eval y') ≤ V.valuation (G.eval y') := by
  rw [h.top k, h.top l] at e
  rw [h'.top k, h'.top l]
  by_cases z : F.leadingCoeff = 0
  · simp [z]
  rcases lt_trichotomy F.natDegree G.natDegree with t | t | t
  · exact (h'.valuation_mul_pow_lt_of_lt (k _) (l _) (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt t)) t).le
  · rw [t] at e ⊢
    exact mul_le_mul' (le_of_mul_le_mul_right e (h.scaled_adjoint_product_nonneg _)) le_rfl
  · exact absurd e (h.valuation_mul_pow_lt_of_lt (l _) (k _) z t).not_ge
theorem representativeOrZero (h : Z.Finite) (x0 : x ≠ 0) : ∃ u, V.valuation u = 1 ∧ ∀ z ∈ Z, V.valuation x ≤ V.valuation (u * x - z) := by
  classical
  let s := insert 0 ((h.toFinset.image (· / x)).filter (· ∈ V))
  have sV : ∀ w ∈ s, V.valuation w ≤ 1 := fun w k => (V.valuation_le_one_iff w).2
    ((Finset.mem_insert.1 k).elim (· ▸ zero_mem _) fun k => (Finset.mem_filter.1 k).2)
  have d : 0 < (∏ w ∈ s, (X - C w)).degree := natDegree_pos_iff_degree_pos.1 (by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp [s])
  obtain ⟨u, e⟩ := IsAlgClosed.exists_root (∏ w ∈ s, (X - C w) - C 1) (by rw [degree_sub_C d]; exact d.ne')
  replace e : ∏ w ∈ s, V.valuation (u - w) = 1 := by
    rw [← map_prod, ← map_one V.valuation]; exact congrArg _ (by simpa [eval_prod, sub_eq_zero] using e)
  have u1 : V.valuation u ≤ 1 := le_of_not_gt fun t => by
    rw [Finset.prod_congr rfl fun w k => V.valuation.map_sub_eq_of_lt_left ((sV w k).trans_lt t), Finset.prod_const] at e
    exact (one_lt_pow₀ t (by simp [s])).ne' e
  replace e := (Finset.prod_eq_one_iff_of_le_one' fun w k => V.valuation.map_sub_le u1 (sV w k)).1 e
  refine ⟨u, by simpa using e 0 (Finset.mem_insert_self _ _), fun z k => ?_⟩
  rw [show u * x - z = (u - z / x) * x by field_simp, map_mul]
  refine le_mul_of_one_le_left' ?_
  by_cases t : z / x ∈ V
  · exact (e _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (h.mem_toFinset.2 k), t⟩))).ge
  · have t := lt_of_not_ge (mt (V.valuation_le_one_iff _).1 t)
    exact t.le.trans (V.valuation.map_sub_eq_of_lt_right (u1.trans_lt t)).ge
theorem low {F : ℂ[X]} (x1 : V.valuation x ≤ 1) (d : F.natDegree ≤ n) (h : ∀ z ∈ F.roots, V.valuation x ≤ V.valuation (y - z)) :
    V.valuation F.leadingCoeff * V.valuation x ^ n ≤ V.valuation (F.eval y) := by
  have c : F.roots.card = F.natDegree := IsAlgClosed.card_roots_eq_natDegree
  conv_rhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C c, eval_mul, eval_C, map_mul, eval_multiset_prod, map_multiset_prod,
    Multiset.map_map, Multiset.map_map]
  refine mul_le_mul' le_rfl ((pow_le_pow_right_of_le_one' x1 d).trans (.trans (by rw [Multiset.card_map, c])
    (Multiset.pow_card_le_prod fun t k => ?_)))
  obtain ⟨z, r, rfl⟩ := Multiset.mem_map.1 k
  simpa using h z r
theorem integers_mem_valuationSubring (h : IsIntegral ℤ a) : a ∈ V :=
  let ⟨b, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h.tower_top (A := V)); e ▸ b.2
def φ : MvPolynomial (Unit ⊕ Unit) ℂ →+* ℂ[X][X] := MvPolynomial.eval₂Hom (C.comp C) (Sum.elim (fun _ => C X) fun _ => X)
theorem eval_bivariate_embedding (P : MvPolynomial (Unit ⊕ Unit) ℂ) :
    ((φ P).map (evalRingHom x)).eval y = MvPolynomial.eval (Sum.elim (fun _ => x) fun _ => y) P :=
  RingHom.congr_fun (f := ((evalRingHom y).comp (mapRingHom (evalRingHom x))).comp φ)
    (MvPolynomial.ringHom_ext (by simp [φ]) (by simp [φ])) P
theorem coeff_bivariate_embedding (P : MvPolynomial (Unit ⊕ Unit) ℂ) (i j : ℕ) :
    ((φ P).coeff j).coeff i = P.coeff (Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => i) fun _ => j)) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have : φ (MvPolynomial.monomial u a) = monomial (u (.inr ())) (monomial (u (.inl ())) a) := by
      simp [φ, Finsupp.prod_fintype, ← C_mul_X_pow_eq_monomial, mul_assoc]
    rw [this, MvPolynomial.coeff_monomial, coeff_monomial, apply_ite (coeff · i), coeff_monomial, coeff_zero, ← ite_and]
    exact if_congr (by simp [Finsupp.ext_iff, Unique.forall_iff, and_comm]) rfl rfl
  | add p q a b => simp [a, b]
theorem exists_unit_bivariate_valuation_le_iff {U : Set ℂ} (fin : U.Finite) {f : ℂ} (hU : ∀ z ∈ U, f * z ∈ V ∧ f * z⁻¹ ∈ V) (xV : x ∈ V) (x0 : x ≠ 0) (y2 : 1 ≤ V.valuation y)
    (theta_mem_projective_cone : 1 < V.valuation f ^ 2 * V.valuation x ^ n * V.valuation y) : ∃ u, V.valuation u = 1 ∧ ∀ y', V.valuation y ≤ V.valuation y' →
      ∀ P Q : MvPolynomial (Unit ⊕ Unit) ℂ, (P.totalDegree ≤ n ∧ ∀ m, P.coeff m ∈ U) → (Q.totalDegree ≤ n ∧ ∀ m, Q.coeff m ∈ U) →
      (V.valuation (MvPolynomial.eval (Sum.elim (fun _ => u * x) fun _ => y) P) ≤
        V.valuation (MvPolynomial.eval (Sum.elim (fun _ => u * x) fun _ => y) Q) ↔
      V.valuation (MvPolynomial.eval (Sum.elim (fun _ => u * x) fun _ => y') P) ≤
        V.valuation (MvPolynomial.eval (Sum.elim (fun _ => u * x) fun _ => y') Q)) := by
  classical
  have le := fun {a} (h : a ∈ V) => (V.valuation_le_one_iff a).2 h
  obtain ⟨u, u1, hUxProp⟩ := representativeOrZero (V := V) (bUnion_roots_finite (RingHom.id ℂ) n fin) x0
  have hUxMem : u * x ∈ V := mul_mem ((V.valuation_le_one_iff u).1 u1.le) xV
  have hValuationMono : ∀ y', V.valuation y ≤ V.valuation y' →
      Control V {a | ∃ F : ℂ[X], (F.natDegree ≤ n ∧ ∀ i, F.coeff i ∈ U) ∧ F.eval (u * x) = a} y' := fun y' l => ⟨y2.trans l, by
    rintro _ ⟨F, k, rfl⟩ _ ⟨G, t, rfl⟩ z
    have hLeadNe : G.coeff G.natDegree ≠ 0 := leadingCoeff_ne_zero.2 (by rintro rfl; simp at z)
    have a1 : V.valuation f * V.valuation (F.eval (u * x)) ≤ 1 := by
      rw [← map_mul, eval_eq_sum_range, Finset.mul_sum]
      exact le (sum_mem fun i _ => mul_assoc f _ _ ▸ mul_mem (hU _ (k.2 i)).1 (pow_mem hUxMem i))
    have a2 := le (hU _ (t.2 G.natDegree)).2
    rw [map_mul, map_inv₀, mul_inv_le_iff₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 hLeadNe)), one_mul] at a2
    have a3 := low (y := u * x) (le xV) t.1 fun z k => hUxProp z (Set.mem_iUnion₂.2 ⟨G, t, Multiset.mem_toFinset.2 (by rwa [Polynomial.map_id])⟩)
    refine lt_of_mul_lt_mul_left' (a1.trans_lt (theta_mem_projective_cone.trans_le ?_))
    rw [pow_two, mul_assoc, mul_assoc, ← mul_assoc _ _ (V.valuation y)]
    exact mul_le_mul' le_rfl (mul_le_mul' ((mul_le_mul' a2 le_rfl).trans a3) l)⟩
  have k : ∀ P : MvPolynomial (Unit ⊕ Unit) ℂ, (P.totalDegree ≤ n ∧ ∀ m, P.coeff m ∈ U) → ∀ j, ((φ P).map (evalRingHom (u * x))).coeff j ∈
      {a | ∃ F : ℂ[X], (F.natDegree ≤ n ∧ ∀ i, F.coeff i ∈ U) ∧ F.eval (u * x) = a} := fun P r j =>
    ⟨(φ P).coeff j, ⟨natDegree_le_iff_coeff_eq_zero.2 fun i l => by_contra fun z => l.not_ge
      (((MvPolynomial.monomial_le_degreeOf (.inl ()) (MvPolynomial.mem_support_iff.2 fun t => z ((coeff_bivariate_embedding P i j).trans t))).trans
        (MvPolynomial.degreeOf_le_totalDegree P _)).trans r.1), fun i => (coeff_bivariate_embedding P i j).symm ▸ r.2 _⟩, (coeff_map (evalRingHom _) j).symm⟩
  refine ⟨u, u1, fun y' l P Q a b => ?_⟩
  simp only [← eval_bivariate_embedding]
  exact ⟨(hValuationMono y le_rfl).composeLeft (hValuationMono y' l) (k P a) (k Q b), (hValuationMono y' l).composeLeft (hValuationMono y le_rfl) (k P a) (k Q b)⟩
theorem hundred_le_lam {R N : ℕ} (xV : x ∈ V) (r : 2 ≤ R) (l : R ≤ N) (h : ((N.factorial : ℂ) * x) ^ N * y ∉ V) :
    x ≠ 0 ∧ 1 < V.valuation y ∧ 1 < V.valuation (R.factorial : ℂ) ^ 2 * V.valuation x ^ R * V.valuation y := by
  have x1 := (V.valuation_le_one_iff x).2 xV
  have f1 : ∀ k : ℕ, V.valuation (k : ℂ) ≤ 1 := fun k => (V.valuation_le_one_iff _).2 (natCast_mem V k)
  have theta_mem_projective_cone : 1 < V.valuation (R.factorial : ℂ) ^ 2 * V.valuation x ^ R * V.valuation y := by
    refine (lt_of_not_ge (mt (V.valuation_le_one_iff _).1 h)).trans_le ?_
    obtain ⟨t, e⟩ := Nat.factorial_dvd_factorial l
    simp only [e, Nat.cast_mul, map_mul, map_pow, mul_pow]
    exact mul_le_mul' (mul_le_mul' ((mul_le_of_le_one_right' (pow_le_one' (f1 t) _)).trans (pow_le_pow_right_of_le_one' (f1 _)
      (r.trans l))) (pow_le_pow_right_of_le_one' x1 l)) le_rfl
  refine ⟨?_, theta_mem_projective_cone.trans_le (mul_le_of_le_one_left' (mul_le_one' (pow_le_one' (f1 _) _) (pow_le_one' x1 _))), theta_mem_projective_cone⟩
  rintro rfl
  exact h (by rw [mul_zero, zero_pow (by omega), zero_mul]; exact zero_mem _)
theorem eventually_low_gap_top (h : a ∈ V) (z : a ≠ 0) : V.valuation y ≤ V.valuation (a⁻¹ * y) := by
  rw [map_mul, map_inv₀]
  exact le_mul_of_one_le_left' ((one_le_inv₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 z))).2 ((V.valuation_le_one_iff a).2 h))

end PureShimuraBounds2.CongruenceOrbitProjectors
