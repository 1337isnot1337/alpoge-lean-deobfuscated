/- Reading edition
Constructs a bounded integer shear giving a nonzero polynomial a constant leading
coefficient, and controls its degree, coefficient sizes and evaluation under inverse
substitution.
-/

import P.ExplicitBounds.I.IntegralClosureSizeFramework

section

noncomputable section
namespace ArithBounds.Construction6.SumProductStateReduction2
open MvPolynomial

def shearMatrix {s : ℕ} (e : Fin s → ℕ) (P : IntPoly (s + 1)) : Polynomial (IntPoly s) :=
  finSuccEquiv ℤ s (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 :
    Fin (s + 1) → IntPoly (s + 1)) P)

def shearRingHom {s : ℕ} (e : Fin s → ℕ) : IntPoly (s + 1) →+* Polynomial (IntPoly s) :=
  (finSuccEquiv ℤ s).toRingEquiv.toRingHom.comp
    (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 :
      Fin (s + 1) → IntPoly (s + 1))).toRingHom

theorem shear_ring_hom_eq_shear_matrix {s : ℕ} (e : Fin s → ℕ) (P : IntPoly (s + 1)) : shearRingHom e P = shearMatrix e P :=
  rfl

theorem fin_succ_equiv_const {s : ℕ} (c : ℤ) : finSuccEquiv ℤ s (C c) = Polynomial.C (C c) := by
  rw [finSuccEquiv_apply, eval₂Hom_C]
  rfl

theorem shear_matrix_const {s : ℕ} (e : Fin s → ℕ) (c : ℤ) : shearMatrix e (C c) = Polynomial.C (C c) := by
  rw [shearMatrix, aeval_C, MvPolynomial.algebraMap_eq, fin_succ_equiv_const]

theorem shear_matrix_x_zero {s : ℕ} (e : Fin s → ℕ) : shearMatrix e (X 0) = Polynomial.X := by
  rw [shearMatrix, aeval_X, Fin.cases_zero, finSuccEquiv_X_zero]

theorem shear_matrix_x_succ {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    shearMatrix e (X i.succ) = Polynomial.C (X i) + Polynomial.C (C (e i : ℤ)) * Polynomial.X := by
  rw [shearMatrix, aeval_X, Fin.cases_succ, map_add, map_mul, finSuccEquiv_X_succ, finSuccEquiv_X_zero,
    fin_succ_equiv_const]

theorem nat_degree_shear_matrix_x_le_one {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (shearMatrix e (X j)).natDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [shear_matrix_x_zero]
    exact Polynomial.natDegree_X_le
  · rw [shear_matrix_x_succ, add_comm]
    exact Polynomial.natDegree_linear_le

theorem coeff_one_shear_matrix_x_zero {s : ℕ} (e : Fin s → ℕ) : (shearMatrix e (X 0)).coeff 1 = 1 := by
  rw [shear_matrix_x_zero, Polynomial.coeff_X_one]

theorem coeff_one_shear_matrix_x_succ {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    (shearMatrix e (X i.succ)).coeff 1 = C (e i : ℤ) := by
  simp [shear_matrix_x_succ]

theorem shear_matrix_eq_sum_support {s : ℕ} (e : Fin s → ℕ) (H : IntPoly (s + 1)) :
    shearMatrix e H = ∑ a ∈ H.support, Polynomial.C (C (H.coeff a)) * ∏ j, shearMatrix e (X j) ^ a j := by
  rw [← shear_ring_hom_eq_shear_matrix]
  conv_lhs => rw [H.as_sum]
  simp only [map_sum, monomial_eq, map_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    map_prod, map_pow]
  simp only [shear_ring_hom_eq_shear_matrix, shear_matrix_const]

theorem prod_pow_degree_and_top_coeff {R ι : Type} [CommRing R] (S : Finset ι)
    (g : ι → Polynomial R) (a : ι → ℕ) (hg : ∀ j, (g j).natDegree ≤ 1) :
    (∏ j ∈ S, g j ^ a j).natDegree ≤ ∑ j ∈ S, a j ∧
      (∏ j ∈ S, g j ^ a j).coeff (∑ j ∈ S, a j) = ∏ j ∈ S, (g j).coeff 1 ^ a j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp : (g j ^ a j).natDegree ≤ a j := by
      simpa using Polynomial.natDegree_pow_le_of_le (a j) (hg j)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    simpa using congrArg (· * _) (Polynomial.coeff_pow_of_natDegree_le (m := a j) (hg j))

theorem prod_coeff_one_shear_matrix_x_pow {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) :
    ∏ j, (shearMatrix e (X j)).coeff 1 ^ a j = C (∏ i, (e i : ℤ) ^ a i.succ) := by
  simp [Fin.prod_univ_succ, coeff_one_shear_matrix_x_zero, coeff_one_shear_matrix_x_succ]

theorem sum_eq_zero_add_tail_sum {s : ℕ} (a : Fin (s + 1) →₀ ℕ) :
    (a.sum fun _ k => k) = a 0 + (Finsupp.tail a).sum fun _ k => k := by
  simp [Finsupp.sum_fintype, Fin.sum_univ_succ, Finsupp.tail_apply]

def dehomogenizedTopPart {s : ℕ} (H : IntPoly (s + 1)) : IntPoly s :=
  ∑ a ∈ H.support.filter (fun a => (a.sum fun _ k => k) = H.totalDegree),
    monomial (Finsupp.tail a) (H.coeff a)

theorem eval_monomial_tail {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) (c : ℤ) :
    eval (fun i => (e i : ℤ)) (monomial (Finsupp.tail a) c) = c * ∏ i, (e i : ℤ) ^ a i.succ := by
  simp [eval_monomial, Finsupp.prod_fintype, Finsupp.tail_apply]

theorem shear_matrix_degree_and_top_coeff {s : ℕ} (e : Fin s → ℕ) (H : IntPoly (s + 1)) :
    (shearMatrix e H).natDegree ≤ H.totalDegree ∧
      (shearMatrix e H).coeff H.totalDegree = C (eval (fun i => (e i : ℤ)) (dehomogenizedTopPart H)) := by
  classical
  have key (a : Fin (s + 1) →₀ ℕ) : (∏ j, shearMatrix e (X j) ^ a j).natDegree ≤ ∑ j, a j ∧
      (∏ j, shearMatrix e (X j) ^ a j).coeff (∑ j, a j) = C (∏ i, (e i : ℤ) ^ a i.succ) := by
    obtain ⟨h1, h2⟩ := prod_pow_degree_and_top_coeff Finset.univ (fun j => shearMatrix e (X j)) a
      (nat_degree_shear_matrix_x_le_one e)
    exact ⟨h1, h2.trans (prod_coeff_one_shear_matrix_x_pow e a)⟩
  have hsum (a : Fin (s + 1) →₀ ℕ) : (a.sum fun _ k => k) = ∑ j, a j :=
    Finsupp.sum_fintype _ _ fun _ => rfl
  have hle (a) (ha : a ∈ H.support) : ∑ j, a j ≤ H.totalDegree :=
    (hsum a).symm.le.trans (le_totalDegree ha)
  rw [shear_matrix_eq_sum_support]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((key a).1.trans (hle a ha)), ?_⟩
  rw [Polynomial.finsetSum_coeff, dehomogenizedTopPart, map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [← h, hsum a, (key a).2, eval_monomial_tail, map_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((key a).1.trans_lt
      ((hle a ha).lt_of_ne (by rwa [hsum a] at h))), mul_zero]

theorem total_degree_dehomogenized_top_part_le {s : ℕ} (H : IntPoly (s + 1)) :
    (dehomogenizedTopPart H).totalDegree ≤ H.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (total_degree_monomial_le_sum _ _).trans ?_
  have h := (Finset.mem_filter.1 ha).2
  have h' := sum_eq_zero_add_tail_sum a
  omega

theorem dehomogenized_top_part_ne_zero {s : ℕ} (H : IntPoly (s + 1)) (hH : H ≠ 0) : dehomogenizedTopPart H ≠ 0 := by
  classical
  obtain ⟨a₀, ha₀, hsup⟩ := Finset.exists_mem_eq_sup H.support (support_nonempty.2 hH)
    fun a => a.sum fun _ k => k
  have hcoeff : (dehomogenizedTopPart H).coeff (Finsupp.tail a₀) = H.coeff a₀ := by
    rw [dehomogenizedTopPart, coeff_sum, Finset.sum_eq_single a₀]
    · simp
    · intro b hb hba
      rw [coeff_monomial, ite_eq_right_iff]
      intro ht
      have h1 := sum_eq_zero_add_tail_sum b
      have h2 := sum_eq_zero_add_tail_sum a₀
      have hb' := (Finset.mem_filter.1 hb).2
      rw [ht] at h1
      have h0 : b 0 = a₀ 0 := by rw [totalDegree] at hb'; omega
      exact (hba (by rw [← Finsupp.cons_tail b, ← Finsupp.cons_tail a₀, h0, ht])).elim
    · exact fun h => absurd (Finset.mem_filter.2 ⟨ha₀, hsup.symm⟩) h
  intro h
  apply mem_support_iff.1 ha₀
  rw [← hcoeff, h]
  simp

theorem exists_bounded_shear_leading_coeff_const {s : ℕ} (H : IntPoly (s + 1)) (hH : H ≠ 0) :
    ∃ (e : Fin s → ℕ) (h₀ : ℤ), (∀ i, e i ≤ H.totalDegree) ∧ h₀ ≠ 0 ∧
    (shearMatrix e H).leadingCoeff = C h₀ := by
  classical
  set D := H.totalDegree
  obtain ⟨x, hxS, hxProperty⟩ : ∃ x : Fin s → ℤ,
      (∀ i, x i ∈ (Finset.range (D + 1)).image fun k : ℕ => (k : ℤ)) ∧
        eval x (dehomogenizedTopPart H) ≠ 0 := by
    by_contra! hcon
    refine dehomogenized_top_part_ne_zero H hH (eq_zero_of_eval_zero_at_prod_finset _ _ (fun i => ?_) hcon)
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    exact (degreeOf_le_totalDegree _ i).trans (total_degree_dehomogenized_top_part_le H)
  choose k hk hkx using fun i => Finset.mem_image.1 (hxS i)
  obtain rfl : x = fun i => (k i : ℤ) := funext fun i => (hkx i).symm
  obtain ⟨h1, h2⟩ := shear_matrix_degree_and_top_coeff k H
  have hc : (shearMatrix k H).coeff D ≠ 0 := by
    rw [h2]
    exact fun h => hxProperty (C_injective (Fin s) ℤ (by rw [h, map_zero]))
  refine ⟨k, _, fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hk i)), hxProperty, ?_⟩
  rw [Polynomial.leadingCoeff, le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero hc), h2]

theorem eval_shear_matrix_eq_aeval {s : ℕ} (e : Fin s → ℕ) (P : IntPoly (s + 1)) (t : Fin (s + 1) → ℚ) :
    (shearMatrix e P).eval₂ (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0) = aeval t P := by
  have h : (Polynomial.eval₂RingHom (aeval fun i => t i.succ - e i * t 0).toRingHom
      (t 0)).comp (shearRingHom e) = (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [shear_ring_hom_eq_shear_matrix, shear_matrix_x_zero]
    · simp [shear_ring_hom_eq_shear_matrix, shear_matrix_x_succ]
  exact RingHom.congr_fun h P

theorem total_degree_aeval_le_of_degree_le_one {σ τ : Type} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, (Q i).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) :
    (aeval Q P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    (le_totalDegree ha))
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul le_rfl (hQ i)).trans (mul_one _).le)

theorem small_coeff_fin_succ_equiv {X b s : ℕ} {f : IntPoly (s + 1)} (hf : Small2 X b f) (k : ℕ) :
    Small2 X b ((finSuccEquiv ℤ s f).coeff k) := by
  classical
  refine ⟨?_, le_trans ?_ hf.2⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · simp [h]
    · exact (Nat.le_add_right _ _).trans
        ((totalDegree_coeff_finSuccEquiv_add_le f k h).trans hf.1)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) :=
      fun m m' h => by simpa using congrArg Finsupp.tail h
    calc coeffL1Norm ((finSuccEquiv ℤ s f).coeff k)
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩,
            (f.coeff m).natAbs := by
          simp [coeffL1Norm, Finset.sum_map, finSuccEquiv_coeff_coeff]
      _ ≤ coeffL1Norm f := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rwa [mem_support_iff, finSuccEquiv_coeff_coeff, ← mem_support_iff] at hm'

theorem total_degree_shear_variable_le_one {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (Fin.cases (X 0) (fun i => X i.succ + C (e i : ℤ) * X 0) j :
      IntPoly (s + 1)).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (totalDegree_X _).le
  · refine (totalDegree_add _ _).trans (max_le (totalDegree_X _).le ?_)
    rw [C_mul_X_eq_monomial]
    exact (total_degree_monomial_le_sum _ _).trans (by simp)

theorem small_shear_variable {X b s : ℕ} (e : Fin s → ℕ) (hX : 2 ≤ X) (he : ∀ i, e i ≤ b)
    (j : Fin (s + 1)) :
    Small2 X (b + 1) (Fin.cases (MvPolynomial.X 0)
      (fun i => MvPolynomial.X i.succ + C (e i : ℤ) * MvPolynomial.X 0) j : IntPoly (s + 1)) := by
  refine ⟨(total_degree_shear_variable_le_one e j).trans (by omega), ?_⟩
  have hXSucc := self_le_pow_of_two_le hX (b + 1)
  refine Fin.cases ?_ (fun i => ?_) j
  · change ArithBounds.coeffL1Norm (MvPolynomial.X 0 : IntPoly (s + 1)) ≤ _
    rw [ArithBounds.coeff_l1_norm_var]
    omega
  · simp only [Fin.cases_succ]
    refine (ArithBounds.coeff_l1_norm_add_le _ _).trans ?_
    rw [ArithBounds.coeff_l1_norm_var, C_mul_X_eq_monomial, ArithBounds.coeff_l1_norm_monomial, Int.natAbs_natCast]
    have := he i
    omega

theorem small_shear_matrix_and_nat_degree_le (hSC : SmallPolyClosure) {X b s : ℕ} (e : Fin s → ℕ) (P : IntPoly (s + 1))
    (hX : 2 ≤ X) (he : ∀ i, e i ≤ b) (hP : Small2 X b P) :
    HasSmallCoefficientsAndDegree X (b + b * (b + 1)) (shearMatrix e P) ∧ (shearMatrix e P).natDegree ≤ b := by
  have hsub := (hSC (Fin (s + 1)) X b (b + 1) P P hX).2.2.2.2.2 (Fin (s + 1)) _ hP
    (small_shear_variable e hX he)
  have hShearDegree : (shearMatrix e P).natDegree ≤ b := by
    rw [shearMatrix, natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ 0).trans
      ((total_degree_aeval_le_of_degree_le_one _ (total_degree_shear_variable_le_one e) P).trans hP.1)
  exact ⟨⟨hShearDegree.trans (Nat.le_add_right _ _), small_coeff_fin_succ_equiv hsub⟩, hShearDegree⟩

end ArithBounds.Construction6.SumProductStateReduction2
