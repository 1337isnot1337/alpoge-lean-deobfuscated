/- Reading edition
Uses a derivative identity and disjoint polynomial fibers to show that suitable finite
sets of simple first preimages at least double at the next level.
-/

module

public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults

open MvPolynomial ComputableLemmas

namespace ProjectiveDynamics

variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveDynamics F d) (β : F)

private def criticalForm : MvPolynomial (Fin 2) F :=
  f.form 1 * pderiv 0 (f.form 0) - f.form 0 * pderiv 0 (f.form 1)

private theorem criticalForm_homogeneous : f.criticalForm.IsHomogeneous (d + (d - 1)) :=
  ((f.homogeneous 1).mul (f.homogeneous 0).pderiv).sub
    ((f.homogeneous 0).mul (f.homogeneous 1).pderiv)

private theorem eval_level_form_succ (i : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    aeval x (f.preimageForm β (i + 1)) = aeval (f.applyOverClosure x) (f.preimageForm β i) := by
  rw [preimage_form_add, iterate_forms_one, aeval_bind₁]
  rfl

private theorem level_form_derivative_identities (i : ℕ) (x : Fin 2 → AlgebraicClosure F)
    (hT : aeval (f.applyOverClosure x) (f.preimageForm β i) = 0) :
    f.applyOverClosure x 1 * aeval x (pderiv 0 (f.preimageForm β (i + 1))) =
        aeval (f.applyOverClosure x) (pderiv 0 (f.preimageForm β i)) * aeval x f.criticalForm ∧
      f.applyOverClosure x 0 * aeval x (pderiv 0 (f.preimageForm β (i + 1))) =
        -(aeval (f.applyOverClosure x) (pderiv 1 (f.preimageForm β i)) * aeval x f.criticalForm) := by
  have h := scaled_chain_rule_at_homogeneous_zero (Ψ := f.form) (f.preimage_form_isHomogeneous β i)
    (x := x) (y := f.applyOverClosure x) (fun j => rfl) hT
  have hW : f.applyOverClosure x 1 * aeval x (pderiv 0 (f.form 0)) -
      f.applyOverClosure x 0 * aeval x (pderiv 0 (f.form 1)) = aeval x f.criticalForm := by
    simp [criticalForm, applyOverClosure]
  rw [preimage_form_add, iterate_forms_one]
  rwa [hW] at h

private theorem criticalForm_ne_zero_of_simple_succ {i : ℕ} {a : AlgebraicClosure F}
    (h : f.IsSimpleFreshPreimageRoot β (i + 1) a) : aeval ![a, 1] f.criticalForm ≠ 0 := by
  intro hV
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  have hy : f.applyOverClosure ![a, 1] ≠ 0 := by simpa using iterate_apply_over_closure_ne_zero f 1 hx
  have hT : aeval (f.applyOverClosure ![a, 1]) (f.preimageForm β i) = 0 := by
    rw [← eval_level_form_succ]; exact h.1.1
  obtain ⟨h1, h0⟩ := f.level_form_derivative_identities β i _ hT
  rw [hV, mul_zero] at h1
  rw [hV, mul_zero, neg_zero] at h0
  apply hy
  funext e
  fin_cases e
  · exact (mul_eq_zero.mp h0).resolve_right h.2
  · exact (mul_eq_zero.mp h1).resolve_right h.2

private def fiberPolynomial (a : AlgebraicClosure F) : Polynomial (AlgebraicClosure F) :=
  (dehomogenize4 (f.form 0)).map (algebraMap F _) -
    Polynomial.C a * (dehomogenize4 (f.form 1)).map (algebraMap F _)

private theorem fiber_polynomial_eval (a δ : AlgebraicClosure F) :
    (f.fiberPolynomial a).eval δ = aeval ![δ, 1] (f.form 0) - a * aeval ![δ, 1] (f.form 1) := by
  simp [fiberPolynomial, Polynomial.eval_map_algebraMap, aeval_dehomogenize_one2]

private theorem eval_derivative_fiberPolynomial (a δ : AlgebraicClosure F) :
    (Polynomial.derivative (f.fiberPolynomial a)).eval δ =
      aeval ![δ, 1] (pderiv 0 (f.form 0)) - a * aeval ![δ, 1] (pderiv 0 (f.form 1)) := by
  simp [fiberPolynomial, Polynomial.derivative_map, derivative_dehomogenize_one, Polynomial.eval_map_algebraMap,
    aeval_dehomogenize_one2]

private theorem eval_of_fiberPolynomial_root {a δ : AlgebraicClosure F}
    (hδ : (f.fiberPolynomial a).IsRoot δ) :
    aeval ![δ, 1] (f.form 1) ≠ 0 ∧
      f.applyOverClosure ![δ, 1] = aeval ![δ, 1] (f.form 1) • ![a, 1] := by
  have h0 : aeval ![δ, 1] (f.form 0) = a * aeval ![δ, 1] (f.form 1) := by
    have := hδ.eq_zero
    rw [fiber_polynomial_eval, sub_eq_zero] at this
    exact this
  refine ⟨fun hc => ?_, ?_⟩
  · have := f.injective15 ![δ, 1] fun e => by fin_cases e <;> simp_all
    simpa using congrFun this 1
  · funext e
    fin_cases e <;> simp [applyOverClosure, h0, mul_comm]

private theorem fiber_targets_eq_of_common_root {a a' δ : AlgebraicClosure F}
    (h : (f.fiberPolynomial a).IsRoot δ) (h' : (f.fiberPolynomial a').IsRoot δ) : a = a' := by
  obtain ⟨hc, hy⟩ := f.eval_of_fiberPolynomial_root h
  obtain ⟨-, hy'⟩ := f.eval_of_fiberPolynomial_root h'
  have := congrFun (hy.symm.trans hy') 0
  simp only [Pi.smul_apply, smul_eq_mul] at this
  simpa [hc] using this

private theorem simple_first_preimage_of_fiber_root {i : ℕ} {a δ : AlgebraicClosure F}
    (ha : f.IsSimpleFreshPreimageRoot β i a)
    (hβ : (f.fiberPolynomial a).eval (algebraMap F _ β) ≠ 0)
    (hCriticalNe : ∀ δ, f.IsFreshPreimageRoot β (i + 1) δ → aeval ![δ, 1] f.criticalForm ≠ 0)
    (hδ : (f.fiberPolynomial a).IsRoot δ) : f.IsSimpleFreshPreimageRoot β (i + 1) δ := by
  obtain ⟨hc, hy⟩ := f.eval_of_fiberPolynomial_root hδ
  have hAevalPreimageStep : ∀ s, aeval ![δ, 1] (f.preimageForm β (s + 1)) =
      aeval ![δ, 1] (f.form 1) ^ d ^ s * aeval ![a, 1] (f.preimageForm β s) := fun s => by
    rw [eval_level_form_succ, hy, aeval_smul_of_homogeneous (f.preimage_form_isHomogeneous β s)]
  have hFresh : f.IsFreshPreimageRoot β (i + 1) δ := by
    refine ⟨by rw [hAevalPreimageStep, ha.1.1, mul_zero], fun s hs => ?_⟩
    rcases s with _ | s
    · intro h0
      apply hβ
      have : δ = algebraMap F _ β := by simpa [preimageForm, iterateForms, sub_eq_zero] using h0
      rw [← this]
      exact hδ
    · rw [hAevalPreimageStep]
      exact mul_ne_zero (pow_ne_zero _ hc) (ha.1.2 s (by omega))
  refine ⟨hFresh, fun h0 => ?_⟩
  have hT : aeval (f.applyOverClosure ![δ, 1]) (f.preimageForm β i) = 0 := by
    rw [← eval_level_form_succ]
    exact hFresh.1
  have h1 := (f.level_form_derivative_identities β i _ hT).1
  rw [h0, mul_zero, hy,
    aeval_smul_of_homogeneous ((f.preimage_form_isHomogeneous β i).pderiv)] at h1
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) ha.2) (hCriticalNe δ hFresh) h1.symm

private theorem fiber_polynomial_coeff_degree (a : AlgebraicClosure F) :
    (f.fiberPolynomial a).coeff d = aeval ![1, 0] (f.form 0) - a * aeval ![1, 0] (f.form 1) := by
  have h : ∀ G : MvPolynomial (Fin 2) F,
      aeval ![1, 0] G = algebraMap F (AlgebraicClosure F) (eval ![1, 0] G) := fun G => by
    rw [show (![1, 0] : Fin 2 → AlgebraicClosure F) = algebraMap F _ ∘ ![1, 0] by
      funext e; fin_cases e <;> simp, MvPolynomial.aeval_algebraMap_apply]
    rfl
  simp [fiberPolynomial, coeff_dehomogenize_one_eq_eval (f.homogeneous _), h]

private theorem fiber_roots_nodup_and_card {a : AlgebraicClosure F}
    (htop : (f.fiberPolynomial a).coeff d ≠ 0)
    (hSimpleRoots : ∀ δ, (f.fiberPolynomial a).IsRoot δ →
      (Polynomial.derivative (f.fiberPolynomial a)).eval δ ≠ 0) :
    (f.fiberPolynomial a).roots.Nodup ∧ (f.fiberPolynomial a).roots.card = d := by
  classical
  have hle : (f.fiberPolynomial a).natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_map]
      exact natDegree_dehomogenize_one_le (f.homogeneous 0)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_map]
      exact natDegree_dehomogenize_one_le (f.homogeneous 1)
  have hNonzero : f.fiberPolynomial a ≠ 0 := fun h => htop (by simp [h])
  have hnd : (f.fiberPolynomial a).roots.Nodup := by
    refine Multiset.nodup_iff_count_le_one.2 fun δ => ?_
    rw [Polynomial.count_roots]
    by_contra h
    have := (Polynomial.one_lt_rootMultiplicity_iff_isRoot (t := δ) hNonzero).1 (by omega)
    exact hSimpleRoots δ this.1 this.2
  rw [IsAlgClosed.card_roots_eq_natDegree]
  exact ⟨hnd, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle htop⟩

private theorem criticalForm_eq_mul_derivative {a δ : AlgebraicClosure F}
    (hδ : (f.fiberPolynomial a).IsRoot δ) :
    aeval ![δ, 1] f.criticalForm =
      aeval ![δ, 1] (f.form 1) * (Polynomial.derivative (f.fiberPolynomial a)).eval δ := by
  have h0 : aeval ![δ, 1] (f.form 0) = a * aeval ![δ, 1] (f.form 1) := by
    have := hδ.eq_zero
    rwa [fiber_polynomial_eval, sub_eq_zero] at this
  rw [eval_derivative_fiberPolynomial]
  simp only [criticalForm, map_sub, map_mul, h0]
  ring

private theorem exists_double_simple_preimage_set (hd : 2 ≤ d) {i : ℕ} {s : Finset (AlgebraicClosure F)}
    (hs : ∀ a ∈ s, f.IsSimpleFreshPreimageRoot β i a)
    (hβ : ∀ a ∈ s, (f.fiberPolynomial a).eval (algebraMap F _ β) ≠ 0)
    (htop : ∀ a ∈ s, (f.fiberPolynomial a).coeff d ≠ 0)
    (hCriticalNe : ∀ δ, f.IsFreshPreimageRoot β (i + 1) δ → aeval ![δ, 1] f.criticalForm ≠ 0) :
    ∃ s' : Finset (AlgebraicClosure F), 2 * s.card ≤ s'.card ∧
      ∀ δ ∈ s', f.IsSimpleFreshPreimageRoot β (i + 1) δ := by
  classical
  have hFiberRootSimple : ∀ a ∈ s, ∀ δ, (f.fiberPolynomial a).IsRoot δ → f.IsSimpleFreshPreimageRoot β (i + 1) δ :=
    fun a ha δ hδ => f.simple_first_preimage_of_fiber_root β (hs a ha) (hβ a ha) hCriticalNe hδ
  have hcard : ∀ a ∈ s, (f.fiberPolynomial a).roots.toFinset.card = d := fun a ha => by
    obtain ⟨hnd, hc⟩ := f.fiber_roots_nodup_and_card (htop a ha) fun δ hδ h0 =>
      hCriticalNe δ (hFiberRootSimple a ha δ hδ).1 (by rw [f.criticalForm_eq_mul_derivative hδ, h0, mul_zero])
    rw [Multiset.toFinset_card_of_nodup hnd, hc]
  refine ⟨s.biUnion fun a => (f.fiberPolynomial a).roots.toFinset, ?_, ?_⟩
  · rw [Finset.card_biUnion, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    · exact Nat.mul_le_mul_left _ hd
    · intro a _ a' _ hNonzero
      refine Finset.disjoint_left.2 fun δ h h' => hNonzero ?_
      rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at h h'
      exact f.fiber_targets_eq_of_common_root h.2 h'.2
  · intro δ hδ
    obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.1 hδ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at h
    exact hFiberRootSimple a ha δ h.2

private theorem simple_first_preimage_of_projective {i : ℕ} {x : Fin 2 → AlgebraicClosure F} (hx1 : x 1 ≠ 0)
    (h : f.isSimplePreimage β i x) (hFresh : ∀ s < i, aeval x (f.preimageForm β s) ≠ 0) :
    f.IsSimpleFreshPreimageRoot β i (x 0 / x 1) := by
  have hx : x = x 1 • ![x 0 / x 1, 1] := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp
  have hG := f.preimage_form_isHomogeneous β i
  obtain ⟨h0, k, hk⟩ := h
  rw [hx, aeval_smul_of_homogeneous hG] at h0
  rw [hx, aeval_smul_of_homogeneous hG.pderiv] at hk
  have hFactorZero := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx1)
  refine ⟨⟨hFactorZero, fun s hs hz => hFresh s hs ?_⟩, fun hConverse => ?_⟩
  · rw [hx, aeval_smul_of_homogeneous (f.preimage_form_isHomogeneous β s), hz, mul_zero]
  · have he := sum_mul_aeval_pderiv_of_homogeneous hG ![x 0 / x 1, 1]
    rw [hFactorZero, mul_zero, hConverse, mul_zero, zero_add] at he
    have hPderivZero : aeval ![x 0 / x 1, 1] (pderiv 1 (f.preimageForm β i)) = 0 := by simpa using he
    fin_cases k
    · exact hk (by simp [hConverse])
    · exact hk (by simp [hPderivZero])

private theorem first_level_at_infinity_unique {i j : ℕ} {x y : Fin 2 → AlgebraicClosure F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : x 1 = 0) (hy1 : y 1 = 0)
    (hxi : aeval x (f.preimageForm β i) = 0) (hxs : ∀ s < i, aeval x (f.preimageForm β s) ≠ 0)
    (hVanish81 : aeval y (f.preimageForm β j) = 0) (hEarlierNe : ∀ s < j, aeval y (f.preimageForm β s) ≠ 0) :
    i = j := by
  have hx0 : x 0 ≠ 0 := fun h0 => hx (by funext e; fin_cases e <;> simp [h0, hx1])
  have hy0 : y 0 ≠ 0 := fun h0 => hy (by funext e; fin_cases e <;> simp [h0, hy1])
  have hyx : y = (y 0 / x 0) • x := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp [hx1, hy1]
  have key : ∀ s, aeval y (f.preimageForm β s) = 0 ↔ aeval x (f.preimageForm β s) = 0 := fun s => by
    rw [hyx, aeval_smul_of_homogeneous (f.preimage_form_isHomogeneous β s), mul_eq_zero,
      or_iff_right (pow_ne_zero _ (div_ne_zero hy0 hx0))]
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hEarlierNe i h ((key i).2 hxi)
  · exact hxs j h ((key j).1 hVanish81)

private theorem eq_div_of_sub_mul_eq_zero {v : Fin 2 → AlgebraicClosure F} (hWitness : v ≠ 0)
    {a : AlgebraicClosure F} (h : v 0 - a * v 1 = 0) : a = v 0 / v 1 := by
  have hv1 : v 1 ≠ 0 := fun h1 => hWitness (by
    funext e
    fin_cases e
    · simpa [h1] using h
    · simpa using h1)
  field_simp
  linear_combination -h

end ProjectiveDynamics

namespace HomogeneousMap

open ProjectiveDynamics

theorem simple_preimage_growth_of_level_points : EightPreimagesFromNewLevels := by
  classical
  intro hExistsPoint3 F _ _ d f β hd hPointHyp
  choose x hx0 hxs hxf using hExistsPoint3 F d f β hd hPointHyp
  have hinf : ∀ i j, x i 1 = 0 → x j 1 = 0 → i = j := fun i j hi hj =>
    f.first_level_at_infinity_unique β (hx0 i) (hx0 j) hi hj (hxs i).1 (hxf i) (hxs j).1 (hxf j)
  have hSimpleRoot : ∀ i, x i 1 ≠ 0 → f.IsSimpleFreshPreimageRoot β i (x i 0 / x i 1) := fun i hi =>
    f.simple_first_preimage_of_projective β hi (hxs i) (hxf i)
  have hV : dehomogenize4 f.criticalForm ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, x (j + 1) 1 ≠ 0 := by
      by_contra! h
      exact absurd (hinf 1 2 (h 0) (h 1)) (by norm_num)
    intro h
    exact f.criticalForm_ne_zero_of_simple_succ β (hSimpleRoot _ hj) (by rw [← aeval_dehomogenize_one2, h, map_zero])
  have hNonzero : ∀ v : Fin 2 → AlgebraicClosure F, v ≠ 0 → f.applyOverClosure v ≠ 0 := fun v hWitness => by
    simpa using iterate_apply_over_closure_ne_zero f 1 hWitness
  set E : Finset (AlgebraicClosure F) :=
    {f.applyOverClosure ![algebraMap F _ β, 1] 0 / f.applyOverClosure ![algebraMap F _ β, 1] 1,
      f.applyOverClosure ![1, 0] 0 / f.applyOverClosure ![1, 0] 1} ∪
      ((dehomogenize4 f.criticalForm).map (algebraMap F (AlgebraicClosure F))).roots.toFinset with hEEq
  clear_value E
  have hECard : E.card ≤ 2 * d + 1 := by
    rw [hEEq]
    have hCardBound := natDegree_dehomogenize_one_le f.criticalForm_homogeneous
    refine (Finset.card_union_le _ _).trans ?_
    have := (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le (f := algebraMap F
        (AlgebraicClosure F)) (p := dehomogenize4 f.criticalForm)))
    have := Finset.card_le_two (a := f.applyOverClosure ![algebraMap F _ β, 1] 0 /
      f.applyOverClosure ![algebraMap F _ β, 1] 1) (b := f.applyOverClosure ![1, 0] 0 / f.applyOverClosure ![1, 0] 1)
    omega
  have hGoodFiber : ∀ a, a ∉ E →
      (f.fiberPolynomial a).eval (algebraMap F _ β) ≠ 0 ∧ (f.fiberPolynomial a).coeff d ≠ 0 := by
    intro a haNotMem
    constructor
    · intro h0
      rw [fiber_polynomial_eval] at h0
      have := eq_div_of_sub_mul_eq_zero (hNonzero _ fun h => by simpa using congrFun h 1) h0
      exact haNotMem (hEEq ▸ Finset.mem_union_left _ (Finset.mem_insert.2 (Or.inl this)))
    · intro h0
      rw [fiber_polynomial_coeff_degree] at h0
      have := eq_div_of_sub_mul_eq_zero (hNonzero _ fun h => by simpa using congrFun h 0) h0
      exact haNotMem (hEEq ▸ Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_singleton.2 this)))
  have hCriticalMem : ∀ δ, aeval ![δ, 1] f.criticalForm = 0 → δ ∈ E := fun δ h0 =>
    hEEq ▸ Finset.mem_union_right _ (Multiset.mem_toFinset.2 (Polynomial.mem_roots'.2
      ⟨Polynomial.map_ne_zero hV, by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, aeval_dehomogenize_one2]; exact h0⟩))
  have hFreshStep : ∀ j, (∀ e ∈ E, ¬ f.IsFreshPreimageRoot β j e) → (∀ e ∈ E, ¬ f.IsFreshPreimageRoot β (j + 1) e) →
      ∀ s : Finset (AlgebraicClosure F), (∀ a ∈ s, f.IsSimpleFreshPreimageRoot β j a) →
        ∃ s' : Finset (AlgebraicClosure F), 2 * s.card ≤ s'.card ∧
          ∀ δ ∈ s', f.IsSimpleFreshPreimageRoot β (j + 1) δ := fun j hj hj1 s hs =>
    f.exists_double_simple_preimage_set β hd hs
      (fun a ha => (hGoodFiber a fun h => hj a h (hs a ha).1).1)
      (fun a ha => (hGoodFiber a fun h => hj a h (hs a ha).1).2)
      (fun δ hδ h0 => hj1 δ (hCriticalMem δ h0) hδ)
  set badIndices := (Finset.range (8 * d + 12)).filter
    fun j => x j 1 = 0 ∨ ∃ e ∈ E, f.IsFreshPreimageRoot β j e with hSetEq19
  clear_value badIndices
  have hBadCard2 : badIndices.card ≤ 2 * d + 2 := by
    have hsub : badIndices ⊆ (Finset.range (8 * d + 12)).filter (fun j => x j 1 = 0) ∪
        E.biUnion fun e => (Finset.range (8 * d + 12)).filter fun j => f.IsFreshPreimageRoot β j e := by
      intro j hj
      obtain ⟨hjMem23, h | ⟨e, he, h⟩⟩ := Finset.mem_filter.1 (hSetEq19 ▸ hj)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hjMem23, h⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨hjMem23, h⟩⟩)
    have h1 : ((Finset.range (8 * d + 12)).filter fun j => x j 1 = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun i hi j hj =>
        hinf i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
    have h2 : (E.biUnion fun e =>
        (Finset.range (8 * d + 12)).filter fun j => f.IsFreshPreimageRoot β j e).card ≤ E.card :=
      by
      refine Finset.card_biUnion_le.trans ?_
      have hle : ∀ e ∈ E,
          ((Finset.range (8 * d + 12)).filter fun j => f.IsFreshPreimageRoot β j e).card ≤ 1 := by
        intro e _
        rw [Finset.card_le_one]
        intro i hi j hj
        exact f.fresh_preimage_root_index_unique β (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
      calc _ ≤ ∑ _e ∈ E, 1 := Finset.sum_le_sum hle
        _ = E.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨m, hm, hBlockGood⟩ : ∃ m < 2 * d + 3, ∀ j, 4 * m ≤ j → j < 4 * m + 4 → j ∉ badIndices := by
    by_contra! h
    choose j hj1 hj2 hJ6 using h
    have hsub : Finset.range (2 * d + 3) ⊆ badIndices.image (· / 4) := fun m hm' => by
      rw [Finset.mem_range] at hm'
      exact Finset.mem_image.2 ⟨j m hm', hJ6 m hm', by have := hj1 m hm'; have := hj2 m hm'; omega⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at this
    omega
  have hBlockValid : ∀ j, 4 * m ≤ j → j < 4 * m + 4 →
      x j 1 ≠ 0 ∧ ∀ e ∈ E, ¬ f.IsFreshPreimageRoot β j e := fun j hj1 hj2 => by
    have hjMem23 : j ∈ Finset.range (8 * d + 12) := Finset.mem_range.2 (by omega)
    exact ⟨fun h => hBlockGood j hj1 hj2 (hSetEq19 ▸ Finset.mem_filter.2 ⟨hjMem23, Or.inl h⟩),
      fun e he h => hBlockGood j hj1 hj2 (hSetEq19 ▸ Finset.mem_filter.2 ⟨hjMem23, Or.inr ⟨e, he, h⟩⟩)⟩
  set i := 4 * m with hi
  obtain ⟨hx1, hNoFreshFirst⟩ := hBlockValid i le_rfl (by omega)
  have g1 := (hBlockValid (i + 1) (by omega) (by omega)).2
  have g2 := (hBlockValid (i + 1 + 1) (by omega) (by omega)).2
  have hNoFreshLast := (hBlockValid (i + 1 + 1 + 1) (by omega) (by omega)).2
  obtain ⟨s₁, c₁, h₁⟩ := hFreshStep i hNoFreshFirst g1 {x i 0 / x i 1} (by simpa using hSimpleRoot i hx1)
  obtain ⟨s₂, c₂, h₂⟩ := hFreshStep (i + 1) g1 g2 s₁ h₁
  obtain ⟨s₃, c₃, h₃⟩ := hFreshStep (i + 1 + 1) g2 hNoFreshLast s₂ h₂
  rw [Finset.card_singleton] at c₁
  exact ⟨i + 1 + 1 + 1, by omega, s₃, by omega, h₃⟩

end HomogeneousMap

end ArithmeticResults
