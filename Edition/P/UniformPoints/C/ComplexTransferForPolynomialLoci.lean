/- Reading edition
Shows countable characteristic-zero fields embed into ℂ and that finitely many elements
lie in such a subfield, then transfers degrees, zero loci and radical membership to deduce
uniform bounds over any algebraically closed field.
-/

import P.AdditionalResults.U.UltrafilterSpecializationAndHeights

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.LocalChartRetraction
open MvPolynomial Set Diophantine3.SpecializationStatements Cardinal

theorem copyIndex (F : Type) [Field F] [CharZero F] (h : #F ≤ ℵ₀) : Nonempty (F →+* ℂ) := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℚ F
  obtain ⟨B', hB'⟩ := exists_isTranscendenceBasis ℚ ℂ
  have c : ℵ₀ < #ℂ := mk_complex ▸ aleph0_lt_continuum
  obtain ⟨e⟩ := (Cardinal.le_def B B').1 (((mk_set_le B).trans h).trans (c.le.trans_eq
    (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hB' mk_le_aleph0 c)))
  have h3 := hB'.1.comp e e.injective
  have := hB.isAlgebraic
  let φ : Algebra.adjoin ℚ (range ((↑) : B → F)) →ₐ[ℚ] ℂ := (aeval (((↑) : B' → ℂ) ∘ e)).comp hB.1.aevalEquiv.symm.toAlgHom
  let _ := φ.toRingHom.toAlgebra
  have : FaithfulSMul (Algebra.adjoin ℚ (range ((↑) : B → F))) ℂ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h => hB.1.aevalEquiv.symm.injective (h3 h)
  exact ⟨(IsAlgClosed.lift : F →ₐ[Algebra.adjoin ℚ (range ((↑) : B → F))] ℂ)⟩

theorem small {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {S : Set k} (h : S.Finite) :
    ∃ (k₀ : Type) (_ : Field k₀) (_ : IsAlgClosed k₀) (i : k₀ →+* k) (_ : k₀ →+* ℂ), S ⊆ range i := by
  obtain ⟨j⟩ := copyIndex (Subfield.closure S) ((Subfield.cardinalMk_closure_le_max S).trans (max_le h.countable.le_aleph0 le_rfl))
  let _ := j.toAlgebra
  let i : AlgebraicClosure (Subfield.closure S) →ₐ[Subfield.closure S] k := IsAlgClosed.lift
  exact ⟨AlgebraicClosure (Subfield.closure S), inferInstance, inferInstance, i.toRingHom, (IsAlgClosed.lift : AlgebraicClosure (Subfield.closure S) →ₐ[Subfield.closure S] ℂ),
    fun a ha => ⟨_, i.commutes ⟨a, Subfield.subset_closure ha⟩⟩⟩

variable {k₀ k ι κ α : Type} [Field k₀] [Field k]
theorem total_degree_map (j : k₀ →+* k) (p : MvPolynomial ι k₀) : (map j p).totalDegree = p.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ j.injective]
theorem map_mem_locus_of_mem (j : k₀ →+* k) {q : α → MvPolynomial ι k₀} {w} {y : ι → k₀} (h : y ∈ basicLocallyClosedSet q w) : j ∘ y ∈ basicLocallyClosedSet (map j ∘ q) (map j w) :=
  ⟨fun a => (map_eval j y _).symm.trans ((congrArg j (h.1 a)).trans (map_zero j)), (map_eval j y _).symm.trans_ne ((map_ne_zero j).2 h.2)⟩
theorem mul_mem_radical_of_vanishes_on_open [IsAlgClosed k₀] [Finite ι] {q : α → MvPolynomial ι k₀} {w f} (h : ∀ y ∈ basicLocallyClosedSet q w, eval y f = 0) : w * f ∈ (Ideal.span (range q)).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := k₀), zeroLocus_span]
  intro y hy
  rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
  exact fun n => h y ⟨fun a => hy _ ⟨a, rfl⟩, n⟩
theorem up (j : k₀ →+* k) {q : α → MvPolynomial ι k₀} {w f} (h : w * f ∈ (Ideal.span (range q)).radical) :
    ∀ y ∈ basicLocallyClosedSet (map j ∘ q) (map j w), eval y (map j f) = 0 := fun y hy => by
  obtain ⟨n, hn⟩ := h
  have : (w * f) ^ n ∈ RingHom.ker ((eval y).comp (map j)) := Ideal.span_le.2 (range_subset_iff.2 hy.1) hn
  rw [RingHom.mem_ker, map_pow, map_mul] at this
  exact (mul_eq_zero.1 (eq_zero_of_pow_eq_zero this)).resolve_left hy.2
theorem exists_polynomial_eval_linear_map [Fintype κ] [Algebra k₀ k] (l : k →ₗ[k₀] k₀) (A : MvPolynomial κ k) :
    ∃ B : MvPolynomial κ k₀, B.totalDegree ≤ A.totalDegree ∧ ∀ y, eval y B = l (eval (algebraMap k₀ k ∘ y) A) := by
  refine ⟨∑ a ∈ A.support, monomial a (l (A.coeff a)),
    totalDegree_finsetSum_le fun a h => (totalDegree_monomial_le _ _).trans (le_totalDegree h), fun y => ?_⟩
  rw [eval_eq' (algebraMap k₀ k ∘ y), map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Function.comp_apply, ← map_pow, ← map_prod]
  rw [eval_monomial, Finsupp.prod_pow, mul_comm (A.coeff a), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem control_image_basicLocallyClosedSet_of_complex [IsAlgClosed k] [CharZero k] [Fintype ι] [Fintype κ] {σ C : ℕ} (π : κ → ι) (H : ∀ (α : Type) (q : α → MvPolynomial ι ℂ) w,
    (∀ a, (q a).totalDegree ≤ σ) → w.totalDegree ≤ σ → Control C ((· ∘ π) '' basicLocallyClosedSet q w)) (q : α → MvPolynomial ι k) (w : MvPolynomial ι k)
    (dq : ∀ a, (q a).totalDegree ≤ σ) (hWDegLe : w.totalDegree ≤ σ) : Control C ((· ∘ π) '' basicLocallyClosedSet q w) := by
  intro x hx P hP
  obtain ⟨n, hn⟩ := mul_mem_radical_of_vanishes_on_open (q := q) (w := w) (f := rename π P) fun y hy => (eval_rename _ _ _).trans (hP _ ⟨y, hy, rfl⟩)
  obtain ⟨T, t1, t2⟩ := Submodule.mem_span_finite_of_mem_span hn
  obtain ⟨k₀, _, _, i, j, s⟩ := small ((((finite_iUnion fun t : T => t.1.coeffs.finite_toSet).union w.coeffs.finite_toSet).union
    P.coeffs.finite_toSet).union (finite_range x))
  simp only [union_subset_iff, iUnion_subset_iff, ← mem_range_map_iff_coeffs_subset, range_subset_iff] at s
  obtain ⟨⟨⟨s, w, rfl⟩, P, rfl⟩, s'⟩ := s
  choose q₀ hq using s
  choose x₀ e using s'
  obtain rfl : i ∘ x₀ = x := funext e
  let _ := j.toAlgebra
  have r : w * rename π P ∈ (Ideal.span (range q₀)).radical := mul_mem_radical_of_vanishes_on_open fun y hy => (map_eq_zero i).1 (by
    have := up (RingHom.id k) (q := map i ∘ q₀) ⟨n, Ideal.span_mono (t := range (map i ∘ q₀)) (fun t ht => ⟨⟨t, ht⟩, hq _⟩) t2⟩ (i ∘ y)
      (by simpa only [map_id, Function.comp_def] using map_mem_locus_of_mem i hy)
    rwa [map_id, ← map_rename, ← map_eval] at this)
  have := H T (map j ∘ q₀) (map j w) (fun t => by
      obtain ⟨a, ha⟩ := t1 t.2
      rw [Function.comp_apply, total_degree_map, ← total_degree_map i, hq, ← ha]
      exact dq a) (by rwa [total_degree_map] at hWDegLe ⊢) (j ∘ x₀) (fun A dA hA => (Module.forall_dual_apply_eq_zero_iff k₀ _).1 fun l => by
      obtain ⟨B, hBDeg, hBEq⟩ := exists_polynomial_eval_linear_map l A
      refine (hBEq x₀).symm.trans ((map_eq_zero i).1 ((map_eval i _ _).trans (hx _ ((total_degree_map i B).trans_le (hBDeg.trans dA)) ?_)))
      rintro _ ⟨y, hy, rfl⟩
      have := up i (mul_mem_radical_of_vanishes_on_open (q := q₀) (w := w) (f := rename π B) fun y hy => (eval_rename _ _ _).trans ((hBEq _).trans
        ((congrArg l (hA _ ⟨_, map_mem_locus_of_mem j hy, rfl⟩)).trans (map_zero l)))) y ⟨fun t => by
          obtain ⟨a, ha⟩ := t1 t.2
          rw [Function.comp_apply, hq, ← ha]
          exact hy.1 a, hy.2⟩
      rwa [map_rename, eval_rename] at this) (map j P) (by
      rintro _ ⟨y, hy, rfl⟩
      have := up j r y hy
      rwa [map_rename, eval_rename] at this)
  rwa [← map_eval, map_eq_zero] at this ⊢
end UniformPoints2.LocalChartRetraction
