/- Reading edition
Proves valuation-bound properties are closed under products and degree increase, bounds
roots via coefficients, and establishes local height bounds and generic point realizations
needed for later arguments.
-/

import P.AdditionalResults.G.GenericPointRegularityProof
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.K
open MvPolynomial Module Set
open ArithmeticBackground (Qbar)
open BoundContext (defectIdeal Over maxValuation2)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}

theorem BoundedPoleOrder.mul {z : ι → Ω} {D D' : ℕ} {a b : Ω} (h : BoundedPoleOrder k z D a) (h' : BoundedPoleOrder k z D' b) : BoundedPoleOrder k z (D + D') (a * b) := fun O o => by
  rw [map_mul, pow_add]; exact mul_le_mul' (h O o) (h' O o)
theorem BoundedPoleOrder.mono {z : ι → Ω} {D D' : ℕ} {a : Ω} (h : BoundedPoleOrder k z D a) (e : D ≤ D') : BoundedPoleOrder k z D' a := fun O o =>
  (h O o).trans (pow_le_pow_right' (le_max_left _ _) e)
theorem valuation_leadingCoeff_mul_root_le {O : ValuationSubring Ω} {p : Polynomial Ω} {a : Ω} {M} (e : p.eval a = 0)
    (h : ∀ i, O.valuation (p.coeff i) ≤ M) : O.valuation (p.leadingCoeff * a) ≤ M := by
  rcases le_or_gt (O.valuation a) 1 with h1 | h1
  · rw [map_mul]; exact (mul_le_of_le_one_right' h1).trans (h _)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_neg_eq] at e
  refine le_of_mul_le_mul_right (a := O.valuation a ^ p.natDegree) ?_ (pow_pos (one_pos.trans h1) _)
  rw [← map_pow, ← map_mul, mul_right_comm, Polynomial.leadingCoeff, ← e, neg_mul, Valuation.map_neg, Finset.sum_mul]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [mul_assoc, ← pow_succ, map_mul, map_pow, map_pow]
  exact mul_le_mul' (h i) (pow_le_pow_right' h1.le (Finset.mem_range.1 hi))
theorem exists_int_matrix_multiple [CharZero k] [Fintype σ] (hT : 2 ≤ T) (hS : filtrationScore S T) {z : ι → Ω} (hz : Top S z) (e : σ → ι)
    (ha : ∀ i, IsAlgebraicOverAdjoin3 k (z ∘ e) (z i)) {g : MvPolynomial ι k} (hg : g.totalDegree ≤ T) {a : Ω}
    (h : a = aeval z g ∨ a = (aeval z g)⁻¹) : ∃ r : MvPolynomial σ k, r.totalDegree ≤ T ^ (2 * Fintype.card ι) ∧
      aeval (z ∘ e) r ≠ 0 ∧ BoundedPoleOrder k (z ∘ e) (T ^ (2 * Fintype.card ι)) (aeval (z ∘ e) r * a) := by
  obtain ⟨J, -, hJIndep, hJSpan⟩ := exists_pair_det_eq_vanishingProduct (k := k) (z ∘ e) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨R, r1, r2, hValBound16⟩ := exists_irreducible_relation_bounded (by omega) hS (fun o : Option J => o.elim g fun j => X (e j)) (by
    rintro (_ | j); exacts [hg, (totalDegree_X _).trans_le (by omega)]) hz (by simp only [Option.elim_some, aeval_X]; exact hJIndep)
    fun i => by simp only [Option.elim_some, aeval_X]; exact (ha i).trans hJSpan
  obtain ⟨p, p0, p1, p2⟩ : ∃ p : Polynomial Ω, p ≠ 0 ∧ p.eval (aeval z g) = 0 ∧ ∀ i, ∃ r : MvPolynomial σ k,
      r.totalDegree ≤ T ^ (2 * Fintype.card ι) ∧ aeval (z ∘ e) r = p.coeff i := by
    refine ⟨(optionEquivLeft k J R).map (aeval fun j : J => (z ∘ e) j : _ →ₐ[k] Ω).toRingHom,
      (Polynomial.map_ne_zero_iff hJIndep).2 ((map_ne_zero_iff _ (AlgEquiv.injective _)).2 r1.ne_zero), Eq.trans ?_ ((hValBound16 R).2 dvd_rfl),
      fun i => ⟨rename (↑) ((optionEquivLeft k J R).coeff i), (totalDegree_rename_le _ _).trans
        ((totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans (r2.trans (succ_mul_pow_le_pow_two_mul hT _))), by
          rw [aeval_rename, Polynomial.coeff_map]; rfl⟩⟩
    clear r1 r2 hValBound16
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q a b => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, a, b]
    | mul_X p o a =>
      simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, a]
      cases o <;> simp
  obtain ⟨p', q0, quotOfSize_one, hDvd28⟩ : ∃ p' : Polynomial Ω, p' ≠ 0 ∧ p'.eval a = 0 ∧ ∀ i, ∃ j, p'.coeff i = p.coeff j := by
    by_cases h0 : a = aeval z g
    · exact ⟨p, p0, h0 ▸ p1, fun i => ⟨i, rfl⟩⟩
    · have h1 := h.resolve_left h0
      letI := invertibleOfNonzero (show aeval z g ≠ 0 from fun e => h0 (by rw [h1, e, inv_zero]))
      exact ⟨p.reverse, mt Polynomial.reverse_eq_zero.1 p0, h1 ▸ (Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id Ω) _ p).2 p1,
        fun i => ⟨_, p.coeff_reverse i⟩⟩
  choose r d1 d2 using p2
  obtain ⟨j, hj⟩ := hDvd28 p'.natDegree
  refine ⟨r j, d1 j, by rw [d2, ← hj]; exact Polynomial.leadingCoeff_ne_zero.2 q0, fun O o => ?_⟩
  rw [d2, ← hj]
  refine valuation_leadingCoeff_mul_root_le quotOfSize_one fun i => ?_
  obtain ⟨l, hl⟩ := hDvd28 i
  rw [hl, ← d2]
  exact valuation_aeval_le_of_degree_le _ (d1 l) O o
theorem local_height_bound_holds : IntegralityDegreeBound := fun ι κ _ _ => ⟨2 * (2 * (Fintype.card ι + 1)), fun T S Ω _ _ z e q hT hS hz ha hq _ => by
  classical
  choose r r1 r2 hValBound16 using fun o : Option ι => exists_int_matrix_multiple hT hS hz e ha (g := o.elim q X) (a := o.elim (aeval z q)⁻¹ z)
    (by cases o; exacts [hq, (totalDegree_X _).trans_le (by omega)]) (by cases o <;> simp)
  have d : ∀ s : Finset (Option ι), (∏ o ∈ s, r o).totalDegree + T ^ (2 * Fintype.card ι) ≤ T ^ (2 * (2 * (Fintype.card ι + 1))) :=
    fun s => (Nat.add_le_add_right ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun o _ => r1 o)) _).trans (by
      have := s.card_le_univ
      rw [Fintype.card_option] at this
      rw [smul_eq_mul, ← Nat.succ_mul]
      exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))).trans (succ_mul_pow_le_pow_two_mul hT _))
  have h : ∀ o : Option ι, BoundedPoleOrder Qbar (z ∘ e) _ (aeval (z ∘ e) (∏ o, r o) * o.elim (aeval z q)⁻¹ z) := fun o => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ o), map_mul, mul_assoc]
    exact ((valuation_aeval_le_of_degree_le _ le_rfl).mul (hValBound16 o)).mono (d _)
  exact ⟨∏ o, r o, (Nat.le_add_right _ _).trans (d _), by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => r2 o,
    fun i => h (some i), by rw [div_eq_mul_inv]; exact h none⟩⟩
theorem smallPointGapAndCounting_holds2 : AlgebraicFiberCountBound2 := fun N => ⟨Fintype.card (Fin N ⊕ Fin N), fun T S Ω _ _ ξ hT hS _ => by
  refine le_trans (encard_le_encard_of_injOn (f := Sum.elim ξ) (fun _ h => ?_) fun _ _ _ _ h => funext fun l => congrFun h (.inr l))
    (first_joint_of_inputs (by omega) hS (fun a => X (.inl a)) (fun a => (totalDegree_X _).trans_le (by omega)) ξ)
  exact ⟨h.1, by simp only [aeval_X, Sum.elim_inl], Sum.forall.2 ⟨isAlgebraic_coord ξ, h.2⟩⟩⟩
theorem generic_pair_witness_holds : GenericPointLifting := fun N => by
  obtain ⟨c, hc⟩ := eliminationDegreeBound_holds (Fin N ⊕ Fin N) (Fin N)
  refine ⟨2 * Fintype.card (Fin N ⊕ Fin N) + c, fun T S hT hS => ?_⟩
  have key : ∀ e : Fin N → Fin N ⊕ Fin N, ∃ q : hMulBound6 N, q ≠ 0 ∧ q.totalDegree ≤ T ^ (2 * Fintype.card (Fin N ⊕ Fin N) + c) ∧
      ∀ Q ∈ (Ideal.span S).minimalPrimes, rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0 := fun e => by
    have : ∀ Q ∈ (Ideal.span S).minimalPrimes, ∃ q : hMulBound6 N, q ≠ 0 ∧ q.totalDegree ≤ T ^ c ∧
        (rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0) := fun Q hQ => by
      obtain ⟨L, _, _, _, z, rfl⟩ := BoundContext.D.trivialAbelianVariety hQ.1.1
      simp only [mem_defect_ideal_iff, aeval_rename]
      by_cases i : AlgIndependent (z ∘ e)
      · exact ⟨1, one_ne_zero, by simp, fun _ => algebraicIndependent_iff.1 i⟩
      · obtain ⟨q, a, b, d⟩ := hc T S L z (fun a => X (e a)) hT hS (top_iff_adjoin_eq_top.2 hQ)
          (fun a => (totalDegree_X _).trans_le (by omega)) (by simp only [aeval_X]; exact i)
        simp only [aeval_X] at d
        exact ⟨q, a, b, fun n => (n d).elim⟩
    choose! q quotOfSize_one hDvd28 hUpper39 using this
    have f := (Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _
    refine ⟨∏ Q ∈ f.toFinset, q Q, Finset.prod_ne_zero_iff.2 fun Q hQ => quotOfSize_one Q (f.mem_toFinset.1 hQ), (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun Q hQ => hDvd28 Q (f.mem_toFinset.1 hQ)).trans ?_), fun Q hQ n => hUpper39 Q hQ fun m => n ?_⟩
    · rw [pow_add]; exact Nat.mul_le_mul_right _ (card_minimalPrimes_le_pow hT hS _ (by simp))
    · rw [map_prod]; exact Ideal.prod_mem _ (f.mem_toFinset.2 hQ) m
  obtain ⟨q, quotOfSize_one, hDvd28, hUpper39⟩ := key .inl
  obtain ⟨q', hProduct, hTwoDiv, hQSpec⟩ := key .inr
  refine ⟨q, q', quotOfSize_one, hProduct, hDvd28, hTwoDiv, fun a b h ha hb => ?_⟩
  haveI : (defectIdeal Qbar (Sum.elim a b)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := defectIdeal Qbar (Sum.elim a b)) (Ideal.span_le.2 h)
  obtain ⟨L, _, _, _, z, rfl⟩ := BoundContext.D.trivialAbelianVariety hQ.1.1
  refine ⟨L, _, _, ‹_›, z ∘ .inl, z ∘ .inr, algebraicIndependent_iff.2 fun P hP => hUpper39 _ hQ (fun m => ha ?_) P ?_,
    algebraicIndependent_iff.2 fun P hP => hQSpec _ hQ (fun m => hb ?_) P ?_, ?_⟩
  · have := mem_defect_ideal_iff.1 (le m)
    rwa [aeval_rename] at this
  · rwa [mem_defect_ideal_iff, aeval_rename]
  · have := mem_defect_ideal_iff.1 (le m)
    rwa [aeval_rename] at this
  · rwa [mem_defect_ideal_iff, aeval_rename]
  · rw [Sum.elim_comp_inl_inr]; exact ⟨(top_iff_adjoin_eq_top.2 hQ).1, le⟩
theorem realize_generic_fiber_point_holds : SpecializationExtension := fun N Ω Ω' _ _ _ _ _ ξ hXi η' i i' h => by
  obtain ⟨z, a, rfl, -⟩ := exists_specialization_extending (z := Sum.elim hXi η') .inl i' (Sum.forall.2 ⟨isAlgebraic_coord hXi, h⟩) i
  exact ⟨z ∘ .inr, by rwa [Sum.elim_comp_inl_inr]⟩

end
end SupplementaryConditions.K
