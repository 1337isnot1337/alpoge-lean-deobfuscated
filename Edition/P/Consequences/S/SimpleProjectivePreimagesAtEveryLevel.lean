/- Reading edition
Uses finiteness of simple affine preimages at each level and forward iteration to obtain
simple projective preimages avoiding every earlier fiber under the stated hypothesis.
-/

module
public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open MvPolynomial SquarefreeHomogeneousForm ProjectiveDynamics

variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveDynamics F d) (β : F)

private theorem exists_simple_level_of_affine_root {j : ℕ} {a : AlgebraicClosure F}
    (h0 : aeval ![a, 1] (f.preimageForm β j) = 0)
    (h1 : aeval ![a, 1] (pderiv 0 (f.preimageForm β j)) ≠ 0) : ∃ τ, f.IsSimpleFreshPreimageRoot β τ a := by
  classical
  have hex : ∃ s, aeval ![a, 1] (f.preimageForm β s) = 0 := ⟨j, h0⟩
  obtain ⟨τ, hTauNonneg, hMinIdx⟩ : ∃ τ, aeval ![a, 1] (f.preimageForm β τ) = 0 ∧
      ∀ s < τ, aeval ![a, 1] (f.preimageForm β s) ≠ 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  have hTauLe14 : τ ≤ j := not_lt.mp fun h => hMinIdx j h h0
  refine ⟨τ, ⟨hTauNonneg, hMinIdx⟩, fun hdNonneg => h1 ?_⟩
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  set y : Fin 2 → AlgebraicClosure F := fun e => aeval ![a, 1] (f.iterateForms τ e) with hy
  have hyNeZero : y ≠ 0 := by rw [hy, aeval_iterate_forms]; exact iterate_apply_over_closure_ne_zero f τ hx
  have hYEq : y 0 = algebraMap F _ β * y 1 := by
    have := hTauNonneg
    simp only [preimageForm, map_sub, map_mul, aeval_C] at this
    rw [sub_eq_zero] at this
    simpa only [hy] using this
  have hy1 : y 1 ≠ 0 := fun h => hyNeZero (by funext e; fin_cases e <;> simp [hYEq, h])
  have hj : j = (j - τ) + τ := by omega
  have hT : aeval y (f.preimageForm β (j - τ)) = 0 := by
    have := h0
    rwa [hj, preimage_form_add, aeval_bind₁] at this
  have hfac := (scaled_chain_rule_at_homogeneous_zero (Ψ := f.iterateForms τ) (f.preimage_form_isHomogeneous β (j - τ))
    (x := ![a, 1]) (y := y) (fun e => rfl) hT).1
  have hW : y 1 * aeval ![a, 1] (pderiv 0 (f.iterateForms τ 0)) -
      y 0 * aeval ![a, 1] (pderiv 0 (f.iterateForms τ 1)) = 0 := by
    simp only [preimageForm, map_sub, pderiv_C_mul, map_mul, aeval_C] at hdNonneg
    rw [hYEq]
    linear_combination y 1 * hdNonneg
  rw [hW, mul_zero, ← preimage_form_add, ← hj] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left hy1

private theorem exists_simple_level_of_projective_root {j : ℕ} {x : Fin 2 → AlgebraicClosure F}
    (hx1 : x 1 ≠ 0) (h : f.isSimplePreimage β j x) : ∃ τ, f.IsSimpleFreshPreimageRoot β τ (x 0 / x 1) := by
  have hx : x = x 1 • ![x 0 / x 1, 1] := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp
  have hG := f.preimage_form_isHomogeneous β j
  obtain ⟨h0, k, hk⟩ := h
  rw [hx, aeval_smul_of_homogeneous hG] at h0
  rw [hx, aeval_smul_of_homogeneous hG.pderiv] at hk
  have hAtZero := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx1)
  refine exists_simple_level_of_affine_root f β hAtZero fun hdNonneg => ?_
  have he := sum_mul_aeval_pderiv_of_homogeneous hG ![x 0 / x 1, 1]
  rw [hAtZero, mul_zero, hdNonneg, mul_zero, zero_add] at he
  have heBound2 : aeval ![x 0 / x 1, 1] (pderiv 1 (f.preimageForm β j)) = 0 := by simpa using he
  fin_cases k
  · exact hk (by simp [hdNonneg])
  · exact hk (by simp [heBound2])

private theorem finite_simple_affine_preimages (τ : ℕ) : {a | f.IsSimpleFreshPreimageRoot β τ a}.Finite := by
  by_cases hP : dehomogenize4 (f.preimageForm β τ) = 0
  · refine Set.finite_empty.subset fun a ha => ha.2 ?_
    rw [← aeval_dehomogenize_one2, ← derivative_dehomogenize_one, hP]
    simp
  · refine ((dehomogenize4 (f.preimageForm β τ)).rootSet_finite (AlgebraicClosure F)).subset fun a ha => ?_
    rw [Polynomial.mem_rootSet, aeval_dehomogenize_one2]
    exact ⟨hP, ha.1.1⟩

private theorem exists_arbitrarily_late_simple_level (hPrimeAux : f.hasInfiniteSimpleBackwardOrbit β) (L : ℕ) :
    ∃ i ≥ L, ∃ a, f.IsSimpleFreshPreimageRoot β i a := by
  by_contra! hL
  have hsub : {P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) |
      P.rep 1 = 0}.Subsingleton := by
    intro P hP Q hQ
    have hQNonneg : Q.rep 0 ≠ 0 := fun h0 =>
      Q.rep_nonzero (by funext e; fin_cases e <;> simp_all)
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep 0 / Q.rep 0, ?_⟩
    funext e
    fin_cases e <;> simp_all
  have hinj : Set.InjOn
      (fun P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) =>
        P.rep 0 / P.rep 1)
      ({P | ∃ i, f.isSimplePreimage β i P.rep} \ {P | P.rep 1 = 0}) := by
    intro P hP Q hQ hPQ
    have hP1 : P.rep 1 ≠ 0 := hP.2
    have hQLower : Q.rep 1 ≠ 0 := hQ.2
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep 1 / Q.rep 1, ?_⟩
    simp only at hPQ
    rw [div_eq_div_iff hP1 hQLower] at hPQ
    funext e
    fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul]
    · rw [div_mul_eq_mul_div, div_eq_iff hQLower]
      linear_combination -hPQ
    · exact div_mul_cancel₀ _ hQLower
  refine ((hPrimeAux.sdiff hsub.finite).image hinj) (((Set.finite_Iio L).biUnion
    fun τ _ => finite_simple_affine_preimages f β τ).subset ?_)
  rintro _ ⟨P, ⟨⟨j, hj⟩, hP1⟩, rfl⟩
  obtain ⟨τ, hτ⟩ := exists_simple_level_of_projective_root f β hP1 hj
  refine Set.mem_biUnion (x := τ) ?_ hτ
  by_contra h
  exact hL τ (not_lt.mp h) _ hτ

private theorem simple_root_map_succ {s : ℕ} {x : Fin 2 → AlgebraicClosure F}
    (h : f.isSimplePreimage β (s + 1) x) : f.isSimplePreimage β s (f.applyOverClosure x) := by
  obtain ⟨h0, k, hk⟩ := h
  have hT : f.preimageForm β (s + 1) = bind₁ f.form (f.preimageForm β s) := by
    rw [preimage_form_add, iterate_forms_one]
  have hRealization : ∀ G, aeval x (bind₁ f.form G) = aeval (f.applyOverClosure x) G := fun G => by
    rw [aeval_bind₁]
    rfl
  refine ⟨by rw [← hRealization, ← hT]; exact h0, ?_⟩
  by_contra! imported_bound_spec
  apply hk
  rw [hT, pderiv_bind_one]
  simp [Fin.sum_univ_two, hRealization, imported_bound_spec]

private theorem simple_root_map_iterate {s : ℕ} (k : ℕ) {x : Fin 2 → AlgebraicClosure F}
    (h : f.isSimplePreimage β (s + k) x) : f.isSimplePreimage β s (f.applyOverClosure^[k] x) := by
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (simple_root_map_succ f β h)

theorem exists_simple_root_of_exact_level : NewProjectivePreimageAtEveryLevel := by
  intro F _ _ d f β _ hPrimeAux i
  obtain ⟨j, hj, a, ha⟩ := exists_arbitrarily_late_simple_level f β hPrimeAux i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  refine ⟨f.applyOverClosure^[k] ![a, 1], iterate_apply_over_closure_ne_zero f k hx,
    simple_root_map_iterate f β k ⟨ha.1.1, 0, ha.2⟩, fun s hs => ?_⟩
  rw [aeval_preimage_form_iterate]
  exact ha.1.2 _ (by omega)

end ArithmeticResults.HomogeneousMap
