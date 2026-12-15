/- Reading edition
Shows bounded polynomial values and rational expressions transfer along injective
reindexing and larger bounds, and that adjoined or algebraic elements are eventually
captured by growing families of bounded expressions.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.LangFieldBounds
open MvPolynomial IntermediateField Set SmoothHypersurfaces2.Vojta
open Filter hiding map
open Function (Injective)
variable {ι μ L : Type} [Fintype ι] [Fintype μ] [Field L] {s : ι → μ} {b b' : ℕ} {y : ι → L} {z : μ → L} {t : L}

theorem lattice_expression_rename (i : Injective s) {P : MvPolynomial ι ℤ} (h : HasBoundedWordRepresentation b P) : HasBoundedWordRepresentation b (rename s P) := by
  classical
  obtain ⟨a, l, rfl⟩ := h
  have j : Injective fun w : Fin b → Option ι => Option.map s ∘ w := (Option.map_injective i).comp_left
  refine ⟨Function.extend (fun w : Fin b → Option ι => Option.map s ∘ w) a 0, fun w => ?_, ?_⟩
  · rw [Function.extend_def]
    split_ifs
    exacts [l _, Nat.zero_le b]
  · rw [wordPolynomial, wordPolynomial, map_sum]
    refine Fintype.sum_of_injective _ j _ _ (fun w n => by rw [Function.extend_apply' _ _ _ n]; simp) fun w => ?_
    rw [j.extend_apply, map_mul, rename_C, map_prod]
    exact congrArg _ (Finset.prod_congr rfl fun t _ => by cases h : w t <;> simp [h])
section
variable (wd : WordPolynomialBounds) (i : Injective s) (l : b ≤ b') (e : z ∘ s = y)
include wd i l e
theorem val : Val b y t → Val b' z t := fun ⟨P, h, q⟩ => ⟨rename s P, ((wd μ _ b).2.2 (lattice_expression_rename i h)).1 b' l, by rw [aeval_rename, e, q]⟩
theorem bounded_rational_expression_mono : HasBoundedRationalExpression b y t → HasBoundedRationalExpression b' z t := fun ⟨u, u0, p, q⟩ => ⟨u, u0, val wd i l e p, val wd i l e q⟩
theorem bounded_annihilator_mono : HasBoundedAlgebraicRelation b y t → HasBoundedAlgebraicRelation b' z t := fun ⟨a, a0, p, q⟩ => by
  classical
  have j := Fin.castLE_injective l
  refine ⟨Function.extend (Fin.castLE l) a 0, fun w => a0 (funext fun k => (j.extend_apply a 0 k).symm.trans (congrFun w _)), fun k => ?_,
    (Fintype.sum_of_injective _ j _ _ (fun k n => by rw [Function.extend_apply' _ _ _ n]; exact zero_mul _) fun k => by rw [j.extend_apply]; rfl).symm.trans q⟩
  rw [Function.extend_def]
  split_ifs
  exacts [val wd i l e (p _), ⟨0, (wd μ 0 b').1 (by simp) (by simp), map_zero _⟩]
theorem exists_extension_bounded_implicit_derivative (v : ι → L) : HasBoundedImplicitDerivative b y t v → ∃ v', v' ∘ s = v ∧ HasBoundedImplicitDerivative b' z t v' := fun ⟨R, h, h1, h2, h3⟩ => by
  have j := Option.map_injective i
  have q : (fun o : Option μ => o.elim t z) ∘ Option.map s = fun o : Option ι => o.elim t y := funext (Option.rec rfl (congrFun e))
  obtain ⟨A, hA⟩ : ∃ A : Option μ → L, ∀ o, aeval (fun o : Option μ => o.elim t z) (pderiv o (rename (Option.map s) R)) = A o := ⟨_, fun _ => rfl⟩
  have p : ∀ o, A (Option.map s o) = aeval (fun o : Option ι => o.elim t y) (pderiv o R) := fun o => by rw [← hA, pderiv_rename j, aeval_rename, q]
  simp only [← p] at h2 h3
  have n : A none ≠ 0 := h2
  refine ⟨fun a => -A (some a) / A none, funext fun a => (div_eq_iff n).2 (neg_eq_of_add_eq_zero_right (h3 a)), rename (Option.map s) R, ((wd _ _ b).2.2 (lattice_expression_rename j h)).1 b' l, ?_, ?_, fun a => ?_⟩
  · rw [aeval_rename, q, h1]
  · rwa [hA]
  · rw [hA, hA, div_mul_cancel₀ _ n, add_neg_cancel]
end

variable [CharZero L] {T : Set L} {K : ℕ → IntermediateField ℚ L}
theorem eventually_mem_of_mem_adjoin (h : ∀ x ∈ T, ∀ᶠ n in atTop, x ∈ K n) (m : t ∈ adjoin ℚ T) : ∀ᶠ n in atTop, t ∈ K n := by
  induction m using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => exact .of_forall fun n => (K n).algebraMap_mem c
  | add x y _ _ p q => exact (p.and q).mono fun _ m => add_mem m.1 m.2
  | inv x _ p => exact p.mono fun _ m => inv_mem m
  | mul x y _ _ p q => exact (p.and q).mono fun _ m => mul_mem m.1 m.2
theorem exists_is_algebraic_of_is_algebraic_adjoin (h : ∀ x ∈ T, ∀ᶠ n in atTop, x ∈ K n) (m : IsAlgebraic (adjoin ℚ T) t) : ∃ n, IsAlgebraic (K n) t := by
  obtain ⟨P, P0, w⟩ := m
  obtain ⟨n, hn⟩ := ((eventually_all_finset P.support).2 fun i _ => eventually_mem_of_mem_adjoin h (P.coeff i).2).exists
  obtain ⟨Q, q⟩ := (Polynomial.mem_lifts (f := algebraMap (K n) L) (P.map (algebraMap _ L))).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => by
    rw [Polynomial.coeff_map]
    by_cases m : i ∈ P.support
    exacts [⟨⟨_, hn i m⟩, rfl⟩, ⟨0, by rw [Polynomial.notMem_support_iff.1 m]; rfl⟩])
  exact ⟨n, Q, fun u => Polynomial.map_ne_zero (f := algebraMap _ L) P0 (by rw [← q, u, Polynomial.map_zero]),
    by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, q, ← Polynomial.eval₂_eq_eval_map]; exact w⟩
theorem eventually_bounded_expressions_of_adjoin (wd : WordPolynomialBounds) (sz : Sized2) (e : ℕ → L) : (t ∈ adjoin ℚ (range e) → ∀ᶠ n in atTop, HasBoundedRationalExpression n (fun i : Fin n => e i) t) ∧
    (IsAlgebraic (adjoin ℚ (range y ∪ range e)) t → ∀ᶠ n in atTop, HasBoundedAlgebraicRelation n (Sum.elim y fun i : Fin n => e i) t) := by
  refine ⟨fun m => ?_, fun m => ?_⟩
  · obtain ⟨n, h⟩ := (eventually_mem_of_mem_adjoin (T := range e) (K := fun n => adjoin ℚ (range fun i : Fin n => e i)) (fun _ ⟨i, q⟩ => (eventually_gt_atTop i).mono fun n l => subset_adjoin ℚ (range fun i : Fin n => e i) ⟨⟨i, l⟩, q⟩) m).exists
    exact (((sz _ L _ t).1 h).and (eventually_ge_atTop n)).mono fun n' a => bounded_rational_expression_mono wd (Fin.castLE_injective a.2) le_rfl rfl a.1
  · obtain ⟨n, h⟩ := exists_is_algebraic_of_is_algebraic_adjoin (K := fun n => adjoin ℚ (range (Sum.elim y fun i : Fin n => e i))) (fun _ a => a.elim (fun ⟨i, q⟩ => .of_forall fun n => subset_adjoin _ _ ⟨.inl i, q⟩)
      fun ⟨i, q⟩ => (eventually_gt_atTop i).mono fun n l => subset_adjoin _ _ ⟨.inr ⟨i, l⟩, q⟩) m
    exact (((sz _ L _ t).2 h).1.and (eventually_ge_atTop n)).mono fun n' a =>
      bounded_annihilator_mono wd (Function.injective_id.sumMap (Fin.castLE_injective a.2)) le_rfl (funext (Sum.rec (fun _ => rfl) fun _ => rfl)) a.1
end UniformPoints2.LangFieldBounds
