/- Reading edition
Bounds the dimension of powers of a finite-dimensional span by a polynomial of degree the
transcendence degree, using monomial-filtered spans over an algebraically independent
generating family.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
set_option autoImplicit false
set_option linter.deprecated false

open Set MvPolynomial Submodule
namespace ProjectiveVarieties2.K
namespace FilteredSpanGrowth
variable (k : Type) {E : Type} [Field k] [Field E] [Algebra k E] {s m : ℕ} (z : Fin s → E) (b : Fin m → E)
def V (t : ℕ) : Submodule k E := span k (range fun q : (Fin s → Fin (t + 1)) × Fin m => (∏ i, z i ^ (q.1 i : ℕ)) * b q.2)
variable {k z b}
theorem mem_hom_iff_intertwines {t : ℕ} {α : Fin s → ℕ} (h : ∀ i, α i ≤ t) (j : Fin m) : (∏ i, z i ^ α i) * b j ∈ V k z b t :=
  subset_span ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (h i)⟩, j), rfl⟩
theorem mul_mem_of_mul_mem_span {ι : Type} {f : ι → E} {U : Submodule k E} {a : E} (h : ∀ i, a * f i ∈ U) : ∀ y ∈ span k (range f), a * y ∈ U := fun y m => by
  induction m using span_induction with
  | mem y m => exact m.elim fun i e => e ▸ h i
  | zero => rw [mul_zero]; exact zero_mem _
  | add y y' _ _ p q => rw [mul_add]; exact add_mem p q
  | smul c y _ p => rw [mul_smul_comm]; exact smul_mem _ _ p
theorem mul_mem_of_monomial_mul_mem {t t' : ℕ} {a : E} (h : ∀ α : Fin s → ℕ, (∀ i, α i ≤ t) → ∀ j, a * ((∏ i, z i ^ α i) * b j) ∈ V k z b t') : ∀ y ∈ V k z b t, a * y ∈ V k z b t' :=
  mul_mem_of_mul_mem_span fun q => h (fun i => q.1 i) (fun i => Nat.le_of_lt_succ (q.1 i).2) q.2
theorem mul {t d : ℕ} {α : Fin s → ℕ} (h : ∀ i, α i ≤ t) : ∀ y ∈ V k z b d, (∏ i, z i ^ α i) * y ∈ V k z b (t + d) := mul_mem_of_monomial_mul_mem fun β h' j => by
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  simpa only [pow_add] using mem_hom_iff_intertwines (k := k) (z := z) (b := b) (fun i => add_le_add (h i) (h' i)) j
theorem eventually_aeval_mul_mem (P : MvPolynomial (Fin s) k) (j : Fin m) : ∀ᶠ t in Filter.atTop, aeval z P * b j ∈ V k z b t := by
  induction P using induction_on' with
  | monomial α c =>
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_ge_atTop (α i)] with t h
    rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, mul_assoc, ← Algebra.smul_def]
    exact smul_mem _ _ (mem_hom_iff_intertwines h j)
  | add P Q p q => exact (p.and q).mono fun t h => by rw [map_add, add_mul]; exact add_mem h.1 h.2
theorem exists_algIndep_eventually_mem (A : Subalgebra k E) (fg : A.FG) : ∃ (s m : ℕ) (z : Fin s → E) (b : Fin m → E), AlgebraicIndependent k z ∧ (∀ j, b j ∈ A) ∧
    ∀ a ∈ A, ∀ᶠ t in Filter.atTop, a ∈ V k z b t := by
  have := (Subalgebra.fg_iff_finiteType A).1 fg
  obtain ⟨s, g, inj, fin⟩ := exists_finite_inj_algHom_of_fg k A
  let _ := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin s) k) A := fin
  obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin s) k) (M := A)
  have e := aeval_unique (A.val.comp g)
  refine ⟨s, m, A.val.comp g ∘ X, fun j => b j, ?_, fun j => (b j).2, fun a h => ?_⟩
  · rw [algebraicIndependent_iff_injective_aeval, ← e]
    exact Subtype.val_injective.comp inj
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun _).1 (hb.ge (mem_top (x := (⟨a, h⟩ : A))))
  filter_upwards [Filter.eventually_all.2 fun j => eventually_aeval_mul_mem (z := A.val.comp g ∘ X) (b := fun j => (b j : E)) (c j) j] with t p
  rw [← e] at p
  rw [show a = ∑ j, A.val (c j • b j) from ((map_sum A.val _ _).symm.trans (congrArg A.val hc)).symm]
  exact sum_mem fun j _ => p j
end FilteredSpanGrowth
open FilteredSpanGrowth in
theorem hilbert_growth_bound : ImportedAssumptions → HilbertGrowthBound := by
  intro _ k E _ _ _ n l x tr
  obtain ⟨s, m, z, b, ind, hNoether, h⟩ := exists_algIndep_eventually_mem (Algebra.adjoin k (range (SmoothHypersurfaces2.one2 x))) (Subalgebra.fg_def.2 ⟨_, finite_range _, rfl⟩)
  have hsLeN : s ≤ n := by simpa [tr] using ind.cardinalMk_le_trdeg
  obtain ⟨d, d1, d2⟩ := ((h 1 (one_mem _)).and (Filter.eventually_all.2 fun q : Fin (l + 1) × Fin m =>
    h _ (mul_mem (Algebra.subset_adjoin ⟨q.1, rfl⟩) (hNoether q.2)))).exists
  have le : ∀ N, span k (range (SmoothHypersurfaces2.one2 x)) ^ N ≤ V k z b (d * (N + 1)) := fun N => by
    induction N with
    | zero => rw [pow_zero, Submodule.one_le, zero_add, mul_one]; exact d1
    | succ N ih =>
      rw [pow_succ, mul_comm, mul_add d, mul_one]
      refine (mul_le_mul_right ih _).trans (mul_le.2 fun a p y q => ?_)
      rw [mul_comm a]
      refine mul_mem_of_mul_mem_span (fun i => ?_) a p
      rw [mul_comm y]
      refine mul_mem_of_monomial_mul_mem (fun α hα j => ?_) y q
      rw [mul_left_comm]
      exact mul hα _ (d2 (i, j))
  refine ⟨(d + 1) ^ s * m, fun N => ?_⟩
  have : Module.Finite k (V k z b (d * (N + 1))) := Module.Finite.span_of_finite k (finite_range _)
  refine ((Submodule.finrank_mono (le N)).trans (finrank_range_le_card _)).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [mul_right_comm]
  refine Nat.mul_le_mul_right _ (le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right N.succ_pos hsLeN)))
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) s
end ProjectiveVarieties2.K
