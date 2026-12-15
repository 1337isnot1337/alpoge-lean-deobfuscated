/- Reading edition
Verifies a univariate equality condition over uncountable characteristic zero fields,
bounds subtraction, and descends bounded elements and polynomials to an algebraically
closed base field.
-/

import P.SpecialPoints.C.ComplexFiberWitnessAssembly
import P.SpecialPoints.V.ValuationOrderComparisonForComplexRings
set_option autoImplicit false
noncomputable section

namespace ImportedFramework.K.AdditionalConsequences
open PureShimuraBounds2 PureShimuraBounds2.FieldClosureComparison PureShimuraBounds2.AlgebraicHeight Set
attribute [local irreducible] scale2
variable {k K σ : Type} [Field k] [Field K] {g : ℕ}
theorem one_of_equality [CharZero K] [Uncountable K] : One fun x y : K => x = y := ⟨fun _ _ => sub_eq_zero.symm, fun 𝓓 h c n => by
  have f := (root_set_finite_card_le h).1
  have t : ∀ c ∉ exists_finite_fiber_values 𝓓, ∀ f ∈ 𝓓, f.eval c = 0 ↔ f = 0 := fun c n f m => ⟨fun e => by_contra fun o => n ⟨f, m, o, e⟩, fun e => by simp [e]⟩
  refine ⟨(exists_finite_fiber_values 𝓓)ᶜ, fun c' n' f m => (t c n f m).trans (t c' n' f m).symm, fun a => not_countable_univ
    (union_compl_self (exists_finite_fiber_values 𝓓) ▸ f.countable.union a), ?_⟩
  obtain ⟨_, ⟨m, a, rfl⟩, b⟩ := exists_mem_notMem_of_ncard_lt_ncard (t := Nat.cast '' (Finset.range ((exists_finite_fiber_values 𝓓).ncard + 1) : Set ℕ)) (by
    rw [ncard_image_of_injective _ Nat.cast_injective, ncard_coe_finset]; simp) f
  exact ⟨m, b, .inl ⟨m, by simpa [Nat.lt_succ_iff] using a, rfl⟩⟩⟩
theorem algebraic_bound_sub {x y : K} (h : flagWeightsSatisfy g x) (h' : flagWeightsSatisfy g y) : flagWeightsSatisfy (ack 4 (g + 18)) (x - y) := by
  have l := ground_le_iterated_scale 4 (g + 2)
  have := bounded_add4 (alg_bound_mono h (by omega)) (bounded_mul6 (of_int_cast_abs_le (c := -1) (R := g + 2) (by simp; omega) (by omega)) (alg_bound_mono h' (by omega)) (by omega)) (by omega)
  rw [← Function.iterate_add_apply, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
  exact alg_bound_mono this (iterate_tensorPow_le_ack_four _ _)
open MvPolynomial
theorem productCoeff_sub {P Q : MvPolynomial σ K} (h : productCoeff g P) (h' : productCoeff g Q) : productCoeff (ack 4 (g + 18)) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans ((max_le h.1 h'.1).trans (by have := lt_ack_right 4 (g + 18); omega)), fun m => by
    rw [coeff_sub]; exact algebraic_bound_sub (h.2 m) (h'.2 m)⟩
variable [Algebra k K]
theorem height_bound_map {c : k} : flagWeightsSatisfy g (algebraMap k K c) ↔ flagWeightsSatisfy g c := by
  simp only [flagWeightsSatisfy, Polynomial.aeval_algebraMap_apply, map_eq_zero]
theorem productCoeff_map_iff {P : MvPolynomial σ k} : productCoeff g (map (algebraMap k K) P) ↔ productCoeff g P := by
  simp only [productCoeff, coeff_map, height_bound_map, totalDegree, support_map_of_injective _ (algebraMap k K).injective]
def co (K σ : Type) [Fintype σ] : FiniteCoords.ι K (σ → K) ≃ σ := Equiv.prodPUnit σ
theorem ev_map_algebraMap_eq_aeval_rename [Fintype σ] (z : σ → K) (P : MvPolynomial (FiniteCoords.ι K (σ → K)) k) : PureShimuraBounds2.ev z (map (algebraMap k K) P) = aeval z (rename (co K σ) P) := by
  rw [PureShimuraBounds2.ev, eval_map, aeval_rename]
  rfl
variable [IsAlgClosed k] [CharZero k]
theorem exists_root_of_pow_eq {c : K} (h : flagWeightsSatisfy g c) : c ∈ range (algebraMap k K) := by
  obtain ⟨p, o, -, -, e⟩ := h
  exact (IsAlgClosed.splits (p.map (algebraMap ℤ k))).mem_range_of_isRoot ((Polynomial.map_ne_zero_iff (algebraMap ℤ k).injective_int).2 o)
    (by rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Polynomial.aeval_map_algebraMap, e])
theorem exists_descent_of_galois_scalar {P : MvPolynomial σ K} (h : productCoeff g P) : P ∈ range (map (algebraMap k K)) :=
  mem_range_map_iff_coeffs_subset.2 fun _ m => let ⟨n, _, e⟩ := mem_coeffs_iff.1 m; e ▸ exists_root_of_pow_eq (h.2 n)
end ImportedFramework.K.AdditionalConsequences
