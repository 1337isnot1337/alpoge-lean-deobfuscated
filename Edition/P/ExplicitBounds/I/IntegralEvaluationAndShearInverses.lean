/- Reading edition
Bounds scaled polynomial evaluations in simple extensions and degrees after adjoining
roots, then constructs mutually inverse integer matrices for the coordinate shear.
-/

import P.ExplicitBounds.I.IntegralAndQuotientSizeArithmetic
import P.ExplicitBounds.B.BoundedAlgebraicSpecializationData
import P.ExplicitBounds.S.SmallPolynomialClosureAndMonotonicity
import P.ExplicitBounds.I.IntegralClosureSizeFramework

section

namespace ArithBounds.Construction6.SumProductStateReduction2

open MvPolynomial IntermediateField FieldOperationSizeBounds

section Constants

theorem small_const_of_nat_abs_le {X a : ℕ} {σ : Type} {c : ℤ} (h : c.natAbs ≤ X ^ a) :
    Small2 X a (C c : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_C]; exact Nat.zero_le _, (ArithBounds.coeff_l1_norm_const c).trans_le h⟩

theorem nat_abs_le_of_small_const {X a : ℕ} {σ : Type} {c : ℤ}
    (h : Small2 X a (C c : MvPolynomial σ ℤ)) : c.natAbs ≤ X ^ a :=
  (ArithBounds.coeff_l1_norm_const c).symm.trans_le h.2

end Constants

section AuxiliaryResults8

variable (hPolynomialBounds : IntegralSizeClosure) {X s : ℕ} (hX : 2 ≤ X)
include hPolynomialBounds hX

private theorem evaluation_bound_sum_range {a : ℕ} (f : ℕ → IntegralClosureRing s) :
    ∀ n : ℕ, (∀ k < n, HasEvaluationBound X a (f k)) → HasEvaluationBound X (a + n) (∑ k ∈ Finset.range n, f k)
  | 0, _ => by simpa using evaluation_bound_zero hX a
  | n + 1, h => by
    rw [Finset.sum_range_succ, ← add_assoc]
    simpa using evaluation_bound_add hPolynomialBounds hX
      (evaluation_bound_sum_range f n fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n n.lt_succ_self)

end AuxiliaryResults8

theorem coe_polynomial_eq_algebra_map {s : ℕ} (P : IntPoly s) :
    ((intPolyEmbed P : IntegralClosureRing s) : FracClosure s) =
      algebraMap (IntPolyFrac s) (FracClosure s) (algebraMap (IntPoly s) (IntPolyFrac s) P) := by
  rw [← IsScalarTower.algebraMap_apply]; rfl

theorem exists_bounded_scaled_eval_mem_adjoin (hPolynomialBounds : IntegralSizeClosure) {X β n s : ℕ} (hX : 2 ≤ X)
    (q : Polynomial (IntPoly s)) (hq : HasSmallCoefficientsAndDegree X β q) (hn : q.natDegree ≤ n) (h₀ : ℤ)
    (hh : h₀.natAbs ≤ X ^ β) (τ : IntegralClosureRing s) (hτ : HasEvaluationBound X β τ) :
    ∃ z : IntegralClosureRing s, HasEvaluationBound X ((n + 1) * β + (n + 1)) z ∧
      (z : FracClosure s) ∈ (IntPolyFrac s)⟮(τ : FracClosure s)⟯ ∧
      ∀ (χ : IntegralClosureRing s →+* ℂ) (c : ℂ), χ τ = h₀ * c → χ z = h₀ ^ n * q.eval₂ (χ.comp intPolyEmbed) c := by
  refine ⟨∑ k ∈ Finset.range (n + 1), intPolyEmbed (q.coeff k) * (h₀ : IntegralClosureRing s) ^ (n - k) * τ ^ k,
    ?_, ?_, ?_⟩
  · refine evaluation_bound_sum_range hPolynomialBounds hX _ (n + 1) fun k hk => ?_
    refine evaluation_bound_mono hPolynomialBounds hX (evaluation_bound_mul hPolynomialBounds hX (evaluation_bound_mul hPolynomialBounds hX (integral_size_int_poly_embed hPolynomialBounds hX (hq.2 k))
      (evaluation_bound_pow hPolynomialBounds hX (evaluation_bound_int_cast h₀ hh) (n - k))) (evaluation_bound_pow hPolynomialBounds hX hτ k)) (le_of_eq ?_)
    rw [add_assoc, ← add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp hk)]
    ring
  · have hP (P : IntPoly s) : ((intPolyEmbed P : IntegralClosureRing s) : FracClosure s) ∈ (IntPolyFrac s)⟮(τ : FracClosure s)⟯ := by
      rw [coe_polynomial_eq_algebra_map]; exact IntermediateField.algebraMap_mem _ _
    push_cast
    exact sum_mem fun k _ => mul_mem (mul_mem (hP _) (pow_mem (intCast_mem _ _) _))
      (pow_mem (mem_adjoin_simple_self _ _) _)
  · intro χ c hc
    rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hn), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_mul, map_mul, map_pow, map_pow, map_intCast, hc, RingHom.comp_apply, mul_pow,
      ← pow_sub_mul_pow (h₀ : ℂ) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    ring

theorem exists_extension_finrank_le_of_monic_root {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (K : IntermediateField F Ω) [FiniteDimensional F K] (n : ℕ) (y : Ω) (q : Polynomial Ω)
    (hq : q.Monic) (hn : q.natDegree ≤ n) (hK : ∀ j, q.coeff j ∈ K) (hy : q.IsRoot y) :
    ∃ E : IntermediateField F Ω, K ≤ E ∧ y ∈ E ∧ FiniteDimensional F E ∧
      Module.finrank F E ≤ Module.finrank F K * n := by
  have hl : q ∈ Polynomial.lifts (algebraMap K Ω) :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun j => ⟨⟨q.coeff j, hK j⟩, rfl⟩
  obtain ⟨p, hpq, hpdeg, hPMonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hp0 : Polynomial.aeval y p = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hpq]; exact hy
  have hint : IsIntegral K y := ⟨p, hPMonic, by rwa [← Polynomial.aeval_def]⟩
  have hMinpolyDegreeLe : (minpoly K y).natDegree ≤ n := by
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K y hPMonic.ne_zero hp0)
    omega
  have : FiniteDimensional K K⟮y⟯ := adjoin.finiteDimensional hint
  have : Module.Free K K⟮y⟯ := Module.Free.of_divisionRing _ _
  have : Module.Free F K := Module.Free.of_divisionRing _ _
  have : FiniteDimensional F K⟮y⟯ := Module.Finite.trans K _
  refine ⟨K⟮y⟯.restrictScalars F, fun x hx => K⟮y⟯.algebraMap_mem ⟨x, hx⟩,
    mem_adjoin_simple_self K y, inferInstanceAs (FiniteDimensional F K⟮y⟯), ?_⟩
  calc Module.finrank F (K⟮y⟯.restrictScalars F)
      = Module.finrank F K * Module.finrank K K⟮y⟯ := (Module.finrank_mul_finrank F K K⟮y⟯).symm
    _ ≤ Module.finrank F K * n := by
      rw [adjoin.finrank hint]
      exact Nat.mul_le_mul_left _ hMinpolyDegreeLe

section AuxiliaryResults4

variable {s r : ℕ} (e : Fin s → ℕ)

def reductionMatrix : Matrix (Fin s ⊕ Fin (r + 1)) (Fin (s + 1) ⊕ Fin r) ℤ :=
  Matrix.of <| Sum.elim
    (fun i => Pi.single (Sum.inl i.succ) 1 - (e i : ℤ) • Pi.single (Sum.inl 0) 1)
    (fun j => Pi.single ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) 1)

def inverseReductionMatrix : Matrix (Fin (s + 1) ⊕ Fin r) (Fin s ⊕ Fin (r + 1)) ℤ :=
  Matrix.of <| Sum.elim
    (Fin.cons (Pi.single (Sum.inr 0) 1)
      fun i => Pi.single (Sum.inl i) 1 + (e i : ℤ) • Pi.single (Sum.inr 0) 1)
    (fun j => Pi.single (Sum.inr j.succ) 1)

theorem reduction_matrix_mul_apply_inl {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ)
    (i : Fin s) (l : n) :
    (reductionMatrix (r := r) e * M) (Sum.inl i) l = M (Sum.inl i.succ) l - e i * M (Sum.inl 0) l := by
  simp [reductionMatrix, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]

theorem reduction_matrix_mul_apply_inr {n : Type} [Fintype n] (M : Matrix (Fin (s + 1) ⊕ Fin r) n ℤ)
    (j : Fin (r + 1)) (l : n) :
    (reductionMatrix (r := r) e * M) (Sum.inr j) l =
      M ((Fin.cons (Sum.inl 0) Sum.inr : Fin (r + 1) → Fin (s + 1) ⊕ Fin r) j) l := by
  simp [reductionMatrix, Matrix.mul_apply, Pi.single_apply]

theorem reduction_matrix_mul_inverse_eq_one : reductionMatrix (r := r) e * inverseReductionMatrix (r := r) e = 1 := by
  ext (i | j) l
  · rw [reduction_matrix_mul_apply_inl]
    simp [inverseReductionMatrix, Matrix.one_apply, Pi.single_apply, eq_comm]
  · rw [reduction_matrix_mul_apply_inr]
    cases j using Fin.cases <;> simp [inverseReductionMatrix, Matrix.one_apply, Pi.single_apply, eq_comm]

def shiftFinSumEquiv (s r : ℕ) : Fin (s + 1) ⊕ Fin r ≃ Fin s ⊕ Fin (r + 1) :=
  (finSumFinEquiv.trans (finCongr (by omega))).trans finSumFinEquiv.symm

theorem inverse_mul_reduction_matrix_eq_one : inverseReductionMatrix (r := r) e * reductionMatrix (r := r) e = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (shiftFinSumEquiv s r).symm).mp (reduction_matrix_mul_inverse_eq_one e)

theorem mul_inverse_reduction_matrix_apply_inl {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ) (l : n)
    (i : Fin s) :
    (M * inverseReductionMatrix (r := r) e) l (Sum.inl i) = M l (Sum.inl i.succ) := by
  simp [inverseReductionMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

theorem mul_inverse_reduction_matrix_apply_inr_zero {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ)
    (l : n) :
    (M * inverseReductionMatrix (r := r) e) l (Sum.inr 0) =
      M l (Sum.inl 0) + ∑ i, (e i : ℤ) * M l (Sum.inl i.succ) := by
  simp [inverseReductionMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, mul_comm]

theorem mul_inverse_reduction_matrix_apply_inr_succ {n : Type} [Fintype n] (M : Matrix n (Fin (s + 1) ⊕ Fin r) ℤ)
    (l : n) (j : Fin r) : (M * inverseReductionMatrix (r := r) e) l (Sum.inr j.succ) = M l (Sum.inr j) := by
  simp [inverseReductionMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Pi.single_apply]

end AuxiliaryResults4

end ArithBounds.Construction6.SumProductStateReduction2
