/- Reading edition
Writes powers of a bivariate kernel polynomial as sums of rank-one products, using
binomial expansions, and deduces that activity matrices factor the kernel power matrix
with weighted variants.
-/

module
public import P.Zeta.T.ThreeNodeKernelDecomposition
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

open Polynomial Finset
open scoped BigOperators Matrix

noncomputable section

namespace ZetaTheory.Filter.KernelFactorization

def tensorPoly (p q : ℝ[X]) : Polynomial ℝ[X] := q.map (C : ℝ →+* ℝ[X]) * Polynomial.C p

theorem coeff_vectorTimesRow (p q : ℝ[X]) (i j : ℕ) : ((tensorPoly p q).coeff j).coeff i = p.coeff i * q.coeff j := by
  rw [tensorPoly, coeff_mul_C, coeff_map, coeff_C_mul, mul_comm]

theorem vectorTimesRow_mul (p p' q q' : ℝ[X]) : tensorPoly (p * p') (q * q') = tensorPoly p q * tensorPoly p' q' := by
  simp only [tensorPoly, Polynomial.map_mul, map_mul]
  ring

theorem tensor_poly_pow (p q : ℝ[X]) (n : ℕ) : tensorPoly (p ^ n) (q ^ n) = tensorPoly p q ^ n := by
  simp only [tensorPoly, Polynomial.map_pow, map_pow]
  ring

theorem vectorTimesRow_C (a b : ℝ) : tensorPoly (C a) (C b) = C (C (a * b)) := by
  simp only [tensorPoly, map_C, map_mul]
  ring

def evalBivariate9 (σ τ : ℝ) : Polynomial ℝ[X] →+* ℝ := (evalRingHom σ).comp (evalRingHom (C τ))

theorem evalPair_vectorTimesRow (σ τ : ℝ) (p q : ℝ[X]) : evalBivariate9 σ τ (tensorPoly p q) = p.eval σ * q.eval τ := by
  simp only [evalBivariate9, tensorPoly, RingHom.comp_apply, coe_evalRingHom, eval_mul, eval_C, eval_map,
    eval₂_at_apply]
  ring

theorem evalPair_C_C (σ τ a : ℝ) : evalBivariate9 σ τ (C (C a)) = a := by
  simp [evalBivariate9]

theorem evalPair_kernel (σ τ : ℝ) : evalBivariate9 σ τ kernelBivarPoly = bilinearKernel σ τ := by
  simp [evalBivariate9, kernelBivarPoly, bilinearKernel]
  ring

theorem eq_of_eval_bivariate_eq {P Q : Polynomial ℝ[X]} (h : ∀ σ τ, evalBivariate9 σ τ P = evalBivariate9 σ τ Q) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Polynomial.C_injective (R := ℝ)))
  rintro _ ⟨τ, rfl⟩
  exact Polynomial.funext fun σ => h σ τ

theorem kernel_eq_sum_squares (v : Fin 3) : kernelBivarPoly = tensorPoly (normalizedLinearPoly v) (normalizedLinearPoly v) + tensorPoly (orthogonalLinearPoly v) (orthogonalLinearPoly v) :=
  eq_of_eval_bivariate_eq fun σ τ => by
    rw [map_add, evalPair_vectorTimesRow, evalPair_vectorTimesRow, evalPair_kernel]
    exact ThreeNodeKernel.kernelContext_eq_coord_sum v σ τ

theorem weighted_sum_eq_kernel : ∑ v, C (C (complementWeight v)) * tensorPoly (normalizedLinearPoly v) (normalizedLinearPoly v) = kernelBivarPoly :=
  eq_of_eval_bivariate_eq fun σ τ => by
    rw [map_sum, evalPair_kernel]
    simp only [map_mul, evalPair_C_C, evalPair_vectorTimesRow]
    exact ThreeNodeKernel.weighted_parameter_sum_eq σ τ

def weightedPowerPoly (r : ℕ) (v : Fin 3) (l : ℕ) : ℝ[X] :=
  C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * normalizedLinearPoly v ^ (r - l) * orthogonalLinearPoly v ^ l

theorem activity_eq_coeff (r : ℕ) (v : Fin 3) (k l : Fin (r + 1)) : weightedPowerCoeffMatrix r v k l = (weightedPowerPoly r v l).coeff k := rfl

theorem vectorTimesRow_mapVector (r : ℕ) (v : Fin 3) (l : ℕ) :
    tensorPoly (weightedPowerPoly r v l) (weightedPowerPoly r v l) =
      (r.choose l : Polynomial ℝ[X]) * tensorPoly (normalizedLinearPoly v) (normalizedLinearPoly v) ^ (r - l) * tensorPoly (orthogonalLinearPoly v) (orthogonalLinearPoly v) ^ l := by
  rw [weightedPowerPoly, vectorTimesRow_mul, vectorTimesRow_mul, vectorTimesRow_C, tensor_poly_pow, tensor_poly_pow, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [map_natCast]

theorem binomial_sum_eq {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    ∑ l ∈ range (n + 1), (n.choose l : R) * x ^ (n - l) * y ^ l = (x + y) ^ n := by
  rw [add_comm x y, add_pow]
  refine sum_congr rfl fun l _ => ?_
  ring

theorem weighted_binomial_sum_eq {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    ∑ l ∈ range (n + 1), ((n : R) - l) * ((n.choose l : R) * x ^ (n - l) * y ^ l) =
      n * x * (x + y) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  · rw [sum_range_succ, Nat.add_sub_cancel, ← binomial_sum_eq x y m, mul_sum]
    simp only [sub_self, zero_mul, add_zero]
    refine sum_congr rfl fun l hl => ?_
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have h := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul_succ_eq m l)
    push_cast [Nat.cast_sub (by omega : l ≤ m + 1)] at h
    rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ]
    push_cast
    linear_combination (-(x ^ (m - l) * x * y ^ l)) * h

theorem kernel_pow_eq_sum (r : ℕ) (v : Fin 3) :
    kernelBivarPoly ^ r = ∑ l ∈ range (r + 1), tensorPoly (weightedPowerPoly r v l) (weightedPowerPoly r v l) := by
  rw [kernel_eq_sum_squares v, ← binomial_sum_eq]
  exact sum_congr rfl fun l _ => (vectorTimesRow_mapVector r v l).symm

theorem activity_mul_transpose (r : ℕ) (v : Fin 3) : weightedPowerCoeffMatrix r v * (weightedPowerCoeffMatrix r v)ᵀ = kernelPowerMatrix r := by
  ext i j
  show ∑ l, weightedPowerCoeffMatrix r v i l * weightedPowerCoeffMatrix r v j l = ((kernelBivarPoly ^ r).coeff j).coeff i
  rw [kernel_pow_eq_sum r v, finset_sum_coeff, finset_sum_coeff, Finset.sum_range]
  simp only [coeff_vectorTimesRow, activity_eq_coeff]

theorem weighted_mapVector_sum (r : ℕ) (v : Fin 3) :
    ∑ l ∈ range (r + 1), C (C ((r : ℝ) - (l : ℝ))) * tensorPoly (weightedPowerPoly r v l) (weightedPowerPoly r v l) =
      C (C (r : ℝ)) * tensorPoly (normalizedLinearPoly v) (normalizedLinearPoly v) * kernelBivarPoly ^ (r - 1) := by
  simp only [map_sub, map_natCast]
  rw [kernel_eq_sum_squares v, ← weighted_binomial_sum_eq]
  exact sum_congr rfl fun l _ => by rw [vectorTimesRow_mapVector]

theorem weighted_sum_eq_kernel_pow (r : ℕ) :
    ∑ v, C (C (complementWeight v)) * ∑ l ∈ range (r + 1), C (C ((r : ℝ) - (l : ℝ))) * tensorPoly (weightedPowerPoly r v l) (weightedPowerPoly r v l) =
      C (C (r : ℝ)) * kernelBivarPoly ^ r := by
  simp only [weighted_mapVector_sum]
  have e : ∀ v, C (C (complementWeight v)) * (C (C (r : ℝ)) * tensorPoly (normalizedLinearPoly v) (normalizedLinearPoly v) * kernelBivarPoly ^ (r - 1)) =
      (C (C (r : ℝ)) * kernelBivarPoly ^ (r - 1)) * (C (C (complementWeight v)) * tensorPoly (normalizedLinearPoly v) (normalizedLinearPoly v)) := fun v => by ring
  simp only [e, ← mul_sum, weighted_sum_eq_kernel]
  rcases r with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

theorem weighted_gram_eq_kernelPower (r : ℕ) :
    ∑ v, complementWeight v • (weightedPowerCoeffMatrix r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
      (weightedPowerCoeffMatrix r v)ᵀ) = (r : ℝ) • kernelPowerMatrix r := by
  ext i j
  have key := congrArg (fun P : Polynomial ℝ[X] => (P.coeff j).coeff i) (weighted_sum_eq_kernel_pow r)
  simp only [finset_sum_coeff, coeff_C_mul, coeff_vectorTimesRow, Finset.sum_range] at key
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Eq.trans ?_ key
  refine sum_congr rfl fun v _ => ?_
  congr 1
  refine sum_congr rfl fun l _ => ?_
  simp only [activity_eq_coeff]
  ring

end ZetaTheory.Filter.KernelFactorization
