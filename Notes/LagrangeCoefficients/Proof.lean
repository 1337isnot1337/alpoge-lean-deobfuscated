import Mathlib.Algebra.Field.Rat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recovering one coefficient from samples

The same weights recover the coefficient of degree `k` for every polynomial of
degree less than `N`. Testing them on monomials explains why they also work
on sums with vector coefficients. The last two lemmas explain why the cost
of summing over the nodes disappears in a comparison of tensor valuations.
-/

noncomputable section

namespace LagrangeCoefficients

open Finset Polynomial

-- Project 11 · P.M44361 · lines 11–16
/-- The rational samples are taken at 0, 1, …, N − 1. -/
def node {N : ℕ} (j : Fin N) : ℚ := (j : ℕ)

theorem node_injective {N : ℕ} : Function.Injective (node (N := N)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

/-- The interpolant of the data that is 1 at index j and 0 elsewhere. -/
def basisPoly {N : ℕ} (j : Fin N) : ℚ[X] := Lagrange.basis univ node j

-- Project 11 · P.M44361 · lines 18–26
theorem eval_basisPoly {N : ℕ} (j i : Fin N) :
    (basisPoly j).eval (node i) = if j = i then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self node_injective.injOn (mem_univ _)
  · exact Lagrange.eval_basis_of_ne h (mem_univ _)

theorem natDegree_basisPoly_le {N : ℕ} (j : Fin N) : (basisPoly j).natDegree ≤ N := by
  rw [basisPoly, Lagrange.natDegree_basis node_injective.injOn (mem_univ _)]
  simp

-- Project 11 · P.M44361 · lines 28–35 · adapted
/-- Apply the coefficient map to the interpolation identity before expanding the sum. -/
theorem coeff_from_samples {N : ℕ} (p : ℚ[X]) (hp : p.natDegree < N) (k : ℕ) :
    p.coeff k = ∑ j : Fin N, (basisPoly j).coeff k * p.eval (node j) := by
  have hdeg : p.degree < (univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  have hinterp := Lagrange.eq_interpolate node_injective.injOn hdeg
  have hcoeff := congrArg (fun q : ℚ[X] => q.coeff k) hinterp
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul] at hcoeff
  exact hcoeff.trans (sum_congr rfl fun _ _ => mul_comm _ _)

-- Project 11 · P.M44361 · lines 37–40
/-- The weights for degree k kill every other power below N. -/
theorem select_power {N m : ℕ} (hm : m < N) (k : ℕ) :
    ∑ j : Fin N, (basisPoly j).coeff k * node j ^ m = if k = m then 1 else 0 := by
  have h := coeff_from_samples (X ^ m : ℚ[X]) (by simpa using hm) k
  simpa [coeff_X_pow] using h.symm

/-- Application. For a sum of vector-valued monomials, the contributions with
the same exponent add together. No assumption on the dimension of V is needed. -/
theorem select_degree {ι V : Type*} [AddCommGroup V] [Module ℚ V] {N : ℕ}
    (s : Finset ι) (d : ι → ℕ) (hd : ∀ i ∈ s, d i < N) (v : ι → V) (k : ℕ) :
    ∑ j : Fin N, (basisPoly j).coeff k • (∑ i ∈ s, node j ^ d i • v i) =
      ∑ i ∈ s, if k = d i then v i else 0 := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [← Finset.sum_smul, select_power (hd i hi)]
  split <;> simp

-- Project 11 · P.M44361 · lines 42–47 · adapted
/-- A fixed error cannot cover a positive gap in the slopes for every n. -/
theorem le_of_constant_error {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra! hgap
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  have hlarge := (div_lt_iff₀ (sub_pos.mpr hgap)).mp hn
  rw [mul_sub] at hlarge
  linarith [h n]

-- Project 11 · P.M44361 · lines 49–63 · adapted
/-- For a product of n polynomials of degree at most D, interpolation needs
D n + 1 samples. A cost proportional to the log of this count is harmless. -/
theorem le_of_log_error {a b G : ℝ} (D : ℕ) (hG : 0 ≤ G)
    (h : ∀ n : ℕ, n * a ≤ n * b + G * Real.log (D * n + 1)) : a ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- Give the log term a slope budget of ε, even when G or D is zero.
  let δ := ε / (G * D + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hslope : G * D * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  -- The tangent bound for log leaves a constant independent of n.
  refine le_of_constant_error (c := G * (δ - 1 - Real.log δ)) fun n => ?_
  have hlog := Real.log_le_sub_one_of_pos (x := δ * (D * n + 1)) (by positivity)
  rw [Real.log_mul hδ.ne' (by positivity)] at hlog
  have hcost := mul_le_mul_of_nonneg_left hlog hG
  have hbudget := mul_le_mul_of_nonneg_left hslope (Nat.cast_nonneg (α := ℝ) n)
  linarith [h n]

end LagrangeCoefficients
