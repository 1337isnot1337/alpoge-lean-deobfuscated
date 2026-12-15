/- Reading edition
Recovers polynomial coefficients from evaluations at consecutive rational nodes and proves
linear comparison inequalities with constant or logarithmic error terms.
-/

module

public import Mathlib

@[expose] public section

open Finset Filter Topology Polynomial

namespace AuxiliaryTheory.TensorDegeneration

def branchSpace {N : ℕ} (ρ : Fin N) : ℚ := (ρ : ℕ)

theorem nodeIndex_cast_injective {N : ℕ} : Function.Injective (branchSpace (N := N)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

noncomputable def lagrangeBasis {N : ℕ} (j : Fin N) : ℚ[X] := Lagrange.basis univ branchSpace j

theorem eval_lagrange_basis_node {N : ℕ} (j k : Fin N) : (lagrangeBasis j).eval (branchSpace k) = if j = k then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self nodeIndex_cast_injective.injOn (mem_univ _)
  · exact Lagrange.eval_basis_of_ne h (mem_univ _)

theorem natDegree_lagrange_basis_le {N : ℕ} (j : Fin N) : (lagrangeBasis j).natDegree ≤ N := by
  rw [lagrangeBasis, Lagrange.natDegree_basis nodeIndex_cast_injective.injOn (mem_univ _)]
  simp

theorem coeff_eq_sum_lagrange_evals {N : ℕ} (p : ℚ[X]) (hp : p.natDegree < N) (k : ℕ) :
    p.coeff k = ∑ ρ : Fin N, (lagrangeBasis ρ).coeff k * p.eval (branchSpace ρ) := by
  have hd : p.degree < (univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  conv_lhs => rw [Lagrange.eq_interpolate nodeIndex_cast_injective.injOn hd]
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, lagrangeBasis]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem sum_basis_coeff_mul_node_pow {N m : ℕ} (hm : m < N) (k : ℕ) :
    ∑ ρ : Fin N, (lagrangeBasis ρ).coeff k * branchSpace ρ ^ m = if k = m then 1 else 0 := by
  have := coeff_eq_sum_lagrange_evals (X ^ m : ℚ[X]) (by simpa using hm) k
  simpa [coeff_X_pow] using this.symm

theorem le_of_linear_const_bound {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  rw [div_lt_iff₀ (by linarith)] at hn
  have := h n
  nlinarith

theorem le_of_linear_log_bound {a b G : ℝ} (D : ℕ) (hG : 0 ≤ G)
    (h : ∀ n : ℕ, n * a ≤ n * b + G * Real.log (D * n + 1)) : a ≤ b := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set δ := η / (G * D + 1) with hδ
  have hDeltaNonneg : 0 < δ := by positivity
  have hGδ : G * D * δ ≤ η := by
    rw [hδ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  refine le_of_linear_const_bound (c := G * (δ - Real.log δ)) fun n => (h n).trans ?_
  have h1 := Real.log_le_sub_one_of_pos (x := δ * (D * n + 1)) (by positivity)
  rw [Real.log_mul hDeltaNonneg.ne' (by positivity)] at h1
  have h2 : G * Real.log (D * n + 1) ≤ G * (δ * (D * n + 1) - Real.log δ) :=
    mul_le_mul_of_nonneg_left (by linarith) hG
  have h3 := mul_le_mul_of_nonneg_left hGδ (Nat.cast_nonneg (α := ℝ) n)
  nlinarith

end AuxiliaryTheory.TensorDegeneration
