/- Reading edition
Shows the connection matrix is unitriangular with respect to the flattened index, using
monicity and exact degrees of X powers times node polynomial powers, and deduces truncated
preimages exist.
-/

module

public import P.Zeta.C.ConnectionMatrixDefinitions
public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.NodeDegreeBounds.ConnectionBasis

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone ZetaTheory.Probabilistic ZetaTheory.Probabilistic.NodeDegreeBounds

variable {k : ℕ} (node : Fin k → ℤ)

private theorem node_poly_monic : (nodePoly2 node).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C _

private theorem natDegree_nodePoly2 : (nodePoly2 node).natDegree = k := by
  unfold nodePoly2
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun w _ => natDegree_X_sub_C (node w)]
  simp

private theorem monic_X_pow_mul_nodePoly_pow (i j : ℕ) : (Polynomial.X ^ i * nodePoly2 node ^ j : ℤ[X]).Monic :=
  (monic_X_pow i).mul ((node_poly_monic node).pow j)

private theorem natDegree_X_pow_mul_nodePoly_pow (i j : ℕ) : (Polynomial.X ^ i * nodePoly2 node ^ j : ℤ[X]).natDegree = i + k * j := by
  rw [(monic_X_pow i).natDegree_mul ((node_poly_monic node).pow j), natDegree_X_pow,
    (node_poly_monic node).natDegree_pow, natDegree_nodePoly2, Nat.mul_comm]

private theorem pairIndexEquiv_val {R : ℕ} (p : Fin (2 * R) × Fin k) :
    (pairIndexEquiv R p : ℕ) = p.2 + k * p.1 := rfl

theorem connectionMatrix_eq_zero_of_lt {R : ℕ} {n : Fin (2 * R * k)} {p : Fin (2 * R) × Fin k} (h : (pairIndexEquiv R p : ℕ) < n) :
    nodePowerBasisMatrix node R n p = 0 := by
  simp only [nodePowerBasisMatrix, Matrix.of_apply]
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_X_pow_mul_nodePoly_pow]
  rw [pairIndexEquiv_val] at h
  exact h

theorem connectionMatrix_diag_eq_one {R : ℕ} (p : Fin (2 * R) × Fin k) : nodePowerBasisMatrix node R (pairIndexEquiv R p) p = 1 := by
  simp only [nodePowerBasisMatrix, Matrix.of_apply]
  rw [pairIndexEquiv_val, ← natDegree_X_pow_mul_nodePoly_pow]
  apply Monic.coeff_natDegree
  exact monic_X_pow_mul_nodePoly_pow ..

theorem exists_preimage_connection {W : Type} [AddCommGroup W] [Module ℚ W] {R : ℕ} (y : Fin (2 * R * k) → W) (d : ℕ)
    (hy : ∀ n : Fin (2 * R * k), d < (n : ℕ) → y n = 0) :
    ∃ x : Fin (2 * R) × Fin k → W, act2 W (intMatrixCast ℚ (nodePowerBasisMatrix node R)) x = y ∧
      ∀ p, d < (pairIndexEquiv R p : ℕ) → x p = 0 := by
  classical
  set B : Matrix (Fin (2 * R * k)) (Fin (2 * R) × Fin k) ℚ := intMatrixCast ℚ (nodePowerBasisMatrix node R) with hB
  set e : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := pairIndexEquiv R with he
  set B' : Matrix (Fin (2 * R * k)) (Fin (2 * R * k)) ℚ := B.submatrix id e.symm with hB'
  have hentry : ∀ a b, B' a b = ((nodePowerBasisMatrix node R a (e.symm b) : ℤ) : ℚ) := fun a b => rfl
  have hUpperTri : B'.IsUpperTriangular := by
    intro a b hab
    rw [hentry, connectionMatrix_eq_zero_of_lt node (by rw [he, Equiv.apply_symm_apply]; exact hab), Int.cast_zero]
  have hdiag : ∀ a, B' a a = 1 := by
    intro a
    have h1 := connectionMatrix_diag_eq_one node (e.symm a)
    rw [← he, Equiv.apply_symm_apply] at h1
    rw [hentry, h1, Int.cast_one]
  have hDetEqOne : B'.det = 1 := by
    rw [det_of_isUpperTriangular hUpperTri]
    simp [hdiag]
  have : Invertible B'.det := invertibleOfNonzero (by rw [hDetEqOne]; exact one_ne_zero)
  have : Invertible B' := Matrix.invertibleOfDetInvertible B'
  have hmul : B' * B'⁻¹ = 1 := Matrix.mul_inv_of_invertible B'
  have hInvUpperTri : B'⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hUpperTri
  refine ⟨fun p => act2 W B'⁻¹ y (e p), ?_, ?_⟩
  · have h2 : act2 W B' (act2 W B'⁻¹ y) = act2 W B (fun p => act2 W B'⁻¹ y (e p)) := by
      rw [hB', arithmeticAction_submatrix]
      rfl
    rw [← h2, ← arithmeticAction_mul_apply, hmul, arithmeticAction_one_apply]
  · intro p hp
    show act2 W B'⁻¹ y (e p) = 0
    rw [arithmeticAction_apply]
    apply Finset.sum_eq_zero
    intro n _
    by_cases hn : d < (n : ℕ)
    · rw [hy n hn, _root_.smul_zero]
    · have hlt : n < e p := by
        rw [Fin.lt_def]
        omega
      rw [hInvUpperTri hlt, _root_.zero_smul]


end ZetaTheory.Probabilistic.NodeDegreeBounds.ConnectionBasis
