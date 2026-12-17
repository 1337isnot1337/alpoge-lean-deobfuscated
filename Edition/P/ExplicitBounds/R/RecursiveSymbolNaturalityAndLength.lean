/- Reading edition
Shows that normalized derivatives, companion matrices, Hasse characteristic polynomials,
recursive symbol lists, generic monic polynomials, and the combined root invariant list
commute with maps of rational algebras. The matrix evaluation lemma holds for arbitrary
ring homomorphisms. A recursive symbol list at parameter n has length one less than the
factorial of n plus one. The combined list for a coefficient vector of length d has length
at most twice the factorial of d plus one. Despite its name, `local_arithmetic_main` is the recursive symbol list construction,
not a main theorem.
-/

import P.ExplicitBounds.R.RootInvariantListStatements

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelBounds
open Polynomial

namespace SymbolNaturality

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem normalized_deriv_map (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    normalizedDerivative n (g.map (φ : R →+* S)) = (normalizedDerivative n g).map (φ : R →+* S) := by
  ext i
  simp [normalizedDerivative, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]

theorem companion_matrix_map (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    companionMatrix n (g.map (φ : R →+* S)) = (companionMatrix n g).map φ := by
  ext i j
  simp only [companionMatrix, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem aeval_map_matrix (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval (M.map φ) (p.map φ) = (aeval M p).map φ := by
  have hc : (algebraMap S (Matrix (Fin n) (Fin n) S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
    ext r i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal,
      Matrix.map_apply, Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    split_ifs <;> simp
  rw [aeval_def, aeval_def, eval₂_map, hc, ← RingHom.mapMatrix_apply]
  exact (hom_eval₂ p _ φ.mapMatrix M).symm

theorem hasse_charpoly_map (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    hasseCharpoly n k (g.map (φ : R →+* S)) = (hasseCharpoly n k g).map (φ : R →+* S) := by
  rw [hasseCharpoly, hasseCharpoly, normalized_deriv_map, companion_matrix_map, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact aeval_map_matrix (φ : R →+* S) _ _

theorem recursive_symbols_map (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    local_arithmetic_main n (g.map (φ : R →+* S)) = (local_arithmetic_main n g).map φ := by
  induction n generalizing g with
  | zero => simp [local_arithmetic_main]
  | succ n ih =>
    simp only [local_arithmetic_main, List.map_append, List.map_map, List.map_flatMap, normalized_deriv_map, ih,
      hasse_charpoly_map]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]

theorem recursive_symbols_length_add_one (n : ℕ) (g : R[X]) : (local_arithmetic_main n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [local_arithmetic_main]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (local_arithmetic_main n q).length = m := fun q => by have := ih q; omega
    simp only [local_arithmetic_main, List.length_append, List.length_map, List.length_range,
      List.length_flatMap, h, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring

theorem monic_coeff_vector_comp_map (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    genericMonic (φ ∘ t) = (genericMonic t).map (φ : R →+* S) := by
  simp [genericMonic, Polynomial.map_add, Polynomial.map_sum]

theorem symbol_list_map (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    rootInvariants (φ ∘ t) = (rootInvariants t).map φ := by
  have h2 : (-1) ^ d * (genericMonic (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (genericMonic t).comp (1 - X)).map (φ : R →+* S) := by
    simp [monic_coeff_vector_comp_map, Polynomial.map_mul, Polynomial.map_comp]
  rw [rootInvariants, rootInvariants, h2, monic_coeff_vector_comp_map, recursive_symbols_map, recursive_symbols_map, List.map_append]

theorem symbol_list_length_le {d : ℕ} (t : Fin d → R) : (rootInvariants t).length ≤
    2 * (d + 1).factorial := by
  have h1 := recursive_symbols_length_add_one d (genericMonic t)
  have h2 := recursive_symbols_length_add_one d ((-1) ^ d * (genericMonic t).comp (1 - X))
  rw [rootInvariants, List.length_append]
  omega

end SymbolNaturality
end ArithBounds.ProjectiveEstimates.LevelBounds
