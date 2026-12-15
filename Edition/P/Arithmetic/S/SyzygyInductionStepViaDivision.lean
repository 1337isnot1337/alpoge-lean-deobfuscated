/- Reading edition
Conjugates matrix–vector products by an automorphism and uses bounded division and
diagonalization inputs to prove the inductive step for syzygy degree bounds.
-/

module
public import P.Arithmetic.S.SyzygyBoundsUnderDegreePreservingAutomorphisms
public import P.Arithmetic.S.SyzygyBoundInductionByVariableLift

@[expose] public section

noncomputable section

namespace ArithmeticCore.Specialization12

open MvPolynomial Matrix Fintype

theorem map_mulVec_eq_conj {k σ μ ι : Type} [Field k] [Fintype ι] (ψ : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k)
    (M : Matrix μ ι (MvPolynomial σ k)) (x : ι → MvPolynomial σ k) :
    M.map ψ *ᵥ x = fun m => ψ ((M *ᵥ fun i => ψ.symm (x i)) m) := by
  funext m
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem syzygy_step_of_division : SyzygyStepAssembly := by
  intro hRefl hLogHeightDiv hCramer n β hβ g k μ ι _ _ _ _ A hsize hHomogenize
  classical
  show SyzygyDegreeBound2 A (β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3)
  obtain ⟨T, Δ, a, hDiscNeZero, hTSpec, ha, hc, hdiag, hRest⟩ :=
    hCramer k (Fin (n + 1)) μ ι g A (by omega) hHomogenize
  obtain ⟨ψ, hψ, hPsiSpec⟩ := hRefl k n Δ hDiscNeZero
  refine SyzygyDegreeBound2.of_degree_preserving_equiv ψ hψ ?_
  have hmul : a.map ψ * A.map ψ = (a * A).map ψ := (Matrix.map_mul).symm
  refine syzygy_bound_of_diagonal hLogHeightDiv hβ (A.map ψ) (by omega) T (ψ Δ) (a.map ψ) ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [hψ]
  · rw [hψ]; exact hTSpec
  · intro i m; rw [Matrix.map_apply, hψ]; exact ha i m
  · intro i j; rw [hmul, Matrix.map_apply, hψ]; exact hc i j
  · intro i j; rw [hmul, Matrix.map_apply, hdiag]; split_ifs <;> simp
  · intro x hx
    rw [hmul, map_mulVec_eq_conj] at hx
    have h1 : (a * A) *ᵥ (fun i => ψ.symm (x i)) = 0 := by
      funext m
      have := congrFun hx m
      simpa using this
    rw [map_mulVec_eq_conj, hRest _ h1]
    funext m
    simp

end ArithmeticCore.Specialization12
