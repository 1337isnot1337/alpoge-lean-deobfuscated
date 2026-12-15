/- Reading edition
Shows that if all elements of a subgroup of GL2(𝔽ₚ) share a common eigenvector, some
nonzero traceless matrix ψ satisfies gψ = c·ψg for every g in the subgroup.
-/

module

public import Mathlib

@[expose] public section

namespace ArithmeticResults

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem exists_traceless_twisted_commuting_of_eigenvector {G : Subgroup (GL (Fin 2) (ZMod p))}
    (hWitness : ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧
      ∀ h ∈ G, ∃ c : ZMod p, (h : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v) :
    ∃ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ ≠ 0 ∧ ψ.trace = 0 ∧
      ∀ g ∈ G, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * ψ = c • (ψ * g) := by
  obtain ⟨v, hNz2, hValFormula2⟩ := hWitness
  refine ⟨!![-(v 0 * v 1), v 0 * v 0; -(v 1 * v 1), v 1 * v 0], ?_, ?_, ?_⟩
  · intro h
    apply hNz2
    have h0 : v 0 * v 0 = 0 := by simpa using congrFun (congrFun h 0) 1
    have h1 : v 1 * v 1 = 0 := by simpa using congrFun (congrFun h 1) 0
    ext i
    fin_cases i <;> simp_all
  · simp [Matrix.trace_fin_two, mul_comm]
  · intro g hg
    obtain ⟨c, hc⟩ := hValFormula2 g hg
    have hd := Matrix.GeneralLinearGroup.det_ne_zero g
    set M : Matrix (Fin 2) (Fin 2) (ZMod p) := (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    set ψ : Matrix (Fin 2) (Fin 2) (ZMod p) :=
      !![-(v 0 * v 1), v 0 * v 0; -(v 1 * v 1), v 1 * v 0] with hψ
    have hKPow : M 0 0 * v 0 + M 0 1 * v 1 = c * v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
    have E2 : M 1 0 * v 0 + M 1 1 * v 1 = c * v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 1
    rw [Matrix.det_fin_two] at hd
    have hMatrixEq2 : M * ψ = c • ψ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hψ, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two]
      · linear_combination (-v 1) * hKPow
      · linear_combination v 0 * hKPow
      · linear_combination (-v 1) * E2
      · linear_combination v 0 * E2
    have hPsiAux15 : c • (ψ * M) = (M 0 0 * M 1 1 - M 0 1 * M 1 0) • ψ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hψ, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      · linear_combination v 0 * (-M 1 0 * hKPow + M 0 0 * E2)
      · linear_combination v 0 * (-M 1 1 * hKPow + M 0 1 * E2)
      · linear_combination v 1 * (-M 1 0 * hKPow + M 0 0 * E2)
      · linear_combination v 1 * (-M 1 1 * hKPow + M 0 1 * E2)
    refine ⟨c ^ 2 * (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹, ?_⟩
    rw [hMatrixEq2, mul_comm, ← smul_smul, pow_two, ← smul_smul, hPsiAux15, smul_smul, smul_smul,
      mul_right_comm, inv_mul_cancel₀ hd, one_mul]

end ArithmeticResults
