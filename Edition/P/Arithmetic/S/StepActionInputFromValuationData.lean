/- Reading edition
Proves the step action input by extracting a positive exponent and action data from the
group action hypothesis and combining them with monotonicity of spaces.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem step_action_statement : EigenSetupGoal := by
  intro hC hInputAux hMatrixInput L K _ _ _ _ X E φ e ζ d s hP
  obtain ⟨-, hp1, hA⟩ := hMatrixInput L K X
  have hI := hC.spaceMono
  have hPullPow : ∀ n : ℕ, pull X φ ^ n = pull X (φ ^ n) := fun n => ((hA φ φ).2.2.1 n).2.symm
  have hPullMem : ∀ v ∈ X.R 2 E, pull X φ v ∈ X.R 2 E := by
    intro v hWitness
    unfold Frame.R at hWitness ⊢
    rw [hI] at hWitness ⊢
    intro P
    obtain ⟨P0, rfl⟩ := (hA φ φ).2.2.2.1.2 P
    by_cases hVNe3 : v = 0
    · left; rw [hVNe3, map_zero]
    have h1 := ((hInputAux L K K X X φ).2.2 P0 (act2 φ P0) rfl).1 v hVNe3
    have h2 := hWitness P0
    rw [P0.upperTail_iff_of_ne_zero hVNe3] at h2
    right
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h2 ⊢
    rw [hP.inv P0]
    change _ ≤ (act2 φ P0).order3 (φ v * X.D (φ X.x) ^ 2)
    linarith
  have hDegEq : ((2 : ℤ) • X.K + E).indexWeight = 2 * (genus2 L K : ℤ) - 2 + d := by
    rw [Divisor2.degree_add3, Divisor2.degree_zsmul, hC.degreeAdd L K X, hP.card]
    have := congrArg (Nat.cast : ℕ → ℤ) hP.deg
    push_cast at this
    linarith
  have hst := hP.stability_of_bounds
  have hFinrank := hC.weightData L K ((2 : ℤ) • X.K + E) (by rw [hDegEq]; omega)
  rw [hDegEq] at hFinrank
  have hfr : (finrank L (X.R 2 E) : ℤ) = 2 * (genus2 L K : ℤ) - 2 + d + 1 - genus2 L K := hFinrank
  refine ⟨⟨hP.pos, hP.prim, hC.finiteDim L K _, hPullMem, fun v _ => ?_⟩, ?_, ?_, ?_⟩
  · rw [hPullPow, hP.pow, hp1, Module.End.one_apply]
  · have := hP.deg
    omega
  · rw [hDegEq]
    have := hP.deg
    omega
  · intro j hj
    obtain ⟨v, hWitness, hVNe3⟩ : ∃ v ∈ X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j), v ≠ 0 := by
      apply Submodule.exists_mem_ne_zero_of_ne_bot
      intro hb
      apply hj
      unfold eigenspaceDim
      rw [hb]
      simp
    have hEigen : pull X φ v = ζ ^ j • v := Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 hWitness).2
    have hPullPowApply : ∀ n : ℕ, (pull X φ ^ n) v = (ζ ^ j) ^ n • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Module.End.mul_apply, hEigen, map_smul, ih, smul_smul, ← pow_succ']
    have h1 := hPullPowApply (orderOf φ)
    rw [hPullPow, pow_orderOf_eq_one, hp1, Module.End.one_apply] at h1
    have h3 : (ζ ^ j) ^ orderOf φ = 1 := by
      by_contra hNonzero
      apply hVNe3
      have h4 : ((ζ ^ j) ^ orderOf φ - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      exact (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hNonzero)
    rw [← pow_mul] at h3
    exact (hP.prim.pow_eq_one_iff_dvd _).1 h3

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
