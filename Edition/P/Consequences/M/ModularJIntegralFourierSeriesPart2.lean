/- Reading edition
Proves that the modular j invariant is holomorphic and that qj has an integral Fourier
expansion with constant coefficient one.
-/

module
public import P.Consequences.M.MatrixFourierTransformsAndFrickeSums
public import P.AdditionalResults.I.IntegralJInvariantQExpansion

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups Manifold

private lemma mdifferentiable_jFunction : MDiff modularJ :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero

theorem exists_integral_j_fourier_expansion :
    ∃ a : ℕ → ℤ, a 0 = 1 ∧ HasShiftedQExpansion 1 1 modularJ (fun k => (a k : ℂ)) := by
  obtain ⟨c, hc0, -, hc⟩ := ModularForm.exists_integral_q_times_j_expansion
  refine ⟨c, hc0, mdifferentiable_jFunction, fun τ => ?_⟩
  simpa [modularJ, ModularForm.jInvariant] using hc τ

end ArithmeticResults
