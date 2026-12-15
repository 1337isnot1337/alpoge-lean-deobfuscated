/- Reading edition
Constructs a weight-two cusp form at a new level from slash invariance there, preserving
its function and Fourier coefficients.
-/

module
public import P.Consequences.M.ModularLevelAndPeriodBoundReductions

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma is_cusp_gamma_zero_of_is_cusp {M : ℕ} (hM : 1 ≤ M) {Γ : Subgroup SL(2, ℤ)}
    {c : OnePoint ℝ} (hc : IsCusp c Γ) : IsCusp c (Gamma0 M) := by
  have : NeZero M := ⟨by omega⟩
  have hCuspSL : IsCusp c 𝒮ℒ := hc.mono (by
    rintro _ ⟨g, -, rfl⟩
    exact ⟨g, rfl⟩)
  exact hCuspSL.of_isFiniteRelIndex

private noncomputable def changeLevelOfInvariant {M N : ℕ} (hM : 1 ≤ M)
    (f : CuspForm (Gamma0 M) 2)
    (hinv : ∀ γ ∈ Gamma0 N, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f) : CuspForm (Gamma0 N) 2 where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨g, hg, rfl⟩
    have h := hinv g hg
    rw [ModularForm.SL_slash] at h
    exact h
  holo' := f.holo'
  zero_at_cusps' hc := f.zero_at_cusps' (is_cusp_gamma_zero_of_is_cusp hM hc)

theorem level_descent_of_gamma_zero_invariance : LevelDescentOfGammaZeroInvariance := by
  intro M N f a hM _ hf hinv
  exact ⟨changeLevelOfInvariant hM f hinv, hf⟩

end ArithmeticResults
