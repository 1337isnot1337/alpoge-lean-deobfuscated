/- Reading edition
If the lattice spanned by 1 and τ has only integer multipliers, then every integer matrix
compatible with τ on both sides is an integer multiple of the identity.
-/

module
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem compatible_matrix_scalar_of_no_cm {τ : ℍ}
    (hτ : ∀ α : ℂ, (∀ ω ∈ (periodPairOf τ).lattice, α * ω ∈ (periodPairOf τ).lattice) → ∃ n : ℤ, α = n)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : IsMobiusTransform X τ τ) : ∃ n : ℤ, X = n • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  obtain ⟨-, hc⟩ := hX
  set α : ℂ := (X 1 0 : ℂ) * τ + X 1 1 with hα
  have hMem17 : α ∈ (periodPairOf τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨X 1 1, X 1 0, by simp [periodPairOf, hα]; ring⟩
  have hMembership2 : α * (τ : ℂ) ∈ (periodPairOf τ).lattice :=
    PeriodPair.mem_lattice.2 ⟨X 0 1, X 0 0, by simp [periodPairOf, ← hc]; ring⟩
  obtain ⟨n, hn⟩ := hτ α fun ω hω => by
    obtain ⟨a, b, rfl⟩ := PeriodPair.mem_lattice.1 hω
    have e : α * ((a : ℂ) * (periodPairOf τ).ω₁ + b * (periodPairOf τ).ω₂) =
        a • α + b • (α * (τ : ℂ)) := by simp [periodPairOf]; ring
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ hMem17) (Submodule.smul_mem _ _ hMembership2)
  have hAux2 : X 1 0 = 0 := by
    have := congrArg Complex.im hn
    simp [hα] at this
    exact this.resolve_right τ.im_pos.ne'
  have hEleven : X 1 1 = n := by
    have := congrArg Complex.re hn
    simp [hα, hAux2] at this
    exact_mod_cast this
  rw [hn] at hc
  have hZeroAux : X 0 0 = n := by
    have := congrArg Complex.im hc
    simp at this
    exact this.resolve_right τ.im_pos.ne'
  have hPair2 : X 0 1 = 0 := by
    have := congrArg Complex.re hc
    simp [hZeroAux] at this
    exact_mod_cast this
  refine ⟨n, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hZeroAux, hPair2, hAux2, hEleven]

end ArithmeticResults
