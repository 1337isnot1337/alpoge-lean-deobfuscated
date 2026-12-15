/- Reading edition
Proves finite dimensionality of the complex span of functions invariant under the
principal congruence subgroup whose modular translates admit q-expansions with a common
shift.
-/

module
public import P.Consequences.M.ModularProductsAndAuxiliaryExpansionData
public import P.AdditionalResults.B.BoundedPoleModularFunctionRank

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : ModMatrix p → ModMatrix p → ℍ → ℂ} {ψ : ModMatrix p}

theorem finite_span_of_shifted_q_expansions {ι : Type}
    (f : ι → ℍ → ℂ) (A : ℕ)
    (hf : ∀ i (g : SL(2, ℤ)), ∃ φ : ℕ → ℂ, HasShiftedQExpansion2 p A (fun τ => f i (g • τ)) φ)
    (hInvariance3 : ∀ i (g : SL(2, ℤ)), g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ τ, f i (g • τ) = f i τ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hle : Submodule.span ℂ (Set.range f) ≤ ModularForm.boundedPoleModularFunctions p A := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨fun γ hγ τ => hInvariance3 i γ ?_ τ, fun γ => ?_⟩
    · have h1 := congrArg Subtype.val (CongruenceSubgroup.Gamma_mem'.mp hγ)
      simpa using h1
    · obtain ⟨φ, -, hφ⟩ := hf i γ
      exact ⟨φ, fun τ => by simpa using hφ τ⟩
  have hfin : FiniteDimensional ℂ (ModularForm.boundedPoleModularFunctions p A) := by
    rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
    exact (ModularForm.rank_boundedPoleModularFunctions_le hp A).trans_lt
      (by exact_mod_cast Cardinal.natCast_lt_aleph0)
  exact Submodule.finiteDimensional_of_le hle

end ArithmeticResults
