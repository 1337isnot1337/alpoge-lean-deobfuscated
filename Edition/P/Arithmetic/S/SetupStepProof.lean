/- Reading edition
Proves the setup step by extracting chart data at each index and checking the required
properties from the given hypotheses.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem exists_local_parameter_of_model : SetupStep := by
  intro L Ω F _ _ _ _ _ _ t _ C b B S M hB hw γ hγ i
  obtain ⟨π, hπ, hg⟩ := (hw _).1 ⟨i, rfl⟩
  obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hπ
  have e : ∀ f, (M.v i).comap (C.ρ γ).symm.toRingHom (C.ρ γ f) = M.v i f := fun f => by simp
  obtain ⟨j, hj⟩ := (hw ((M.v i).comap (C.ρ γ).symm.toRingHom)).2 ⟨(γ π.1, γ π.2),
    Finset.mem_offDiag.2 ⟨hB γ _ h1, hB γ _ h2, γ.injective.ne h3⟩, fun c => by
      obtain ⟨c, rfl⟩ := γ.surjective c
      have : normalizedCoordinate2 C.X.x (γ π.1) (γ π.2) = C.ρ γ (normalizedCoordinate2 C.X.x π.1 π.2) := by
        simp only [normalizedCoordinate2, map_div₀, map_sub, C.hFixed66, C.fix]
      rw [this, ← C.hFixed66, ← map_sub, e, e, ← hγ c]
      exact hg c⟩
  exact ⟨j, fun f => by rw [hj, e]⟩

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
