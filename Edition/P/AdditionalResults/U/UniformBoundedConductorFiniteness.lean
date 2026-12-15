/- Reading edition
Conjectures a specialization model with uniformly bounded numbers of specializations of
bounded conductor over number fields of fixed degree and bounded discriminant.
-/

module
public import P.AdditionalResults.B.BoundedTruncationSpecializationFiniteness

@[expose] public section

namespace StatementData

open NumberField Module

def UniformBoundedConductorFiniteness : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.IsLogForm2 m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ U : P.SpecializationModel f, ∀ (d : ℕ) (Δ B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F],
      finrank ℚ F = d → |(discr F : ℝ)| ≤ Δ →
      {φ : U.A →ₐ[ℚ] F | P.truncCount2 (fun i => φ ⟨P.x i, U.mapped_mem_singleton_field i⟩) ≤ B}.Finite ∧
      {φ : U.A →ₐ[ℚ] F | P.truncCount2 (fun i => φ ⟨P.x i, U.mapped_mem_singleton_field i⟩) ≤ B}.ncard ≤ k

end StatementData
