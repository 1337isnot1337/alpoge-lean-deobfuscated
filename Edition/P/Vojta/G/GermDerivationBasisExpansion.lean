/- Reading edition
Uses derivation extensionality on a transcendence basis to express each germ derivation as
a linear combination of the coordinate derivations.
-/

module
public import P.Vojta.G.GermArithmeticClosureStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly

namespace DerivationExpansionFromExtensionality

variable {K : Type} [Field K] [CharZero K]

theorem derivation_eq_zero_of_mem_bot2 (d : Derivation ℚ K K) {x : K}
    (hx : x ∈ (⊥ : IntermediateField ℚ K)) : d x = 0 := by
  obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact d.map_algebraMap q

theorem sum_smul_derivation_apply {ι : Type} (s : Finset ι) (g : ι → K) (D : ι → Derivation ℚ K K)
    (x : K) : (∑ i ∈ s, g i • D i) x = ∑ i ∈ s, g i * D i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

end DerivationExpansionFromExtensionality

open DerivationExpansionFromExtensionality in
theorem derivation_expansion_of_extensionality : DerivationExpansionFromExtensionality := by
  intro baseField F _ 𝒢 d
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ 𝒢.K) 𝒢.T :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ 𝒢.K)).mp 𝒢.basis
  refine sub_eq_zero.1 (baseField 𝒢.K ⊥ 𝒢.K (Fin 𝒢.s) 𝒢.T hbot _ (fun x hx => ?_) (fun j => ?_))
  · rw [Derivation.sub_apply, sum_smul_derivation_apply, derivation_eq_zero_of_mem_bot2 d hx]
    simp [derivation_eq_zero_of_mem_bot2 _ hx]
  · rw [Derivation.sub_apply, sum_smul_derivation_apply]
    simp [𝒢.dual]

end ArithmeticCore.V.AtlasAssembly
