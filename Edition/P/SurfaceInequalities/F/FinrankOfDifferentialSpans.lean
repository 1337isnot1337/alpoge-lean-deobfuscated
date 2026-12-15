/- Reading edition
Computes the dimension of a subspace of differentials as the number of independent
coefficient functions spanning it. This is used to establish the expected rank of
pluricanonical section spaces.
-/

import P.SurfaceInequalities.D.DifferentialBasesOfFunctionFields
import P.SurfaceInequalities.C.CMFieldPluriformCharacterization
noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open Module NumberField KaehlerDifferential SmoothCurveData
open Scheme (IsRegular3)
open scoped ENNReal NNReal
namespace section_rank_proof
theorem finrank_eq_of_smul_span_iff {E K V : Type} [Field E] [Field K] [Algebra E K] [AddCommGroup V] [Module K V] [Module E V]
    [IsScalarTower E K V] {ω : V} (hω : Function.Bijective fun φ : K => φ • ω) {S : Submodule E V} {n : ℕ}
    {s : Fin n → K} (hs : LinearIndependent E s) (h : ∀ φ : K, φ • ω ∈ S ↔ φ ∈ Submodule.span E (.range s)) :
    finrank E S = n := by
  let Φ : K ≃ₗ[E] V := .ofBijective ((LinearMap.toSpanSingleton K V ω).restrictScalars E) hω
  have e : S = (Submodule.span E (.range s)).map (Φ : K →ₗ[E] V) := by
    rw [← Submodule.map_comap_eq_of_surjective (f := (Φ : K →ₗ[E] V)) Φ.surjective S]
    exact congrArg _ (Submodule.ext h)
  rw [e, Φ.finrank_map_eq, finrank_span_eq_card hs, Fintype.card_fin]
end section_rank_proof
open section_rank_proof
theorem section_rank_proof : DimensionInput := by
  intro k E _ _ C hg
  have hK := (k.curveFieldComparison E C).1
  obtain ⟨t, ht, hfd⟩ := hK.1
  obtain ⟨d, d1, -, hp, hf, -⟩ := Scheme.transcendental_pluriform_reduction_proof k.toSchemeInputs E C t ht
  obtain ⟨hex, hb⟩ := differential_basis_exists2.differential_bases_exist k hK d1
  obtain ⟨g, s, hs⟩ := hex 1
  obtain rfl : C.genus2 = g := finrank_eq_of_smul_span_iff ((k.separable2 E C.field hK.1).2.2 t ⟨ht, inferInstance⟩) hs.1
    fun φ => (hf φ).trans (hs.2 φ)
  refine ⟨finrank_eq_of_smul_span_iff (height_equivalence_input_holds.bijective_smul_power_differential C k ht 1) hs.1 fun φ => (hp 1 φ).trans (hs.2 φ), fun m hm => ?_⟩
  obtain ⟨e, he⟩ := hb _ s hs hg m hm
  exact finrank_eq_of_smul_span_iff (height_equivalence_input_holds.bijective_smul_power_differential C k ht m) he.1 fun φ => (hp m φ).trans (he.2 φ)
end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
