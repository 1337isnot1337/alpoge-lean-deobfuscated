/- Reading edition
Derives the global sections input from scheme inputs, integrality and several further
hypotheses, first establishing that the curve's field is a function field over the number
field.
-/

import P.SurfaceInequalities.P.PluricanonicalSectionLattice
import P.SurfaceInequalities.T.TranscendentalPluriformReduction

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurveData TopologicalSpace
open scoped TensorProduct

open PluricanonicalLattice in
theorem global_sections_input_proof : GlobalSectionsInput := by
  intro hInputs hI hP hC hS hL hF E _ _ C 𝒳 f i m hM hm
  have hf : IsFunctionField2 E C.field := (hInputs.curveFieldComparison E C).1
  obtain ⟨t, ht, -⟩ := hf.1
  obtain ⟨d, h1, hD, hreg, -⟩ := Scheme.transcendental_pluriform_reduction_proof hInputs.toSchemeInputs E C t ht
  obtain ⟨hA, hH⟩ := hF E C 𝒳 f i m hM hm d t ht h1 hD
  obtain ⟨M, hM2, hfg, hRest⟩ := hL E C.field hf d t m ht h1 hD hm hA
  let L := LinearMap.toSpanSingleton C.field _ (power2 E m (D E C.field t))
  have hL : ∀ φ, L φ = φ • power2 E m (D E C.field t) := fun _ => rfl
  have hb := bijective_smul_power_differential2 hInputs ht m
  have hImage : (integralDifferentialLattice C f i m : Set _) = L '' M := by
    ext ω
    obtain ⟨φ, rfl⟩ := hb.2 ω
    rw [hM2]
    exact (hH φ).trans (Function.Injective.mem_set_image (f := L) hb.1).symm
  refine ⟨fun U δ hU hDelta => ?_, mem_global_sections_iff_local_generator hP hM h1 hD m, fun ω => ⟨fun hω y => ?_, fun H => ?_⟩, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (Opens.ne_bot_iff_nonempty U).mp hDelta
    have h := generic2 hI hM hy
    obtain ⟨_, e, hg, -, hr, -⟩ := hI E (𝓞 E) C 𝒳 f i hM
    have g : genericPoint 𝒳 ∈ U := hg ▸ h
    obtain ⟨B, θ, -, -, hθ⟩ := chart2 hP hM h1 hD h hU
    exact ⟨h, fun a b hab => germ_injective_of_isIntegral 𝒳 _ g (e.injective (by rw [hr U g h, hr U g h, hab])),
      _, (hθ _).mpr rfl, fun ϑ => (hθ ϑ).mp⟩
  · obtain ⟨U, h, ϑ, hy, hU⟩ := exists_generator_neighborhood hI hP hM h1 hD y
    obtain ⟨a, ha⟩ := (mem_global_sections_iff_local_generator hP hM h1 hD m ω).mp hω U h ϑ hU
    exact ⟨U, h, ϑ, a, hy, hU, ha⟩
  · obtain ⟨φ, rfl⟩ := hb.2 ω
    exact (hH φ).mpr (mem_unit_sublattice_of_local_generator hInputs hP hC hS hM ht h1 hD hm φ H)
  · have : integralDifferentialLattice C f i m = M.map (L.restrictScalars (𝓞 E)) := SetLike.coe_injective hImage
    rw [Module.Finite.iff_fg, this]
    exact hfg.map _
  · have h2 : Submodule.span E (integralDifferentialLattice C f i m : Set _) =
        (Submodule.span E (M : Set C.field)).map (L.restrictScalars E) := by
      rw [hImage, Submodule.map_span]
      rfl
    rw [h2]
    ext ω
    obtain ⟨φ, rfl⟩ := hb.2 ω
    refine Iff.trans ?_ ((hreg m φ).trans (hRest φ)).symm
    exact Function.Injective.mem_set_image (f := L) hb.1

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
