/- Reading edition
Compares two generators of a component germ using pair conditions, form heights,
discriminant and derivation inputs, deriving a conclusion whose exact meaning depends on
predicates defined elsewhere.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

theorem component_generator_comparison : GenusBoundOfDifferentialReduction := by
  intro hPairs formHeight hDiscrAux hExistence hDerivationAux hReduced M Γ g g' hg hg'
  obtain ⟨c, hc, hcSpec, z, hz, -⟩ := Γ.generic2
  have hsep : IsSeparatingTranscendental M.F c.2 := (hDiscrAux M c hc).2.1
  have hbij : Function.Bijective fun s : M.K => s • KaehlerDifferential.D M.F M.K c.2 :=
    (hPairs M.F M.K M.function.1).2.2 c.2 hsep
  obtain ⟨-, hgSpec2⟩ := ((formHeight M.F M.K).1 g).mp hg
  have hFinDim2 : FiniteDimensional M.F (regularFormsAtAllValuationRings M.F M.K) := ((formHeight M.F M.K).2 M.function).1
  obtain ⟨hRestrictEq, hgMem⟩ := ((formHeight M.residueField4 Γ.L).1 g').mp hg'
  have hFinDimRes : FiniteDimensional M.residueField4 (regularFormsAtAllValuationRings M.residueField4 Γ.L) := ((formHeight M.residueField4 Γ.L).2 hRestrictEq).1
  obtain ⟨-, -, -, -, hD, -⟩ := hDerivationAux M Γ z c hc hcSpec hz
  let φ : M.K →ₗ[M.F] Ω[M.K⁄M.F] :=
    { toFun := fun s => s • KaehlerDifferential.D M.F M.K c.2
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a s => by simp [smul_assoc] }
  let e : M.K ≃ₗ[M.F] Ω[M.K⁄M.F] := LinearEquiv.ofBijective φ hbij
  let E : Submodule M.F M.K := (regularFormsAtAllValuationRings M.F M.K).comap e.toLinearMap
  have hMapEq : E.map e.toLinearMap = regularFormsAtAllValuationRings M.F M.K :=
    Submodule.map_comap_eq_of_surjective e.surjective _
  let equivE : E ≃ₗ[M.F] regularFormsAtAllValuationRings M.F M.K :=
    (e.submoduleMap E).trans (LinearEquiv.ofEq _ _ hMapEq)
  have hFinDimE : FiniteDimensional M.F E := LinearEquiv.finiteDimensional equivE.symm
  obtain ⟨E', hSubE, hrk⟩ := hExistence M Γ E hFinDimE
  let diffMap : E' →ₗ[M.residueField4] Ω[Γ.L⁄M.residueField4] :=
    { toFun := fun s => s.1 • KaehlerDifferential.D M.residueField4 Γ.L (Γ.ρ z)
      map_add' := fun a b => by simp [add_smul]
      map_smul' := fun a s => by simp [smul_assoc] }
  have hψ : ∀ s, diffMap s ∈ regularFormsAtAllValuationRings M.residueField4 Γ.L := by
    intro s
    have hs : s.1 ∈ (E' : Set Γ.L) := s.2
    rw [hSubE] at hs
    obtain ⟨f, hf, hfEq⟩ := hs
    have hfE : f.1 • KaehlerDifferential.D M.F M.K z.1 ∈ regularFormsAtAllValuationRings M.F M.K := by
      rw [hz]; exact hf
    have := hReduced M Γ f z hfE
    show s.1 • KaehlerDifferential.D M.residueField4 Γ.L (Γ.ρ z) ∈ regularFormsAtAllValuationRings M.residueField4 Γ.L
    rw [← hfEq]; exact this
  let ψ : E' →ₗ[M.residueField4] regularFormsAtAllValuationRings M.residueField4 Γ.L := LinearMap.codRestrict _ diffMap hψ
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    have h0 : s.1 • KaehlerDifferential.D M.residueField4 Γ.L (Γ.ρ z) = 0 := congrArg Subtype.val hs
    rcases smul_eq_zero.mp h0 with h | h
    · exact Subtype.ext h
    · exact absurd h hD
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [← hgSpec2, ← hgMem, ← equivE.finrank_eq, ← hrk]
  exact hle

end ArithmeticCore.SmoothCurveData
