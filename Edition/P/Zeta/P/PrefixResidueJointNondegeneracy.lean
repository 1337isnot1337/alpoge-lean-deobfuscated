/- Reading edition
Proves joint nondegeneracy of the top-level prime-power prefix residue together with the
underlying modular inputs by reducing along the canonical ring homomorphism from the full
modulus.
-/

module

public import P.Zeta.C.CascadeBasicArithmeticAndDigitBounds
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ZetaTheory.Local2.ModularCascade.ControlData

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.Local2.ModularCascade

variable {S : ScaleConditions} {D : Type} [Fintype D] [DecidableEq D] (L : Construction3 S D)

theorem nondegenerate_prefixMod_V_A : Uniform2 fun ω => (L.upper_companion S.r ω, L.V ω, L.A ω) := by
  have hdvd : S.P ^ S.r ∣ S.Ω := ⟨S.w, rfl⟩
  let g : ZMod S.Ω →+* ZMod (S.P ^ S.r) := ZMod.castHom hdvd (ZMod (S.P ^ S.r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let mapCopies : ResidueVector D S.Ω →+ ResidueVector D (S.P ^ S.r) := AddMonoidHom.compLeft g.toAddMonoidHom D
  have hCopySumMapSurjective : Function.Surjective mapCopies := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : ResidueVector D S.Ω × ResidueVector D S.totalVGram × ((j : Fin S.r) → ResidueVector D (S.N (j + 1))) × (Fin S.r → ResidueVector D S.sizeBound3) →+
      ResidueVector D (S.P ^ S.r) × ResidueVector D S.totalVGram × ((j : Fin S.r) → ResidueVector D (S.N (j + 1))) :=
    mapCopies.prodMap ((AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _))
  have hf : Function.Surjective f := by
    rintro ⟨y, v, a⟩
    obtain ⟨x, hx⟩ := hCopySumMapSurjective y
    exact ⟨(x, v, a, 0), by simp [f, hx]⟩
  have h := Uniform2.comp L.exists_uniform_multiplier_of_lifts (uniform_fibers_surjective_add_hom f hf)
  convert h using 1
  funext ω
  simp [f, mapCopies, g, Construction3.upper_companion]
  funext c
  show ((L.baseCoord7 ω c).val : ZMod (S.P ^ S.r)) = ZMod.cast (L.baseCoord7 ω c)
  rw [ZMod.cast_eq_val]

end ZetaTheory.Local2.ModularCascade.ControlData
