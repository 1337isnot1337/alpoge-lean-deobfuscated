/- Reading edition
Shows that cone input with degree estimates, join-preserving filtration, Frobenius
invariant dimension and scalar extension can be packaged into extension data over a Galois
number field.
-/

module
public import P.AuxiliaryBounds.E.EquivariantScalarExtensions
public import P.AuxiliaryBounds.G.GaloisAutomorphismMatrices

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory

theorem Ext.exists_extension_of_galois (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : ArithmeticModel) (deg : DegreeTheory A)
    (additionLawsExistIff : deg.DegreeEstimates 2000) (exact : FiltrationPreservesJoins A) (frob : FrobeniusInvariantReductionDim A) (input : scalarExtensionExists) :
    ∃ h : Ext L, h.A = A ∧ HEq h.deg deg := by
  classical
  let ω : Module.Basis (Fin (Module.finrank ℚ L)) ℤ (𝓞 L) :=
    Module.finBasisOfFinrankEq ℤ (𝓞 L) (NumberField.RingOfIntegers.rank L)
  obtain ⟨b, hb, hInputBound, hwe, hwx, hd, hInputTail, hInputFinal⟩ := input L A ω
  refine ⟨
    { D := Fin (Module.finrank ℚ L)
      ω := ω
      b := b
      b_eq := hb
      A := A
      deg := deg
      additionLawsExistIff := additionLawsExistIff
      exact := exact
      frob := frob
      W := hInputBound.W
      dense := fun κ _ S ε hε => hd S ε hε
      e := hInputBound.e
      e_inj := hInputBound.e_inj
      eqMap := hInputBound.eqMap
      e_map := hInputBound.e_map
      baseCompat2 := hInputBound.baseCompat2
      compatMap := hInputBound.compatMap
      naturality2 := hInputBound.naturality2
      ext := hInputBound.ext
      cellMap := hInputBound.cellMap
      filtrationStep := hInputBound.filtrationStep
      generated_e := fun S hS => hwe S hS
      generated_ext := fun U hU => hwx U hU
      galoisAct3 := fun σ κ _ S => by
        letI := Classical.decEq κ
        exact (hInputBound.exists_galois_transport σ S).choose
      galoisActSpec := by
        intro σ κ _ inst S
        obtain rfl : inst = Classical.decEq κ := Subsingleton.elim _ _
        exact (hInputBound.exists_galois_transport σ S).choose_spec
      scalar := by
        intro ℓ κ _ _ S a ha
        exact hInputTail ℓ S a ha
      map_renaming_eq_action := by
        intro P hP ι g κ _ _ S
        exact (hInputFinal P hP ι).1 g S
      red_add := by
        intro P hP ι κ κ' _ _ _ _ S S'
        exact (hInputFinal P hP ι).2.1 S S'
      red_shift_bounds := by
        intro P hP ι κ κ' _ _ _ _ t S
        exact (hInputFinal P hP ι).2.2.1 t S
      primeEmbedSpec := by
        intro P hP ι U
        exact (hInputFinal P hP ι).2.2.2 U }, rfl, HEq.rfl⟩

end ZeroEstimates.Field
