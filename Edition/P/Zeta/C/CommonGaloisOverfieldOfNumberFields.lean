/- Reading edition
Constructs a number field extending a given tower of number fields that is Galois over
both ℚ and the lower field.
-/

module

public import P.Zeta.I.InducedRestrictedCharacter

@[expose] public section

namespace ZetaTheory.GaloisInduction

open NumberField IntermediateField

theorem exists_galois_extension_over_rat_and_base (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : Algebra L M)
      (_ : IsScalarTower K L M) (_ : IsGalois ℚ M), IsGalois K M := by
  let A := AlgebraicClosure L
  haveI : Algebra.IsAlgebraic ℚ A := Algebra.IsAlgebraic.trans ℚ L A
  haveI : IsAlgClosure ℚ A := ⟨inferInstance, inferInstance⟩
  haveI : Normal ℚ A := IsAlgClosure.normal ℚ A
  let M := normalClosure ℚ L A
  haveI hfin : FiniteDimensional ℚ M := inferInstance
  haveI hnorm : Normal ℚ M := inferInstance
  haveI galoisRatM : IsGalois ℚ M := ⟨⟩
  letI algebraKM : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  haveI tow : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower ℚ K M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  haveI numberFieldM : NumberField M := ⟨⟩
  refine ⟨M, inferInstance, numberFieldM, algebraKM, inferInstance, tow, ?_, ?_⟩
  · convert galoisRatM
  · exact IsGalois.tower_top_of_isGalois ℚ K M

end ZetaTheory.GaloisInduction
