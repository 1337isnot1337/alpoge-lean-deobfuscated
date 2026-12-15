/- Reading edition
Establishes an imported structural fact about an intermediate field M of an extension,
equipping the ambient field with an M-algebra structure to prove both directions of the
stated equivalence.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework
import P.Arithmetic.A.AlgebraicIndependenceTowers
import P.Arithmetic.T.TranscendenceBasisAutomorphisms

namespace ArithmeticCore.ValuedFunctionFields.curve2

theorem tower_extension_fact_holds : IntermediateFieldStep := by
  intro K Ω _ _ _ _ M E
  refine ⟨fun hMLeE hE => ?_, fun _ x hx => ?_⟩
  · let : Algebra M E := (IntermediateField.inclusion hMLeE).toRingHom.toAlgebra
    have : IsScalarTower K M E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.EssFiniteType K E := IntermediateField.essFiniteType_iff.mpr hE
    have := TranscendenceBasisTools.essFiniteType_of_tower K M E
    exact IntermediateField.essFiniteType_iff.mp this
  · have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    obtain ⟨c, hc⟩ := TranscendenceBasisTools.mem_range_of_fixed_by_all_aut2 x hx
    rw [← hc]
    exact c.2

end ArithmeticCore.ValuedFunctionFields.curve2
