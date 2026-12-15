/- Reading edition
Realizes an intermediate number field as a larger ground field while preserving the given
coordinates and logarithmic height and computing its absolute degree.
-/

import P.AdditionalResults.B.BoundedDivisionAndSemiabelianCosets

namespace AbelianSetting2.DivisionCosetBoundTransfer
open NumberField Module Height

theorem exists_ground_extension_same_height {F : Ground2} [NumberField F] (F' : IntermediateField F Algebraic2) [NumberField F']
    {ι : Type} (y : ι → F') :
    ∃ (F'' : Ground2) (_ : NumberField F'') (y'' : ι → F''), F ≤ F'' ∧ (∀ l, (y'' l : Algebraic2) = y l) ∧
      finrank ℚ F'' = finrank ℚ F * finrank F F' ∧ logHeight y'' = logHeight y := by
  have : NumberField (F'.restrictScalars ℚ) := ‹NumberField F'›
  have : FiniteDimensional F F' := Module.Finite.of_restrictScalars_finite ℚ F F'
  refine ⟨F'.restrictScalars ℚ, inferInstance, fun l => ⟨y l, (y l).2⟩, fun x hx => ?_, fun _ => rfl,
    (Module.finrank_mul_finrank ℚ F F').symm, rfl⟩
  exact (IntermediateField.mem_restrictScalars ℚ).2 (F'.algebraMap_mem ⟨x, hx⟩)

end AbelianSetting2.DivisionCosetBoundTransfer
