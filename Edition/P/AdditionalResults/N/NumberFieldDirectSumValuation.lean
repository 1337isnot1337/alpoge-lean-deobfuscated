/- Reading edition
Establishes a number field instance and a direct sum homomorphism block condition as steps
toward the canonical height valuation conclusion.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
import P.Heights.L.LocalDeterminantDefectsAndGlobalHeights
import P.Heights.H.HeightBoundedCommonDenominators
import P.AdditionalResults.N.NumberFieldPlacesAndHeightBaseChange
set_option autoImplicit false

open Module
theorem CanonicalHeights2.P.val (he : CanonicalHeights2.HeightNormalization) : CanonicalHeights2.DiscreteValueAndLogHeightBounds := by
  intro F D fd hD
  have : NumberField F := ⟨⟩
  have hI : CanonicalHeights2.P.LocalDeterminantDefects.IntegralNonarchimedeanBound F := fun _ n _ h => CanonicalHeights2.P.IntegralEmbeddings.abs_le_one_of_is_integral n h
  have hL : CanonicalHeights2.P.LocalDeterminantDefects.LogHeightPlaceSum F := fun _ _ h => BoundContext.logHeight_eq_sum_place_logs h
  refine ⟨fun p v h => ?_, fun z m z0 P v hvSpec => ?_⟩
  · obtain ⟨a, π, hPiNeZero, hDefect, b⟩ := CanonicalHeights2.P.LocalDeterminantDefects.val (algebraMap F CanonicalHeights2.Q) hI hL hD h
    exact ⟨fun z m => a ⟨z, m⟩, π, π.2, fun e => hPiNeZero (Subtype.ext e), hDefect, fun z m z0 => b ⟨z, m⟩ fun e => z0 (congrArg Subtype.val e)⟩
  · have k := CanonicalHeights2.P.LocalDeterminantDefects.sum_abs_log_le_twice_height (algebraMap F CanonicalHeights2.Q) hI hL (z := ⟨z, m⟩) (fun e => z0 (congrArg Subtype.val e)) P v hvSpec
    have n0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
    have e : ![1, z] = algebraMap F CanonicalHeights2.Q ∘ ![1, ⟨z, m⟩] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    refine k.trans ?_
    rw [e, he (Fin 2) F _ _, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact (mul_div_cancel₀ _ n0.ne').ge.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hD) (div_nonneg (Height.logHeight_nonneg _) n0.le))
