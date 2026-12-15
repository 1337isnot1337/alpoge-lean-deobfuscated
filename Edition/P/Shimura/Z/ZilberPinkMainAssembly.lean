/- Reading edition
Combines the many structural inputs on optimal subvarieties, Lie data, forms, finiteness
and embeddings into a single implication yielding the final main statement of the project.
-/

import P.Shimura.D.DistinguishedSetsAreSubvarietiesProof
import P.Shimura.S.SubalgebraSliceRealization
import P.Shimura.N.NoetherianChainsAndUnipotentShifts

set_option autoImplicit false
namespace MixedShimura3.Sc
open PureShimura2 MixedShimura3.productCoeff MixedShimura3.LocalUniformization Set
theorem main_statement_of_inputs5 (a : OptimalSubvarietyInputs) (y : LieAndAnalyticInputs) (anchor : AnalyticUniformizationInputs) (d : FormCharacterization) (t : frameTransportUnderBasisChange) (lc : LocalFinitenessOfTranslates) (quadratic_limit_of_bounded_defect : CoordinateComparisonAndActionGraphs) (al : SliceSubvarietyAndDimension) (idealUnit : domainAutomorphismProperties) (gp : compatibleLevelsExist)
    (down2 : ThetaHeightBoundOfGeneratingSet) (fx : polynomialFrameExists) (im : linearPeriodDecomposition) (hOrderAux : formClosureAndSeparation) (em : coordinateEmbeddingExists) : weaklySpecialIrreducible := by
  rintro n D μ₀ h₀ Γ _ ar ⟨U, μ, m, u1, hLeMul, hTripleDifferenceZero, rfl⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨l, hLCondition, -, hLResult⟩ := Descent5.subalgebra_slice_realization_holds a n D μ₀ h₀ g r B 𝔲 e U μ m u1 hLeMul hTripleDifferenceZero
  refine distinguished_set_is_subvariety a y anchor d t lc quadratic_limit_of_bounded_defect al idealUnit gp down2 fx im hOrderAux h₀ e hLCondition (fun _ u => u.1) hLResult ⟨μ, m, by simp⟩
    (fun s u p v => ⟨((idealUnit n D μ₀ h₀).2.1 p v.1).1 s (mem_weightTwo_of_mem_span u), ?_⟩) ar
  rw [FieldEmbeddingTransfer.translateWitt v.1 u, add_sub_right_comm]
  exact add_mem v.2 (Submodule.span_mono (image_mono hLeMul) u)
end MixedShimura3.Sc
