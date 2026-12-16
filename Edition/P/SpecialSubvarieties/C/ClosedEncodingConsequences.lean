/- Reading edition
Applies the joint zeta and Chebotarev input to four pure and mixed Shimura model and
intersection bounds. Its combined form also gives monodromy semisimplicity.
-/

import P.SpecialSubvarieties.A.AtomwiseConclusionAssembly
import P.SpecialSubvarieties.P.PureModelHeightAssembly
import P.SpecialSubvarieties.M.MixedShimuraModelHeightCorollaries
import P.SpecialSubvarieties.A.AuxiliaryEncodingAssembly
import P.SpecialSubvarieties.C.CombinedInputWithConstant
import P.SpecialSubvarieties.C.CompatibleAnalyticInputAssembly

theorem Closed2.MainResult2.joint_input_consequence : _root_.PureShimuraBounds2.existsModelWithBounds := _root_.MainResult2.joint_input_consequence _root_.EffectiveChebotarev.both
theorem Closed2.MainResult2.importedPureModelHeightsProof : _root_.PureShimuraBounds2.existsModelWithFullBounds := _root_.MainResult2.importedPureModelHeightsProof _root_.EffectiveChebotarev.both
theorem Closed2.MainResult2.importedPureAnyModelBoundsProof : _root_.PureShimuraBounds2.ArithmeticIntersectionBounds := _root_.MainResult2.importedPureAnyModelBoundsProof _root_.EffectiveChebotarev.both
theorem Closed2.ShimuraComponentBounds.J.importedMixedShimuraHeightsProof : _root_.ShimuraComponentBounds.Q.EffectiveMixedShimuraModelForm := _root_.ShimuraComponentBounds.J.importedMixedShimuraHeightsProof _root_.EffectiveChebotarev.both
theorem Closed2.FinitenessBranchBridge.monodromy_semisimplicity : _root_.PureShimura2.MonodromySemisimplicity := _root_.FinitenessBranchBridge.monodromy_semisimplicity_of_combined_input _root_.EffectiveChebotarev.both.to_combined_input
