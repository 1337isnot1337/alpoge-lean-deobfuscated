/- Reading edition
Packages thirty box-law, coupling and modular approximation statements into one
conjunction and proves it by assembling the individually established lemmas.
-/

import P.ExplicitBounds.B.BoxLawAndCouplingLaws
import P.ExplicitBounds.B.BoxLawShearPerturbation
import P.ExplicitBounds.B.BoxNoiseSmoothing
import P.ExplicitBounds.R.RenamingCouplingExistence
import P.ExplicitBounds.M.ModularReductionApproximationLaws

noncomputable section
namespace ArithBounds

def CouplingLaws : Prop :=
  BoxLawRestrict ∧ BoxLawCoord ∧ BoxLawRename ∧
  BoxLawOfCoupled ∧ CoupledMap ∧ BoxLawTail ∧ BoxLawShear ∧
  ExistsFreshBoxNoise ∧ BoxLawAddNoise ∧ CoupledRename ∧ RenameMul ∧
  ExistsRenamingCouplingOn ∧ ExistsRenamingCoupling ∧ ExistsRenamingBoxSample ∧ BoxLawModReduction ∧ ExistsModApproxOfUniform ∧
  ExistsModApproxFreshCoords ∧ ModApproxOfCoupled ∧ ModApproxRename ∧ ModApproxPushHom ∧ ModApproxRowOp ∧
  ModApproxRowOpInv ∧ ModApproxEntropyBound ∧ CoupledSymm ∧ CoupledTrans ∧ ModApproxMono ∧ ModApproxRestrict ∧
  BoxLawMono ∧ BoxLawRowOp ∧ ExistsRenamingCouplingOfBoxLaws

theorem coupling_laws_hold : CouplingLaws :=
  ⟨box_law_restrict, box_law_coord, box_law_rename,
    box_law_of_coupled, coupled_map, box_law_tail, box_law_shear,
    exists_fresh_box_noise, box_law_add_noise, coupled_rename,
    rename_mul2, exists_renaming_coupling_on, exists_renaming_coupling2,
    exists_renaming_box_sample, box_law_mod_reduction, exists_mod_approx_of_uniform,
    exists_mod_approx_fresh_coords, mod_approx_of_coupled, mod_approx_rename, mod_approx_push_hom,
    mod_approx_row_op, mod_approx_row_op_inv, mod_approx_entropy_bound, coupled_symm,
    coupled_trans, mod_approx_mono, mod_approx_restrict, box_law_mono, box_law_row_op,
    exists_renaming_coupling_of_box_laws⟩

end ArithBounds
