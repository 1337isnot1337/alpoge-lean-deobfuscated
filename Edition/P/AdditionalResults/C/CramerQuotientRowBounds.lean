/- Reading edition
Establishes the projective Cramer quotient bound by applying a row estimate to the index
sequence obtained by adjoining a distinguished index.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness
import P.Varieties.J.JacobianMinorExpansion
set_option autoImplicit false

theorem ProjectiveVarieties2.cramer_quotient_bound : ProjectiveVarieties2.JacobianDerivationLaws := by
  intro N c A _ G κ j
  have r := fun f => (ProjectiveVarieties2.RowData.row G (Fin.cons j κ) f :)
  refine ⟨fun f => ((r f).trans (ProjectiveVarieties2.RowData.sum_pderiv_chain_rule _ f _)).trans (Finset.sum_congr rfl fun i _ => congrArg _ (r _).symm), ProjectiveVarieties2.RowData.jacobian_det_cons_repeat_eq_zero G _, ProjectiveVarieties2.RowData.jacobian_det_cons_X G κ j, fun d h i => ?_,
    fun B _ ψ f => ProjectiveVarieties2.RowData.jacobian_det_map3 G _ ψ f⟩
  have q := ProjectiveVarieties2.RowData.isHomogeneous_sum_pderiv_mul (Fin.cons j κ) (fun l : Fin (c + 1) => (ProjectiveVarieties2.RowData.hom G h fun a => (Fin.cons j κ : Fin (c + 1) → Fin N) (l.succAbove a)).C_mul ((-1) ^ l.1)) i
  rw [← r] at q
  exact q
