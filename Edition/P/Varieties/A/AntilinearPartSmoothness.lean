/- Reading edition
Proves smoothness of the antilinear part map and of the associated operator actions, and
shows that these actions depend only on the antilinear part of their argument.
-/

import P.Varieties.F.FormModelAxiomsAndEstimates

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
namespace ProjectiveVarieties2.OperatorModel.Smooth3
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V)
theorem contDiff_antilinearPart : ContDiff ℝ ∞ (complexLinearPart3 : (E n →L[ℝ] E n) → _) :=
  (contDiff_id.add (contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const))).const_smul (1 / 2 : ℝ)
theorem term (ζ : E n →L[ℝ] ℂ) (a : V →L[ℂ] V) : ContDiff ℝ ∞ fun X : E n →L[ℝ] E n => G.e (ζ ∘L complexLinearPart3 X) * a :=
  ((G.e.contDiff.mul (contDiff_const (c := a))).restrict_scalars ℝ).comp (contDiff_const.clm_comp contDiff_antilinearPart)
theorem contDiff_antilinearAction : ContDiff ℝ ∞ G.endoAction := ContDiff.sum fun _ _ => term G _ _
theorem contDiff_beltramiBarAction : ContDiff ℝ ∞ G.beltramiBarAction := (ContDiff.sum fun _ _ => term G _ _).neg
theorem contDiff_linearContraction : ContDiff ℝ ∞ G.conjLinearPart :=
  (G.i.contDiff.sub ((G.i.contDiff.comp (contDiff_id.const_smul Complex.I)).const_smul Complex.I)).const_smul (1 / 2 : ℂ)
theorem fderiv_regular_of_contDiffAt {W : E n → E n} {y : E n} (h : ContDiffAt ℝ ∞ W y) : ContDiffAt ℝ ∞ (fderiv ℝ W) y := h.fderiv_right (by simp)
theorem actions_congr_of_antilinearPart_eq {X Y : E n →L[ℝ] E n} (h : complexLinearPart3 X = complexLinearPart3 Y) : G.endoAction X = G.endoAction Y ∧ G.beltramiBarAction X = G.beltramiBarAction Y := by
  unfold FormFiberModel.endoAction FormFiberModel.beltramiBarAction
  rw [h]
  exact ⟨rfl, rfl⟩
theorem reduce_congr_of_eventuallyEq {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.zerothOrderOp f y = G.zerothOrderOp f' y := by
  unfold FormFiberModel.zerothOrderOp antiholomorphicPartial
  rw [h.fderiv_eq]
end ProjectiveVarieties2.OperatorModel.Smooth3
