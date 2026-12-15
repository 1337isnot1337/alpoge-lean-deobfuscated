/- Reading edition
Defines the action of Galois automorphisms on filtration points and proves it fixes the
top, is isometric, preserves first moment and zero, is a group action, and commutes with
renamings.
-/

module
public import P.AuxiliaryBounds.G.GaloisAutomorphismMatrices

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem galoisAction_top (σ : L ≃ₐ[ℚ] L) : h.galoisAct3 σ Unit ⊤ = ⊤ := by
  refine le_antisymm le_top ?_
  calc (⊤ : h.W.M.Sub Unit) = h.galoisAct3 (σ * σ⁻¹) Unit ⊤ := by rw [mul_inv_cancel, h.galoisTransport_one]
    _ = h.galoisAct3 σ Unit (h.galoisAct3 σ⁻¹ Unit ⊤) := h.galoisTransport_mul _ _ _
    _ ≤ h.galoisAct3 σ Unit ⊤ := h.galoisTransport_mono σ le_top

def galoisAction4 (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) : h.W.M.F :=
  Filtration2.map2 ⟨h.galoisAct3 σ Unit, fun _ _ hS => h.galoisTransport_mono σ hS⟩ (fun S => h.dim_galoisTransport σ S) (h.galoisAction_top σ) y

theorem galoisAct_step (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) (a : ℝ) : (h.galoisAction4 σ y).step a = h.galoisAct3 σ Unit (y.step a) :=
  Filtration2.step_map _ _ _ y a

theorem galoisAct_dist (σ : L ≃ₐ[ℚ] L) (y z : h.W.M.F) : dist (h.galoisAction4 σ y) (h.galoisAction4 σ z) = dist y z :=
  (Filtration2.isometry_map (L := h.W.M.Sub Unit) ⟨h.galoisAct3 σ Unit, fun _ _ hS => h.galoisTransport_mono σ hS⟩
    (fun S => h.dim_galoisTransport σ S) (h.galoisAction_top σ) (fun a b => h.galoisTransport_inf σ a b)).dist_eq y z

theorem galoisAct_firstMoment_zero (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) : (h.galoisAction4 σ y).mean2 = y.mean2 ∧ h.galoisAction4 σ 0 = 0 := by
  refine ⟨?_, Filtration2.map_zero3 _ _ _⟩
  have hip := Filtration2.inner_map (L := h.W.M.Sub Unit) ⟨h.galoisAct3 σ Unit, fun _ _ hS => h.galoisTransport_mono σ hS⟩
    (fun S => h.dim_galoisTransport σ S) (h.galoisAction_top σ) (fun a b => h.galoisTransport_inf σ a b) (Filtration2.indicator2 ⊤) y
  rw [Filtration2.map_indicator] at hip
  have ht : ((⟨h.galoisAct3 σ Unit, fun _ _ hS => h.galoisTransport_mono σ hS⟩ : h.W.M.Sub Unit →o h.W.M.Sub Unit) ⊤) = ⊤ :=
    h.galoisAction_top σ
  rw [ht] at hip
  rw [← Filtration2.inner_indicator_top, ← Filtration2.inner_indicator_top]
  exact hip

theorem galoisAct_mul_one (σ τ : L ≃ₐ[ℚ] L) (y : h.W.M.F) :
    h.galoisAction4 (σ * τ) y = h.galoisAction4 σ (h.galoisAction4 τ y) ∧ h.galoisAction4 1 y = y := by
  refine ⟨Filtration2.ext ?_, Filtration2.ext ?_⟩ <;> funext a
  · rw [h.galoisAct_step, h.galoisAct_step, h.galoisAct_step, h.galoisTransport_mul]
  · rw [h.galoisAct_step, h.galoisTransport_one]

theorem galoisAct_comm_renaming (σ : L ≃ₐ[ℚ] L) (g : finiteRenamingGroup CoordSlot) (y : h.W.M.F) : h.galoisAction4 σ (g • y) = g • h.galoisAction4 σ y := by
  refine Filtration2.ext ?_
  funext a
  rw [EquivariantModel.smul_eq_actOn, EquivariantModel.smul_eq_actOn, h.galoisAct_step, EquivariantModel.actOn_step, EquivariantModel.actOn_step,
    h.galoisAct_step, h.galoisTransport_comm_act]

end Ext

end ZeroEstimates.Field
