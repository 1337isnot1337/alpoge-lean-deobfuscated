/- Reading edition
Extends filtrations along scalar extension, proving dimension preservation, compatibility
with discretization, truncation, norms and heights, and transfers finiteness and height
bounds for adapted paths.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

namespace Ext.TransferLemmas2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem card_slotIndex : 0 < Fintype.card h.D := by
  rw [← Module.finrank_eq_card_basis h.b]
  exact Module.finrank_pos

theorem dim_ext (U : h.A.M.Sub Unit) : FiniteRankModel.size2 (h.ext Unit U) = FiniteRankModel.size2 U := by
  have h1 := h.eqMap (h.ext Unit U)
  rw [h.cellMap, FiniteRankModel.dim_prod] at h1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast card_slotIndex h
  exact (mul_left_cancel₀ hd.ne' h1).symm

theorem ext_top2 : h.ext Unit ⊤ = ⊤ := by
  apply h.e_inj Unit
  rw [h.cellMap, map_top]
  simp

theorem ext_inf2 (U V : h.A.M.Sub Unit) : h.ext Unit (U ⊓ V) = h.ext Unit U ⊓ h.ext Unit V := by
  apply h.e_inj Unit
  rw [map_inf (h.e Unit), h.cellMap, h.cellMap, h.cellMap]
  exact (SubmoduleModel.Sub.pi_inf _ _)

def extFiltration (y : h.A.M.F) : h.W.M.F :=
  Filtration2.map2 (h.ext Unit) (fun U => dim_ext h U) (ext_top2 h) y

theorem filtration_eq_of_steps (x : PartitionPath CoordSlot) (hx : x.IsFinitelyAdapted) : h.W.F x = extFiltration h (h.A.F x) :=
  Filtration2.ext (funext fun a => by simp [extFiltration, Filtration2.step_map, h.filtrationStep x a hx])

theorem extendedDerivation_discretize (y : h.A.M.F) {δ θ : ℝ} (hδ : 0 < δ) :
    extFiltration h (y.discretize δ θ hδ) = (extFiltration h y).discretize δ θ hδ :=
  Filtration2.ext (funext fun a => by simp [extFiltration, Filtration2.step_map, Filtration2.step_discretize])

theorem extendedDerivation_truncate (y : h.A.M.F) (a : ℝ≥0) : extFiltration h (y.truncate2 a) = (extFiltration h y).truncate2 a :=
  Filtration2.map_truncate _ _ _ a y

theorem is_finite_basic_ext_filtration {y : h.A.M.F} (hy : h.A.isFiniteBasic y) : h.isFiniteBasic (extFiltration h y) := by
  refine ⟨?_, fun a => ?_⟩
  · have : Set.range (extFiltration h y).step = (h.ext Unit) '' Set.range y.step := by
      ext U; simp [extFiltration, Filtration2.step_map]
    rw [this]; exact hy.1.image _
  · simp only [extFiltration, Filtration2.step_map]
    exact h.generated_ext _ (hy.2 a)

theorem height_extendedDerivation {y : h.A.M.F} (hy : h.A.isFiniteBasic y) : h.negativeDegreeIntegral (extFiltration h y) = h.deg.D y := by
  simp only [Ext.negativeDegreeIntegral, DegreeTheory.D, extFiltration, Filtration2.step_map]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => h.score_ext_eq_degree _ (hy.2 a))

theorem normFromZero_extendedDerivation (y : h.A.M.F) : norm2 (extFiltration h y) = norm2 y := by
  have h0 : extFiltration h 0 = 0 := Filtration2.map_zero3 _ _ _
  unfold norm2
  rw [← h0]
  exact (Filtration2.isometry_map _ _ _ (ext_inf2 h)).dist_eq y 0

end Ext.TransferLemmas2

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

open Ext.TransferLemmas2 in
theorem finiteBasic_iff_and_height_eq_of_adapted (x : PartitionPath CoordSlot) (hx : x.IsFinitelyAdapted) {δ θ : ℝ} (hδ : 0 < δ) (a : ℝ≥0) :
    (h.isFiniteBasic (((h.W.F x).discretize δ θ hδ).truncate2 a) ↔ h.A.isFiniteBasic (((h.A.F x).discretize δ θ hδ).truncate2 a)) ∧
      h.negativeDegreeIntegral (((h.W.F x).discretize δ θ hδ).truncate2 a) = h.deg.D (((h.A.F x).discretize δ θ hδ).truncate2 a) := by
  have hA := (h.additionLawsExistIff.scaledPartitionFamily x δ θ hδ a hx).1
  have hE : ((h.W.F x).discretize δ θ hδ).truncate2 a = extFiltration h.toExt (((h.A.F x).discretize δ θ hδ).truncate2 a) := by
    rw [filtration_eq_of_steps h.toExt x hx, extendedDerivation_truncate, extendedDerivation_discretize]
  rw [hE]
  exact ⟨⟨fun _ => hA, fun _ => is_finite_basic_ext_filtration h.toExt hA⟩, height_extendedDerivation h.toExt hA⟩

open Ext.TransferLemmas2 in
theorem norm_from_zero_filtration_eq (x : PartitionPath CoordSlot) (hx : x.IsFinitelyAdapted) : norm2 (h.W.F x) = norm2 (h.A.F x) := by
  rw [filtration_eq_of_steps h.toExt x hx, normFromZero_extendedDerivation]

theorem exists_discretizeHeightBound : ∃ c : ℝ, ∀ supportedSet ≥ c, h.discretizeHeightBound supportedSet := by
  refine ⟨2000, fun supportedSet hc x δ θ hδ a hx => ?_⟩
  obtain ⟨hiff, hAtDelta⟩ := h.finiteBasic_iff_and_height_eq_of_adapted x hx hδ a
  obtain ⟨hA, hD⟩ := h.additionLawsExistIff.scaledPartitionFamily x δ θ hδ a hx
  refine ⟨hiff.2 hA, ?_⟩
  rw [hAtDelta, h.norm_from_zero_filtration_eq x hx]
  have hn : 0 ≤ norm2 (h.A.F x) + δ := add_nonneg (normOf_nonneg _) hδ.le
  exact hD.trans (mul_le_mul_of_nonneg_right hc hn)

end LocalExpansionData

end ZeroEstimates.Field
