/- Reading edition
Proves that base change preserves standard marked models and their global sections by
showing that coefficient maps commute with Laurent series evaluation.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.L.LocalModelGrowthDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.StepBounds.LocalModelGrowth2

open Genus2.LocalModelGrowth
open Genus2.LocalModelGrowth Set Cone Genus2
open scoped LaurentSeries

namespace MarkedBaseChange

variable {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ}

theorem coeff_map_laurentSeries (ρ : R →+* R') (y : R⸨X⸩) (k : ℤ) : (y.map ρ).coeff k = ρ (y.coeff k) := rfl

theorem subst_map (C : SaturatedFiltration R g) (ρ : R →+* R') {a : ℕ} (b : Fin a → R) :
    (C.map ρ).subst_computed_inputs (ρ ∘ b) = (C.subst_computed_inputs b).map ρ := by
  ext k
  simp [SaturatedFiltration.subst_computed_inputs, SaturatedFiltration.map, map_sum]

theorem map_single_one3 (ρ : R →+* R') (m : ℤ) :
    (HahnSeries.single m (1 : R)).map ρ = HahnSeries.single m (1 : R') := by
  ext k
  rw [coeff_map_laurentSeries, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem is_standard_map (pl : PointEvaluationProperties2) (cells : Genus2.LaurentFiltrations.CellDecomposition) {M : PointedFiltration R g n} (hM : M.IsStandard)
    (ρ : R →+* R') : (M.map ρ).IsStandard :=
  ⟨((cells.order_zero_constant_coeff.hReduce R g M.toSaturatedFiltration hM.1).2.2.2.2.2.1 R' ρ).1,
    fun i => (((pl R g M.toSaturatedFiltration hM.1).2 _ (hM.2 i)).2.2.2.2.1 R' ρ).1⟩

theorem global_section_map (pl : PointEvaluationProperties2) (cells : Genus2.LaurentFiltrations.CellDecomposition) {M D : PointedFiltration R g n}
    (hM : M.IsStandard) {S : Finset ℕ} {b : Fin (2 * g) → R} (h : M.IsGlobalSection S b D) (ρ : R →+* R') :
    (M.map ρ).IsGlobalSection S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨⟨⟨hb, -, hS, -⟩, hN, hNAux⟩, hD, Φ, ⟨hI, hPhiSpec⟩, hΦ⟩ := h
  obtain ⟨Φ', hPhiMem, hPhiEq⟩ := ((cells.order_zero_constant_coeff.base2 R).2 1).2 Φ hI.1 |>.2.2.1 R' ρ
  have hMReduce := (cells.order_zero_constant_coeff.hReduce R g M.toSaturatedFiltration hM.1).2.2.2.2.2.1 R' ρ |>.2.2.2.2
    D.toSaturatedFiltration 1 Φ Φ' hD.1 hI hPhiMem hPhiEq
  have hDReduce := (cells.order_zero_constant_coeff.hReduce R g D.toSaturatedFiltration hD.1).2.2.2.2.2.1 R' ρ
  rw [map_one] at hMReduce
  have hPhiSingle : Φ' ((M.map ρ).subst_computed_inputs (ρ ∘ b)) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    show Φ' ((M.toSaturatedFiltration.map ρ).subst_computed_inputs (ρ ∘ b)) = _
    rw [subst_map, hPhiEq, hΦ, map_single_one3]
  refine ⟨⟨⟨fun h hh => ?_, hDReduce.1, hS, Φ', hMReduce, hPhiSingle⟩, hDReduce.2.2.1 hN, ?_⟩,
    is_standard_map pl cells hD ρ, Φ', ⟨hMReduce, fun i j => ?_⟩, hPhiSingle⟩
  · show ρ (b h) = 0
    rw [hb h hh, map_zero]
  · show IsUnit (D.toSaturatedFiltration.map ρ).base_scale_input
    rw [hDReduce.2.1]
    exact hNAux.map ρ
  · show ρ (M.val i j) = nonpositiveCoeffPairing (ρ ∘ D.val i) (Φ' ((M.f j).map ρ))
    rw [hPhiEq, hPhiSpec i j]
    exact ((((pl R g D.toSaturatedFiltration hD.1).2 _ (hD.2 i)).2.2.2.2.1 R' ρ).2 (Φ (M.f j))).symm

end MarkedBaseChange

theorem MarkedBaseChange : MarkedBaseChangeFromInputs := by
  intro cellData g n R R' ι _ _ ρ M _ _ hM
  refine ⟨MarkedBaseChange.is_standard_map cellData.hPointEval cellData.cells hM ρ,
    fun S b D h => MarkedBaseChange.global_section_map cellData.hPointEval cellData.cells hM h ρ,
    fun M' hMNew => ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩⟩
  · obtain ⟨b, hb⟩ := hMNew.1 a
    exact ⟨ρ ∘ b, MarkedBaseChange.global_section_map cellData.hPointEval cellData.cells hM hb ρ⟩
  · obtain ⟨a, rfl⟩ := hMNew.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, rfl⟩

end ArithmeticCore.MilnorWood2.StepBounds.LocalModelGrowth2
