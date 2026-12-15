/- Reading edition
Extends a family of filtration representatives by marked evaluation sequences and proves
that the resulting family condition persists under field extension.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2.MarkedFamilies
open Genus2
open HahnSeries (single)

theorem map_map4 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g n : ℕ} (M : PointedFiltration R g n)
    (ρ : R →+* R') (ρ' : R' →+* R'') : (M.map ρ).map ρ' = M.map (ρ'.comp ρ) := by
  rfl

theorem exists_markings_for_filtration_family (field_arithmetic_inputs : StepBoundInputs) (pointEval2 : PointEvaluationProperties2)
    {R ι : Type} [CommRing R] {g n : ℕ} (M : PointedFiltration R g n) (C' : ι → SaturatedFiltration R g) (hg : 0 < g)
    (hUnit25 : IsUnit (small g : R)) (hM : M.IsStandard) (hCompat76 : M.toSaturatedFiltration.IsCompleteSectionFamily C') :
    ∃ p : ι → Fin n → ℕ → R, M.IsCompleteSectionFamily fun a => ⟨C' a, p a⟩ := by
  have hS := field_arithmetic_inputs.cells.order_zero_constant_coeff
  have key : ∀ a, ∃ (b : Fin (2 * g) → R) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), M.toSaturatedFiltration.IsGlobalSection (C' a).order_nonpos_and_gap_encard_eq b (C' a) ∧
      M.toSaturatedFiltration.EquivariantBasisChanges (C' a) 1 Φ ∧ Φ (M.subst_computed_inputs b) = single (-(2 * g : ℕ) : ℤ) 1 := by
    intro a
    obtain ⟨b, hb⟩ := hCompat76.1 a
    obtain ⟨Φ, hΦ, hPhiSpec⟩ := hb.1.2.2.2
    exact ⟨b, Φ, hb, hΦ, hPhiSpec⟩
  choose b Φ hCSpec17 hiso hPhiSpec using key
  have hRowPoints : ∀ a (i : Fin n), ∃ q : ℕ → R, IsPoint2 (C' a) q ∧ ∀ j, M.val i j = nonpositiveCoeffPairing q (Φ a (M.f j)) := by
    intro a i
    obtain ⟨q, hq, -⟩ := ((pointEval2 R g M.toSaturatedFiltration hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 (C' a) 1 (Φ a)
      (hCSpec17 a).1.2.1 (hiso a) |>.1
    exact ⟨q, hq⟩
  choose q hq hqv using hRowPoints
  refine ⟨q, fun a => ⟨b a, hCSpec17 a, ⟨(hCSpec17 a).1.2.1, fun i => hq a i⟩, Φ a, ⟨hiso a, fun i j => hqv a i j⟩, hPhiSpec a⟩,
    fun L _ ρ S b' D hD => ?_⟩
  obtain ⟨a, hScaling⟩ := hCompat76.2 L ρ S b' D.toSaturatedFiltration hD.1
  refine ⟨a, ?_⟩
  have hva : (C' a).IsStandard := (hCSpec17 a).1.2.1
  have hML := (hS.hReduce R g M.toSaturatedFiltration hM.1).2.2.2.2.2.1 L ρ
  have hReduceMap := (hS.hReduce R g (C' a) hva).2.2.2.2.2.1 L ρ
  obtain ⟨Φ', hPhiPrime, hcomm⟩ := (((hS.base2 R).2 1).2 (Φ a) (hiso a).1).2.2.1 L ρ
  have hEquivBasis : (M.toSaturatedFiltration.map ρ).EquivariantBasisChanges ((C' a).map ρ) (Units.map (ρ : R →* L) 1) Φ' :=
    hML.2.2.2.2 (C' a) 1 (Φ a) Φ' hva (hiso a) hPhiPrime hcomm
  rw [map_one] at hEquivBasis
  obtain ⟨Φ₁, hΦ₁, -⟩ := hD.2.2
  have hSmallNeZero : (small g : L) ≠ 0 := by
    have := (hUnit25.map ρ).ne_zero
    simpa using this
  have hPhiEq : Φ₁ = Φ' := by
    have h1 : (M.toSaturatedFiltration.map ρ).EquivariantBasisChanges ((C' a).map ρ) 1 Φ₁ := by
      rw [← hScaling]
      exact hΦ₁.1
    exact (field_arithmetic_inputs.cells.hNormalFormData L g (M.toSaturatedFiltration.map ρ) 1 hML.1).1 _ _ _ hg hSmallNeZero h1 hEquivBasis
  have hDval : ∀ i, D.val i = ρ ∘ q a i := by
    intro i
    have hP := (pointEval2 R g M.toSaturatedFiltration hM.1).2 (M.val i) (hM.2 i)
    have hPL := (pointEval2 L g (M.toSaturatedFiltration.map ρ) hML.1).2 (ρ ∘ M.val i) (hP.2.2.2.2.1 L ρ).1
    have huniq := (hPL.2.2.2.2.2 ((C' a).map ρ) 1 Φ' hReduceMap.1 hEquivBasis).1
    have hQ := (pointEval2 R g (C' a) hva).2 (q a i) (hq a i)
    refine huniq.unique ⟨?_, fun j => ?_⟩ ⟨(hQ.2.2.2.2.1 L ρ).1, fun j => ?_⟩
    · rw [← hScaling]
      exact hD.2.1.2 i
    · rw [← hPhiEq]
      exact hΦ₁.2 i j
    · change ρ (M.val i j) = _
      rw [hqv a i j, ← (hQ.2.2.2.2.1 L ρ).2, ← hcomm]
      rfl
  cases D with
  | mk C v =>
    change C = (C' a).map ρ at hScaling
    subst hScaling
    change (⟨(C' a).map ρ, v⟩ : PointedFiltration L g n) = ⟨(C' a).map ρ, fun i => ρ ∘ q a i⟩
    congr 1
    funext i
    exact hDval i

theorem marked_family_map_of_field_hom (hStructure4 : MarkedBasisChangeProperties) {K K' ι : Type} [Field K] [Field K'] (ρ : K →+* K')
    {g n : ℕ} (hg : 0 < g) {M : PointedFiltration K g n} {M' : ι → PointedFiltration K g n} (hM : M.IsStandard)
    (h : M.IsCompleteSectionFamily M') : (M.map ρ).IsCompleteSectionFamily (fun a => (M' a).map ρ) := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := h.1 a
    exact ⟨ρ ∘ b, ((hStructure4 K g n M hg hM).2.2.2.2.2.2 K' ρ).2.1 _ _ _ hb⟩
  · rw [map_map4] at hD
    obtain ⟨a, ha⟩ := h.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, by rw [ha, map_map4]⟩

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2.MarkedFamilies
