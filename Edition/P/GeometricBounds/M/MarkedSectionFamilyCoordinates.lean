/- Reading edition
Uses marked section base change and identity basis changes to describe the coordinate
range of a nonempty section family and find a nonzero scaling coordinate for each member.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.L.LocalModelGrowthDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.StepBounds.LocalModelGrowth2

open Genus2.LocalModelGrowth
open Genus2.LocalModelGrowth Set Cone Genus2
open scoped LaurentSeries

namespace section_coordinates_from_base_change

theorem filtration_map_id {R : Type} [CommRing R] {g : ℕ} (C : SaturatedFiltration R g) :
    C.map (RingHom.id R) = C := by
  cases C with
  | mk order_nonpos_and_gap_encard_eq f =>
    simp only [SaturatedFiltration.map, SaturatedFiltration.mk.injEq, true_and]
    funext j
    ext n
    rfl

theorem map_id2 {R : Type} [CommRing R] {g n : ℕ} (M : PointedFiltration R g n) :
    M.map (RingHom.id R) = M := by
  show (⟨M.toSaturatedFiltration.map (RingHom.id R), fun i => (RingHom.id R) ∘ M.val i⟩ : PointedFiltration R g n) = M
  rw [filtration_map_id]
  rfl

theorem coordinate_map2 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : PointedFiltration R g n)
    (ρ : R →+* R') : (M.map ρ).coordinate9 = ρ ∘ M.coordinate9 := by
  funext p
  cases p <;> rfl

theorem filtration_is_form_map (cells : Genus2.LaurentFiltrations.CellDecomposition) {K R' : Type} [Field K] [CommRing R'] {g : ℕ}
    {S₀ : Finset ℕ} (C : SaturatedFiltration K g) (hC : C.IsForm2 S₀) (ρ : K →+* R') : (C.map ρ).IsForm2 S₀ := by
  have hm := ((cells.order_zero_constant_coeff.hReduce K g C hC.1).2.2.2.2.2.1 R' ρ)
  refine ⟨hm.1, ?_, hm.2.2.1 hC.2.2.1, hC.2.2.2⟩
  intro j w hw
  show ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

theorem is_unit_small_of_char_zero {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem is_form_map_of_is_unit_small (localInputs : IsChartAtlas) (sep_closure : MarkedSectionBaseChange) {K R' : Type} [Field K] [CommRing R']
    {g n : ℕ} {S₀ : Finset ℕ} (hg : 0 < g) (hs : IsUnit (small g : K)) (M : PointedFiltration K g n)
    (hM : M.IsForm2 S₀) (ρ : K →+* R') : (M.map ρ).IsForm2 S₀ :=
  ⟨filtration_is_form_map localInputs.cells M.toSaturatedFiltration hM.1 ρ, (sep_closure g n K R' (Fin 1) ρ M hg hs hM.2).1⟩

theorem equivariant_basis_changes_one_symm (cells : Genus2.LaurentFiltrations.CellDecomposition) {K : Type} [Field K] {g : ℕ} (C D : SaturatedFiltration K g)
    (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (h : C.EquivariantBasisChanges D 1 Φ) : D.EquivariantBasisChanges C 1⁻¹ Φ.symm := by
  refine ⟨(((cells.order_zero_constant_coeff.base2 K).2 1).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  have : ((Φ.symm : K⸨X⸩ →ₐ[K] K⸨X⸩).comp (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩)) = AlgHom.id K K⸨X⸩ :=
    AlgEquiv.symm_comp Φ
  rw [this, Subalgebra.map_id]

theorem equivariant_basis_change_refl {R : Type} [CommRing R] {g : ℕ} (C : SaturatedFiltration R g) : C.EquivariantBasisChanges C 1 AlgEquiv.refl := by
  refine ⟨fun k y hy => ⟨fun m hm => by simpa using hy m hm, by simp⟩, ?_⟩
  rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]

theorem marked_section_zero_refl (localInputs : IsChartAtlas) {K : Type} [Field K] {g n : ℕ} {S₀ : Finset ℕ} (hg : 0 < g)
    (hs : IsUnit (small g : K)) (M : PointedFiltration K g n) (hM : M.IsForm2 S₀) : M.IsGlobalSection M.order_nonpos_and_gap_encard_eq 0 M := by
  have hRefl : (AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (M.subst_computed_inputs (0 : Fin (2 * g) → K)) =
      HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    simp only [AlgEquiv.coe_refl, id, SaturatedFiltration.subst_computed_inputs, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      add_zero]
    exact hM.1.2.2.1.1
  refine ⟨⟨⟨fun _ _ => rfl, hM.1.1, rfl, AlgEquiv.refl, equivariant_basis_change_refl M.toSaturatedFiltration, hRefl⟩, hM.1.2.2.1,
    (localInputs.cells.normalForm K g M.toSaturatedFiltration hg hs hM.1.1 hM.1.2.1).1⟩, hM.2, AlgEquiv.refl,
    ⟨equivariant_basis_change_refl M.toSaturatedFiltration, fun i j => ?_⟩, hRefl⟩
  rw [AlgEquiv.coe_refl, id]
  exact (((localInputs.hPointEval K g M.toSaturatedFiltration hM.1.1).2 (M.val i) (hM.2.2 i)).2.1 j).symm

end section_coordinates_from_base_change

theorem section_coordinates_from_base_change : SectionCoordinatesFromBaseChange := by
  intro localInputs sep_closure g n S₀ Q co cell hg hWeightStep K _ _ r M M' hFormHeight hP hSl
  have hsK : IsUnit (small g : K) := section_coordinates_from_base_change.is_unit_small_of_char_zero g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L' _ ρ z hz
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    have hx : ρ ∘ (M.coordinate9 ∘ co) = (M.map ρ).coordinate9 ∘ co := by
      rw [section_coordinates_from_base_change.coordinate_map2, Function.comp_assoc]
    rw [hx] at hz
    obtain ⟨b, D, hS, hD⟩ := (hWeightStep.forms2 L' (M.map ρ)
      (section_coordinates_from_base_change.is_form_map_of_is_unit_small localInputs sep_closure hg hsK M hFormHeight ρ) z).1 hz
    obtain ⟨a, ha⟩ := hSl.2 L' ρ (cell z.1) b D hS
    subst ha
    obtain ⟨b', hb'⟩ := hSl.1 a
    have hCorner : (M' a).order_nonpos_and_gap_encard_eq = cell z.1 := hS.1.1.2.2.1
    refine ⟨(z.1, (M' a).coordinate9 ∘ co), ?_, ?_⟩
    · refine (hWeightStep.forms2 K M hFormHeight _).2 ⟨b', M' a, ?_, rfl⟩
      show M.IsGlobalSection (cell z.1) b' (M' a)
      rw [← hCorner]
      exact hb'
    · refine Prod.ext rfl ?_
      show z.2 = ρ ∘ ((M' a).coordinate9 ∘ co)
      rw [← hD, section_coordinates_from_base_change.coordinate_map2, Function.comp_assoc]
  · obtain ⟨a, -⟩ := hSl.2 K (RingHom.id K) M.order_nonpos_and_gap_encard_eq 0 M (by
      rw [section_coordinates_from_base_change.map_id2]
      exact section_coordinates_from_base_change.marked_section_zero_refl localInputs hg hsK M hFormHeight)
    exact a.pos
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, D, hS, hD⟩ := (hWeightStep.forms2 K M hFormHeight z).1 hz
      obtain ⟨a, ha⟩ := hSl.2 K (RingHom.id K) (cell z.1) b D
        (by rw [section_coordinates_from_base_change.map_id2]; exact hS)
      exact ⟨a, by rw [← hD, ha, section_coordinates_from_base_change.map_id2]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := hSl.1 a
      have hcell : IsGapSet g (M' a).order_nonpos_and_gap_encard_eq := ⟨hb.1.1.2.1.card, hb.1.1.2.1.range⟩
      obtain ⟨S, hS⟩ : (M' a).order_nonpos_and_gap_encard_eq ∈ Set.range cell := by
        rw [hWeightStep.cells.2.2]
        exact hcell
      refine ⟨(S, (M' a).coordinate9 ∘ co), (hWeightStep.forms2 K M hFormHeight _).2 ⟨b, M' a, ?_, rfl⟩, rfl⟩
      show M.IsGlobalSection (cell S) b (M' a)
      rw [hS]
      exact hb
  · intro a
    by_contra hNonzero
    push Not at hNonzero
    obtain ⟨b, ⟨⟨-, hVc, -, Φ, hPhi, -⟩, hN, -⟩, -, -⟩ := hSl.1 a
    have hne' : ∀ p ∈ Genus2.scalingBox g, (M' a).c p.1 p.2 = 0 := fun p hp =>
      hNonzero (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
    have hErrorA : (M' a).toSaturatedFiltration.errorSubspace :=
      (localInputs.cells.hBoxAux4 K g (M' a).toSaturatedFiltration hg hVc).2.1 hsK.ne_zero hN hne'
    have hErrorM : M.toSaturatedFiltration.errorSubspace := (localInputs.cells.hBoxAux4 K g (M' a).toSaturatedFiltration hg hVc).2.2.1 M.toSaturatedFiltration
      _ _ (section_coordinates_from_base_change.equivariant_basis_changes_one_symm localInputs.cells M.toSaturatedFiltration (M' a).toSaturatedFiltration Φ hPhi) hErrorA
    let ι := algebraMap K (AlgebraicClosure K)
    have hErrorMap : (M.map ι).toSaturatedFiltration.errorSubspace :=
      (localInputs.cells.hBoxAux4 K g M.toSaturatedFiltration hg hFormHeight.1.1).2.2.2 _ ι hErrorM
    have hLift := section_coordinates_from_base_change.is_form_map_of_is_unit_small localInputs sep_closure hg hsK M hFormHeight ι
    have hnot := (localInputs.cells.hBoxAux4 _ g (M.map ι).toSaturatedFiltration hg hLift.1.1).1 hErrorMap
    have hCornerMap : (M.map ι).order_nonpos_and_gap_encard_eq = cell Q.base := by
      rw [hWeightStep.cells.1]
      exact hLift.1.2.2.2
    have hdisc := hWeightStep.discr (AlgebraicClosure K) (M.map ι) Q.base
      (section_coordinates_from_base_change.is_unit_small_of_char_zero g) hLift.2 hLift.1.2.2.1 hCornerMap
    obtain ⟨l, hl⟩ := hP.2
    have hic := (hdisc (AlgebraicClosure K) (RingHom.id _)).1 ⟨l, by
      show MvPolynomial.aeval ((M.map (algebraMap K (AlgebraicClosure K))).coordinate9 ∘ co)
        (Q.δ Q.base l) ≠ 0
      rw [section_coordinates_from_base_change.coordinate_map2, Function.comp_assoc, MvPolynomial.aeval_algebraMap_apply]
      exact (map_ne_zero ι).2 hl⟩
    rw [section_coordinates_from_base_change.map_id2] at hic
    exact hnot hic.1

end ArithmeticCore.MilnorWood2.StepBounds.LocalModelGrowth2
