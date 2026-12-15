/- Reading edition
Uses filtration coordinate-restriction base change and symmetry of equivariant basis
changes to prove the cell forms matching and scaling-box nonvanishing step from complete
section families.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.L.LocalModelGrowthWiring

noncomputable section

namespace ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth

open LaurentFiltrations (CellDecomposition)
open RootMonodromy (monicPolynomialRootFacts puiseuxRootParametrization)
open LaurentFiltrations (CellDecomposition)
open RootMonodromy (monicPolynomialRootFacts puiseuxRootParametrization)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace section_family_forms_step

theorem map_id2 {R : Type} [CommRing R] {g : ℕ} (C : SaturatedFiltration R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk order_nonpos_and_gap_encard_eq f =>
    simp only [SaturatedFiltration.map, SaturatedFiltration.mk.injEq, true_and]
    funext j
    ext n
    rfl

theorem coordinates_map {R R' : Type} [CommRing R] [CommRing R'] {g N : ℕ} (C : SaturatedFiltration R g)
    (ρ : R →+* R') (co : Fin N → ℕ × ℤ) : (C.map ρ).coordValue3 co = ρ ∘ C.coordValue3 co :=
  rfl

theorem is_form_map3 (cells : CellDecomposition) {K R' : Type} [Field K] [CommRing R'] {g : ℕ} {S₀ : Finset ℕ}
    (C : SaturatedFiltration K g) (hC : C.IsForm2 S₀) (ρ : K →+* R') : (C.map ρ).IsForm2 S₀ := by
  have hm := ((cells.order_zero_constant_coeff.hReduce K g C hC.1).2.2.2.2.2.1 R' ρ)
  refine ⟨hm.1, ?_, hm.2.2.1 hC.2.2.1, hC.2.2.2⟩
  intro j w hw
  show ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

theorem is_unit_small2 {K : Type} [Field K] [CharZero K] (g : ℕ) : IsUnit (small g : K) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem equivariant_basis_changes_one_symm2 (cells : CellDecomposition) {K : Type} [Field K] {g : ℕ} (C D : SaturatedFiltration K g)
    (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (h : C.EquivariantBasisChanges D 1 Φ) : D.EquivariantBasisChanges C 1⁻¹ Φ.symm := by
  refine ⟨(((cells.order_zero_constant_coeff.base2 K).2 1).2 Φ h.1).1, ?_⟩
  rw [← h.2, Subalgebra.map_map]
  have : ((Φ.symm : K⸨X⸩ →ₐ[K] K⸨X⸩).comp (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩)) = AlgHom.id K K⸨X⸩ :=
    AlgEquiv.symm_comp Φ
  rw [this, Subalgebra.map_id]

end section_family_forms_step

theorem section_family_forms_step : SectionFamilyFormsStep := by
  intro cells cellData3 g S₀ Q co cell hg hWeightStep K _ _ r C C' hFormHeight hP hCellProp
  have hsK : IsUnit (small g : K) := section_family_forms_step.is_unit_small2 g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L' _ ρ z hz
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    rw [← section_family_forms_step.coordinates_map] at hz
    obtain ⟨b, D, hS, hD⟩ :=
      (hWeightStep.forms2 L' (C.map ρ) (section_family_forms_step.is_form_map3 cells C hFormHeight ρ) z).1 hz
    obtain ⟨a, ha⟩ := hCellProp.2 L' ρ (cell z.1) b D hS
    obtain ⟨b', hb'⟩ := hCellProp.1 a
    have hBaseEq : (C' a).order_nonpos_and_gap_encard_eq = cell z.1 := by
      rw [← hS.1.2.2.1, ha]
      rfl
    refine ⟨(z.1, (C' a).coordValue3 co), ?_, ?_⟩
    · refine (hWeightStep.forms2 K C hFormHeight _).2 ⟨b', C' a, ?_, rfl⟩
      show C.IsGlobalSection (cell z.1) b' (C' a)
      rw [← hBaseEq]
      exact hb'
    · refine Prod.ext rfl ?_
      show z.2 = ρ ∘ (C' a).coordValue3 co
      rw [← hD, ha]
      rfl
  · obtain ⟨b, D, hD, -⟩ := (cells.normalForm K g C hg hsK hFormHeight.1 hFormHeight.2.1).2.1
    obtain ⟨a, -⟩ := hCellProp.2 K (RingHom.id K) C.order_nonpos_and_gap_encard_eq b D (by rw [section_family_forms_step.map_id2]; exact hD)
    exact a.pos
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨b, D, hS, hD⟩ := (hWeightStep.forms2 K C hFormHeight z).1 hz
      obtain ⟨a, ha⟩ := hCellProp.2 K (RingHom.id K) (cell z.1) b D (by rw [section_family_forms_step.map_id2]; exact hS)
      exact ⟨a, by rw [← hD, ha, section_family_forms_step.map_id2]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := hCellProp.1 a
      have hcell : IsGapSet g (C' a).order_nonpos_and_gap_encard_eq := ⟨hb.1.2.1.card, hb.1.2.1.range⟩
      obtain ⟨S, hS⟩ : (C' a).order_nonpos_and_gap_encard_eq ∈ Set.range cell := by
        rw [hWeightStep.cells.2.2]
        exact hcell
      refine ⟨(S, (C' a).coordValue3 co), (hWeightStep.forms2 K C hFormHeight _).2 ⟨b, C' a, ?_, rfl⟩, rfl⟩
      show C.IsGlobalSection (cell S) b (C' a)
      rw [hS]
      exact hb
  · intro a
    by_contra hNonzero
    push Not at hNonzero
    obtain ⟨b, hSt, hN, -⟩ := hCellProp.1 a
    obtain ⟨-, hV', -, Φ, hPhi, -⟩ := hSt
    have hErrSub : (C' a).errorSubspace := (cells.hBoxAux4 K g (C' a) hg hV').2.1 hsK.ne_zero hN hNonzero
    have hCErrSub : C.errorSubspace := (cells.hBoxAux4 K g (C' a) hg hV').2.2.1 C _ _
      (section_family_forms_step.equivariant_basis_changes_one_symm2 cells C (C' a) Φ hPhi) hErrSub
    let ι := algebraMap K (AlgebraicClosure K)
    have hMapErrSub : (C.map ι).errorSubspace := (cells.hBoxAux4 K g C hg hFormHeight.1).2.2.2 _ ι hCErrSub
    have hMapProp := section_family_forms_step.is_form_map3 cells C hFormHeight ι
    have hnot := (cells.hBoxAux4 _ g (C.map ι) hg hMapProp.1).1 hMapErrSub
    have hMapBase : (C.map ι).order_nonpos_and_gap_encard_eq = cell Q.base := by
      rw [hWeightStep.cells.1]
      exact hMapProp.2.2.2
    have hdisc := hWeightStep.discr (AlgebraicClosure K) (C.map ι) Q.base
      (section_family_forms_step.is_unit_small2 g) hMapProp.1 hMapProp.2.2.1 hMapBase
    obtain ⟨l, hl⟩ := hP.2
    have hic := (hdisc (AlgebraicClosure K) (RingHom.id _)).1 ⟨l, by
      show MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ C.coordValue3 co) (Q.δ Q.base l) ≠ 0
      rw [MvPolynomial.aeval_algebraMap_apply]
      exact (map_ne_zero ι).2 hl⟩
    rw [section_family_forms_step.map_id2] at hic
    exact hnot hic

end ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth
