/- Reading edition
Proves functoriality of filtrations under ring maps, composition and inversion of basis
changes, and transfer of forms, scaled coordinates and splitting under scaling, deducing
global good reduction from local models.
-/

import P.GeometricBounds.A.AuxiliaryReductionStatements

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace ArithmeticCore.MilnorWood2.Genus2.Scheme2
open Cone LaurentFiltrations

variable {g : ℕ}

private theorem map_c2 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (C : SaturatedFiltration R g) (j : ℕ)
    (w : ℤ) : (C.map ρ).c j w = ρ (C.c j w) := rfl

private theorem map_map10 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (ρ' : R' →+* R'') (C : SaturatedFiltration R g) : (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

private theorem detects_one_map {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {C : SaturatedFiltration R g}
    (h : C.DetectsGeometricGoodReduction fun _ : Unit => (1 : R)) : (C.map ρ).DetectsGeometricGoodReduction fun _ : Unit => (1 : R') := by
  intro L _ _ ρ₀
  rw [map_map10]
  simpa using h L (ρ₀.comp ρ)

private theorem equivariant_basis_changes_trans6 (hCells3 : ScaledAutoGroupoidProperties) {R : Type} [CommRing R] {C C' C'' : SaturatedFiltration R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.EquivariantBasisChanges C' μ Φ) (h' : C'.EquivariantBasisChanges C'' ν Ψ) : C.EquivariantBasisChanges C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((hCells3 R).2 μ).2 Φ h.1).2.1 ν Ψ h'.1, ?_⟩
  rw [← h'.2, ← h.2, Subalgebra.map_map]
  rfl

private theorem equivariant_basis_changes_symm3 (hCells3 : ScaledAutoGroupoidProperties) {R : Type} [CommRing R] {C C' : SaturatedFiltration R g} {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.EquivariantBasisChanges C' μ Φ) : C'.EquivariantBasisChanges C μ⁻¹ Φ.symm := by
  refine ⟨(((hCells3 R).2 μ).2 Φ h.1).1, ?_⟩
  have e : ((Φ.symm : R⸨X⸩ →ₐ[R] R⸨X⸩).comp (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩)) = AlgHom.id R _ := by
    ext y; simp
  rw [← h.2, Subalgebra.map_map, e, Subalgebra.map_id]

private theorem basis_change_refl_of_ring_eq2 (hCells3 : ScaledAutoGroupoidProperties) {R : Type} [CommRing R] {C C' : SaturatedFiltration R g}
    (h : C.ring = C'.ring) : C.EquivariantBasisChanges C' 1 AlgEquiv.refl :=
  ⟨(hCells3 R).1, by rw [← h, AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private theorem exists_equivariant_basis_changes_map2 (hb : BasisReduction) (hCells3 : ScaledAutoGroupoidProperties) {R R' : Type} [CommRing R] [CommRing R']
    (ρ : R →+* R') {C C' : SaturatedFiltration R g} (hC : C.IsStandard) (hC' : C'.IsStandard) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C.EquivariantBasisChanges C' μ Φ) : ∃ Φ', (C.map ρ).EquivariantBasisChanges (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  obtain ⟨Φ', h1, h2⟩ := (((hCells3 R).2 μ).2 Φ h.1).2.2.1 R' ρ
  exact ⟨Φ', ((hb R g C hC).2.2.2.2.2.1 R' ρ).2.2.2.2 C' μ Φ Φ' hC' h h1 h2⟩

private def mapSeriesAddHom {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') : R⸨X⸩ →+ R'⸨X⸩ where
  toFun y := y.map ρ
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

private theorem ring_le_of_map_ring_le (hb : BasisReduction) {R K : Type} [CommRing R] [CommRing K] (α : R →+* K)
    (hα : Function.Injective α) {A B : SaturatedFiltration R g} (hA : A.IsStandard) (hB : B.IsStandard)
    (h : (A.map α).ring ≤ (B.map α).ring) : A.ring ≤ B.ring := by
  rw [SaturatedFiltration.ring, Algebra.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  have hmem : (A.f j).map α ∈ (B.map α).ring :=
    h (((hb R g A hA).2.2.2.2.2.1 K α).2.2.2.1 _ (Algebra.subset_adjoin ⟨j, rfl⟩))
  have hStd := ((hb R g B hB).2.2.2.2.2.1 K α).1
  have e1 := ((hb K g (B.map α) hStd).1 _).1 hmem
  have hinj : Function.Injective (mapSeriesAddHom α) := by
    intro a b hab
    ext n
    exact hα (congrArg (fun y : K⸨X⸩ => y.coeff n) hab)
  refine ((hb R g B hB).1 _).2 (hinj ?_)
  rw [AddMonoidHom.map_finsum_of_injective _ hinj]
  refine e1.trans (finsum_congr fun l => ?_)
  ext n
  simp [mapSeriesAddHom, SaturatedFiltration.map]

private theorem map_aeval7 {A B ι : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : ι → A)
    (p : MvPolynomial ι ℤ) : f (MvPolynomial.aeval y p) = MvPolynomial.aeval (f ∘ y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem exists_matched_generated_of_complete_dvr (cells : CellDecomposition) {O' K' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [IsAdicComplete (maximalIdeal O') O'] [Field K'] [Algebra O' K']
    [IsFractionRing O' K'] (hg : 0 < g) (hSmallUnit6 : IsUnit (small g : O')) {D : SaturatedFiltration O' g} (hD : D.IsStandard) :
    ∃ (D' : SaturatedFiltration O' g) (Φ : O'⸨X⸩ ≃ₐ[O'] O'⸨X⸩), D'.IsStandard ∧ D'.MatchedGenerated ∧ IsUnit D'.base_scale_input ∧ D.EquivariantBasisChanges D' 1 Φ := by
  have hb := cells.order_zero_constant_coeff.hReduce
  have hCells3 := cells.order_zero_constant_coeff.base2
  set α := algebraMap O' K'
  have hα : Function.Injective α := IsFractionRing.injective O' K'
  have hMapStd := ((hb O' g D hD).2.2.2.2.2.1 K' α).1
  obtain ⟨D₁, hDBound, hMulEq, hExact⟩ := cells.model O' K' g (D.map α) hg hMapStd
    (fun j hj => ⟨(D.map α).f j, Algebra.subset_adjoin ⟨j, rfl⟩, (hb K' g _ hMapStd).2.1 j hj.1,
      fun n => RingHom.mem_range.2 ⟨_, rfl⟩⟩)
    (fun h _ => ⟨1, one_ne_zero, fun n => by rw [one_smul]; exact RingHom.mem_range.2 ⟨_, rfl⟩⟩)
  have hMapStandardAux := ((hb O' g D₁ hDBound).2.2.2.2.2.1 K' α).1
  have heq : D.ring = D₁.ring := le_antisymm (ring_le_of_map_ring_le hb α hα hD hDBound hMulEq.ge)
    (ring_le_of_map_ring_le hb α hα hDBound hD hMulEq.le)
  obtain ⟨b, D', hSpec83⟩ := cells.normal_form_step O' g D₁ hg hSmallUnit6 hDBound hExact
  obtain ⟨⟨-, hD', -, Φ, hΦ, -⟩, hn, hj⟩ := hSpec83
  have h := equivariant_basis_changes_trans6 hCells3 (basis_change_refl_of_ring_eq2 hCells3 heq) hΦ
  rw [one_mul] at h
  exact ⟨D', _, hD', hn, hj, h⟩

private theorem restrict_coordinates_of_scale {L : Type} [Field L] {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hQ : MarkedSystemPresentation g S₀ Q co cell) {C C' : SaturatedFiltration L g} {μ : Lˣ} (hs : C.IsWeightedScaling μ C') :
    C'.coordValue3 co = Q.scale_transfer_props (μ : L) (C.coordValue3 co) := by
  funext p
  simp only [SaturatedFiltration.coordValue3, System.scale_transfer_props]
  rw [hs.2, hQ.box.2.1 p, Units.val_zpow_eq_zpow_val]

private theorem scale_constraints_map {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {C C' : SaturatedFiltration R g} {μ : Rˣ}
    (hs : C.IsWeightedScaling μ C') : (C.map ρ).IsWeightedScaling (Units.map (ρ : R →* R') μ) (C'.map ρ) := by
  refine ⟨hs.1, fun j w => ?_⟩
  rw [map_c2, map_c2, hs.2, map_mul, ← map_zpow, Units.coe_map]
  rfl

private theorem scale_constraints_symm {R : Type} [CommRing R] {C C' : SaturatedFiltration R g} {μ : Rˣ} (hs : C.IsWeightedScaling μ C') :
    C'.IsWeightedScaling μ⁻¹ C := by
  refine ⟨hs.1.symm, fun j w => ?_⟩
  rw [hs.2, ← mul_assoc, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one, one_mul]

private theorem is_form_map4 (hb : BasisReduction) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    {C : SaturatedFiltration R g} {S₀ : Finset ℕ} (h : C.IsForm2 S₀) : (C.map ρ).IsForm2 S₀ :=
  ⟨((hb R g C h.1).2.2.2.2.2.1 R' ρ).1, fun j w hw => by rw [map_c2, h.2.1 j w hw, map_zero],
    ((hb R g C h.1).2.2.2.2.2.1 R' ρ).2.2.1 h.2.2.1, h.2.2.2⟩

private theorem scale_mem_forms (hb : BasisReduction) (hScaled8 : ScaleStepCompatibility) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ} (hQ : MarkedSystemPresentation g S₀ Q co cell) {L : Type} [Field L]
    [CharZero L] {C C' : SaturatedFiltration L g} (hC : C.IsForm2 S₀) (hC' : C'.IsForm2 S₀) {μ : Lˣ} (hs : C.IsWeightedScaling μ C')
    {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.forms2 (C.coordValue3 co)) :
    (z.1, Q.scale_transfer_props (μ : L) z.2) ∈ Q.forms2 (C'.coordValue3 co) := by
  obtain ⟨b, D, hSpec83, hDz⟩ := (hQ.forms2 L C hC z).1 hz
  obtain ⟨D', -, -, hDs, -⟩ := (hb L g D hSpec83.1.2.1).2.2.2.2.1 μ
  obtain ⟨b', hb'⟩ := (hScaled8 L g C D hg hC.1).1 μ C' D' (cell z.1) b hs hDs hSpec83
  refine (hQ.forms2 L C' hC' _).2 ⟨b', D', hb', ?_⟩
  rw [← hDz]
  exact restrict_coordinates_of_scale hQ hDs

private theorem is_split_along_of_scale_constraints (hb : BasisReduction) (hScaled8 : ScaleStepCompatibility) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ} (hQ : MarkedSystemPresentation g S₀ Q co cell) {E : Type} [Field E]
    [CharZero E] {C C' : SaturatedFiltration E g} (hC : C.IsForm2 S₀) (hC' : C'.IsForm2 S₀) {μ : Eˣ} (hs : C.IsWeightedScaling μ C')
    (h : Q.IsSplitAlong (C.coordValue3 co)) : Q.IsSplitAlong (C'.coordValue3 co) := by
  intro L' _ ρ z hz
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  have h1 := scale_mem_forms hb hScaled8 hg hQ (is_form_map4 hb ρ hC') (is_form_map4 hb ρ hC)
    (scale_constraints_symm (scale_constraints_map ρ hs)) (z := z) hz
  obtain ⟨z', hz', hEq78⟩ := h L' ρ _ h1
  refine ⟨(z'.1, Q.scale_transfer_props (μ : E) z'.2), scale_mem_forms hb hScaled8 hg hQ hC hC' hs hz', ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj hEq78
  refine Prod.ext e1 (funext fun p => ?_)
  have hCoordEq := congrFun e2 p
  simp only [System.scale_transfer_props, Function.comp_apply, map_mul, map_zpow₀] at hCoordEq ⊢
  rw [← hCoordEq]
  simp only [Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, inv_zpow]
  rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ ((map_ne_zero ρ).2 μ.ne_zero)), one_mul]

theorem system_good_reduction_of_local_models : LocalModelGoodReductionStep := by
  intro sums cells hScaled8 _ hUnramified g S₀ Q co cell hg hQ F _ _ C S hC hGood E _ _ _ _ hsplit v hv hW
  have hb := cells.order_zero_constant_coeff.hReduce
  have hCells3 := cells.order_zero_constant_coeff.base2
  have hvu : v ∈ ArithmeticModel.four_point_height_bound E (Set.univ : Set (FinitePlace F)) := by
    rw [((sums.2.2.1 F E).1)]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have hvw : v ∈ ArithmeticModel.four_point_height_bound E {w} := ⟨w, rfl, hw⟩
  have hwNotMem2 : w ∉ S := fun hwNotMem2 => hv ⟨w, hwNotMem2, hw⟩
  have hcomp := (sums.2.2.1 F E).2.2 w v hvw
  have hSmallNe : small g ≠ 0 := Nat.factorial_ne_zero _
  have hSmallVal : w (small g : F) = 1 := (hcomp _).2.1 (by rw [map_natCast, ← hQ.weightEq2.1]; exact hW)
  obtain ⟨O, D, μ, Ψ, hO, hD, hMu, hiso⟩ := hGood w hwNotMem2
  have hSmallUnit : IsUnit (small g : O) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(small g : F)⁻¹, (hO _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, hSmallVal, inv_one]
    · simp [hSmallNe]
  obtain ⟨O', K', L, _, _, _, _, _, _, _, _, ρ, ρ', τ, ι, h1, h2, hTau⟩ := hUnramified F E w O hO v hvw
  have : CharZero L := charZero_of_injective_ringHom ι.injective
  have hθ : (τ.comp (algebraMap O' K')).comp ρ = (ι.comp (algebraMap F E)).comp O.subtype := by
    ext a
    have e1 := DFunLike.congr_fun h1 a
    have e2 := DFunLike.congr_fun h2 (a : F)
    simp only [RingHom.comp_apply] at e1 e2 ⊢
    rw [e1]
    exact e2
  set κ : F →+* L := ι.comp (algebraMap F E)
  set σ : O' →+* L := τ.comp (algebraMap O' K')
  have hUnitRho := ((hb O g D hD).2.2.2.2.2.1 O' ρ).1
  have hSmallUnitO : IsUnit (small g : O') := by simpa using hSmallUnit.map ρ
  obtain ⟨denomPoly, Φ, hDEstimate, hChangeSpec, hPhiSpec10, hEquivariant⟩ := exists_matched_generated_of_complete_dvr (K' := K') cells hg hSmallUnitO hUnitRho
  have hUnitDenom : denomPoly.DetectsGeometricGoodReduction fun _ : Unit => (1 : O') :=
    (hScaled8 O' g (D.map ρ) denomPoly hg hUnitRho).2.1 1 Φ hDEstimate hEquivariant (detects_one_map ρ hMu)
  obtain ⟨Sc, hSc⟩ : denomPoly.order_nonpos_and_gap_encard_eq ∈ Set.range cell := by
    rw [hQ.cells.2.2]; exact ⟨hDEstimate.card, hDEstimate.range⟩
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (MvPolynomial.aeval (denomPoly.coordValue3 co) (Q.δ Sc l)) := by
    have hδ := hQ.discr O' denomPoly Sc hSmallUnitO hDEstimate hChangeSpec hSc.symm
    set ρ₀ : O' →+* AlgebraicClosure (ResidueField O') :=
      (algebraMap (ResidueField O') (AlgebraicClosure (ResidueField O'))).comp (residue O') with hBoundAux
    have hic := (hUnitDenom _ ρ₀).1 ⟨(), by simp⟩
    obtain ⟨l, hl⟩ := (hδ _ ρ₀).2 hic
    refine ⟨l, ?_⟩
    by_contra hUnit
    apply hl
    have hm : MvPolynomial.aeval (denomPoly.coordValue3 co) (Q.δ Sc l) ∈ maximalIdeal O' :=
      (mem_maximalIdeal _).2 hUnit
    rw [hBoundAux, RingHom.comp_apply, (residue_eq_zero_iff _).2 hm, map_zero]
  obtain ⟨C₁, Φ₁, hC₁, hs, hPhiOne, -, -, hn₁, he₁⟩ := (hb F g C hC.1).2.2.2.2.1 μ
  have hC1Good : C₁.IsForm2 S₀ := ⟨hC₁, he₁ hC.2.1, hn₁ hC.2.2.1, hs.1.trans hC.2.2.2⟩
  obtain ⟨basisChange, ha⟩ := exists_equivariant_basis_changes_map2 hb hCells3 κ hC.1 hC₁ hPhiOne
  have hIso := ((hb O g D hD).2.2.2.2.2.1 F O.subtype).1
  obtain ⟨changeMap, hb'⟩ := exists_equivariant_basis_changes_map2 hb hCells3 κ hC.1 hIso hiso
  rw [map_map10, ← hθ, ← map_map10] at hb'
  obtain ⟨changeMapSigma, hc⟩ := exists_equivariant_basis_changes_map2 hb hCells3 σ hUnitRho hDEstimate hEquivariant
  have hL := equivariant_basis_changes_trans6 hCells3 (equivariant_basis_changes_trans6 hCells3 (equivariant_basis_changes_symm3 hCells3 ha) hb') hc
  rw [map_one, mul_one, inv_mul_cancel] at hL
  have hBaseChange7 := is_form_map4 hb κ hC1Good
  have hSmallUnitL : IsUnit (small g : L) := (Nat.cast_ne_zero.2 hSmallNe).isUnit
  obtain ⟨bL, hbL, -⟩ := (cells.hSeriesAux2 L g (C₁.map κ) hg hSmallUnitL hBaseChange7.1).2 (denomPoly.map σ) _
    ((hb O' g denomPoly hDEstimate).2.2.2.2.2.1 L σ).1 hL (((hb O' g denomPoly hDEstimate).2.2.2.2.2.1 L σ).2.2.1 hChangeSpec).1
  have hCellMap : (C₁.map κ).IsGlobalSection (cell Sc) bL (denomPoly.map σ) := by
    rw [hSc]
    refine ⟨hbL, ((hb O' g denomPoly hDEstimate).2.2.2.2.2.1 L σ).2.2.1 hChangeSpec, ?_⟩
    rw [((hb O' g denomPoly hDEstimate).2.2.2.2.2.1 L σ).2.1]
    exact hPhiSpec10.map σ
  have hRestrictMem : (Sc, (denomPoly.map σ).coordValue3 co) ∈ Q.forms2 ((C₁.map κ).coordValue3 co) :=
    (hQ.forms2 L _ hBaseChange7 _).2 ⟨bL, denomPoly.map σ, hCellMap, rfl⟩
  have hCombined := is_split_along_of_scale_constraints hb hScaled8 hg hQ (is_form_map4 hb (algebraMap F E) hC)
    (is_form_map4 hb (algebraMap F E) hC1Good) (scale_constraints_map (algebraMap F E) hs) hsplit
  obtain ⟨z, hz, hEq78⟩ := hCombined L ι _ hRestrictMem
  obtain ⟨hzFirst, hz2⟩ := Prod.mk.inj hEq78
  have hIotaZ : ∀ p, ι (z.2 p) = τ (algebraMap O' K' (denomPoly.coordValue3 co p)) := fun p => (congrFun hz2 p).symm
  have hx : Q.scale_transfer_props (μ : F) (C.coordValue3 co) = C₁.coordValue3 co := (restrict_coordinates_of_scale hQ hs).symm
  refine ⟨μ, μ.ne_zero, z, ?_, fun p => ((hTau _ _ (hIotaZ p)).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩), ?_, ?_⟩
  · rw [hx]; exact hz
  · refine ⟨l, ?_⟩
    set u := MvPolynomial.aeval (denomPoly.coordValue3 co) (Q.δ Sc l)
    set a := MvPolynomial.aeval z.2 (Q.δ z.1 l)
    have hIotaEq : ι a = τ (algebraMap O' K' u) := by
      rw [map_aeval7, ← hzFirst, ← hz2]
      change _ = (τ.comp (algebraMap O' K')) u
      rw [map_aeval7]
      rfl
    have hvLeOne : v a ≤ 1 := ((hTau _ _ hIotaEq).1).2 (RingHom.mem_range.2 ⟨u, rfl⟩)
    have hane : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hIotaEq
      exact (hl.map (τ.comp (algebraMap O' K'))).ne_zero hIotaEq.symm
    have hIotaInv : ι a⁻¹ = τ (algebraMap O' K' ↑hl.unit⁻¹) := by
      rw [map_units_inv, IsUnit.unit_spec, map_inv₀, map_inv₀, hIotaEq]
    have hai : v a⁻¹ ≤ 1 := ((hTau _ _ hIotaInv).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩)
    have hMulInv : v a * v a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hane, map_one]
    exact le_antisymm hvLeOne (by nlinarith [apply_nonneg v a, apply_nonneg v a⁻¹])
  · intro a ha
    have hT : IntermediateField.adjoin F (Set.range z.2) ≤ ((τ.fieldRange).comap ι).toIntermediateField
        (fun c => (Subfield.mem_comap).2 (RingHom.mem_fieldRange.2 ⟨ρ' c, DFunLike.congr_fun h2 c⟩)) :=
      IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨p, rfl⟩
        exact (Subfield.mem_comap).2 (RingHom.mem_fieldRange.2 ⟨_, (hIotaZ p).symm⟩))
    obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.1 ((Subfield.mem_comap).1 (hT ha))
    exact (hTau a b hb.symm).2

end ArithmeticCore.MilnorWood2.Genus2.Scheme2
