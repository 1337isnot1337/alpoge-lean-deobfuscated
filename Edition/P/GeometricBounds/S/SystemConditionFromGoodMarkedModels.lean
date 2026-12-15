/- Reading edition
Combines normalization over complete discrete valuation rings with preservation of system
forms and splitting under scaling to derive the system condition from good models.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2
open Cone Genus2 LaurentFiltrations

variable {g n : ℕ}

private theorem equivariant_basis_change_trans (hGenus3 : Genus2.ScaledAutoGroupoidProperties) {R : Type} [CommRing R] {C C' C'' : SaturatedFiltration R g} {μ ν : Rˣ}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.EquivariantBasisChanges C' μ Φ) (h' : C'.EquivariantBasisChanges C'' ν Ψ) : C.EquivariantBasisChanges C'' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((hGenus3 R).2 μ).2 Φ h.1).2.1 ν Ψ h'.1, ?_⟩
  rw [← h'.2, ← h.2, Subalgebra.map_map]
  rfl

private theorem basis_change_refl_of_ring_eq (hGenus3 : Genus2.ScaledAutoGroupoidProperties) {R : Type} [CommRing R] {C C' : SaturatedFiltration R g}
    (h : C.ring = C'.ring) : C.EquivariantBasisChanges C' 1 AlgEquiv.refl :=
  ⟨(hGenus3 R).1, by rw [← h, AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private def laurentMapAddHom {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') : R⸨X⸩ →+ R'⸨X⸩ where
  toFun y := y.map ρ
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

private theorem ring_le_of_map_le (hb : BasisReduction) {R K : Type} [CommRing R] [CommRing K] (α : R →+* K)
    (hα : Function.Injective α) {A B : SaturatedFiltration R g} (hA : A.IsStandard) (hB : B.IsStandard)
    (h : (A.map α).ring ≤ (B.map α).ring) : A.ring ≤ B.ring := by
  rw [SaturatedFiltration.ring, Algebra.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  have hmem : (A.f j).map α ∈ (B.map α).ring :=
    h (((hb R g A hA).2.2.2.2.2.1 K α).2.2.2.1 _ (Algebra.subset_adjoin ⟨j, rfl⟩))
  have hStd := ((hb R g B hB).2.2.2.2.2.1 K α).1
  have e1 := ((hb K g (B.map α) hStd).1 _).1 hmem
  have hinj : Function.Injective (laurentMapAddHom α) := by
    intro a b hab
    ext n
    exact hα (congrArg (fun y : K⸨X⸩ => y.coeff n) hab)
  refine ((hb R g B hB).1 _).2 (hinj ?_)
  rw [AddMonoidHom.map_finsum_of_injective _ hinj]
  refine e1.trans (finsum_congr fun l => ?_)
  ext n
  simp [laurentMapAddHom, SaturatedFiltration.map]

private theorem map_aeval_int {A B ι : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : ι → A)
    (p : MvPolynomial ι ℤ) : f (MvPolynomial.aeval y p) = MvPolynomial.aeval (f ∘ y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem exists_normalized_dvr_basis_change (cells : CellDecomposition) {O' K' : Type} [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [IsAdicComplete (maximalIdeal O') O'] [Field K'] [Algebra O' K']
    [IsFractionRing O' K'] (hg : 0 < g) (hSmallUnit6 : IsUnit (small g : O')) {D : SaturatedFiltration O' g} (hD : D.IsStandard) :
    ∃ (D' : SaturatedFiltration O' g) (Φ : O'⸨X⸩ ≃ₐ[O'] O'⸨X⸩), D'.IsStandard ∧ D'.MatchedGenerated ∧ IsUnit D'.base_scale_input ∧ D.EquivariantBasisChanges D' 1 Φ := by
  have hb := cells.order_zero_constant_coeff.hReduce
  have hGenus3 := cells.order_zero_constant_coeff.base2
  set α := algebraMap O' K'
  have hα : Function.Injective α := IsFractionRing.injective O' K'
  have hMapStd := ((hb O' g D hD).2.2.2.2.2.1 K' α).1
  obtain ⟨D₁, hDBound, hMulEq, hExact⟩ := cells.model O' K' g (D.map α) hg hMapStd
    (fun j hj => ⟨(D.map α).f j, Algebra.subset_adjoin ⟨j, rfl⟩, (hb K' g _ hMapStd).2.1 j hj.1,
      fun n => RingHom.mem_range.2 ⟨_, rfl⟩⟩)
    (fun h _ => ⟨1, one_ne_zero, fun n => by rw [one_smul]; exact RingHom.mem_range.2 ⟨_, rfl⟩⟩)
  have heq : D.ring = D₁.ring := le_antisymm (ring_le_of_map_le hb α hα hD hDBound hMulEq.ge)
    (ring_le_of_map_le hb α hα hDBound hD hMulEq.le)
  obtain ⟨b, D', hTwistSpec⟩ := cells.normal_form_step O' g D₁ hg hSmallUnit6 hDBound hExact
  obtain ⟨⟨-, hD', -, Φ, hΦ, -⟩, hn, hj⟩ := hTwistSpec
  have h := equivariant_basis_change_trans hGenus3 (basis_change_refl_of_ring_eq hGenus3 heq) hΦ
  rw [one_mul] at h
  exact ⟨D', _, hD', hn, hj, h⟩

private theorem coordinate_map3 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (M : PointedFiltration R g n) :
    (M.map ρ).coordinate9 = ρ ∘ M.coordinate9 := by
  funext p
  cases p <;> rfl

private theorem marked_map_map {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (ρ' : R' →+* R'') (M : PointedFiltration R g n) : (M.map ρ).map ρ' = M.map (ρ'.comp ρ) := rfl

private theorem geometrically_good_map {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {M : PointedFiltration R g n}
    (h : M.IsGeometricallyGood) : (M.map ρ).IsGeometricallyGood := by
  intro L _ _ ρ₀
  rw [marked_map_map]
  simpa using h L (ρ₀.comp ρ)

private theorem is_form_map (hb : BasisReduction) (hml : MarkedBasisChangeProperties) (hg : 0 < g) {R R' : Type} [CommRing R]
    [CommRing R'] (ρ : R →+* R') {M : PointedFiltration R g n} {S₀ : Finset ℕ} (h : M.IsForm2 S₀) : (M.map ρ).IsForm2 S₀ :=
  ⟨⟨((hb R g M.toSaturatedFiltration h.1.1).2.2.2.2.2.1 R' ρ).1,
    fun j w hw => by show ρ (M.c j w) = 0; rw [h.1.2.1 j w hw, map_zero],
    ((hb R g M.toSaturatedFiltration h.1.1).2.2.2.2.2.1 R' ρ).2.2.1 h.1.2.2.1, h.1.2.2.2⟩,
    ((hml R g n M hg h.2).2.2.2.2.2.2 R' ρ).1⟩

private theorem coordinates_eq_system_scale {L : Type} [Field L] {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → PointedFiltrationCoord n}
    {cell : Fin Q.r → Finset ℕ} (hQ : MarkedSystemPresentation g n S₀ Q co cell) {M M' : PointedFiltration L g n} {μ : Lˣ}
    (hs : M.IsWeightedScaling μ M') : M'.coordinate9 ∘ co = Q.scale_transfer_props (μ : L) (M.coordinate9 ∘ co) := by
  funext p
  simp only [Function.comp_apply, System.scale_transfer_props]
  rw [hs.2, hQ.box.2.1 p, Units.val_zpow_eq_zpow_val]

private theorem scale_constraints_map {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {M M' : PointedFiltration R g n}
    {μ : Rˣ} (hs : M.IsWeightedScaling μ M') : (M.map ρ).IsWeightedScaling (Units.map (ρ : R →* R') μ) (M'.map ρ) := by
  refine ⟨hs.1, fun p => ?_⟩
  rw [coordinate_map3, coordinate_map3, Function.comp_apply, Function.comp_apply, hs.2, map_mul, ← map_zpow, Units.coe_map]
  rfl

private theorem scale_constraints_symm {R : Type} [CommRing R] {M M' : PointedFiltration R g n} {μ : Rˣ} (hs : M.IsWeightedScaling μ M') :
    M'.IsWeightedScaling μ⁻¹ M := by
  refine ⟨hs.1.symm, fun p => ?_⟩
  rw [hs.2, ← mul_assoc, ← Units.val_mul, ← mul_zpow, inv_mul_cancel, one_zpow, Units.val_one, one_mul]

private theorem scaled_mem_system_forms (hml : MarkedBasisChangeProperties) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → PointedFiltrationCoord n} {cell : Fin Q.r → Finset ℕ} (hQ : MarkedSystemPresentation g n S₀ Q co cell) {L : Type} [Field L]
    [CharZero L] {M M' : PointedFiltration L g n} (hM : M.IsForm2 S₀) (hM' : M'.IsForm2 S₀) {μ : Lˣ} (hs : M.IsWeightedScaling μ M')
    {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.forms2 (M.coordinate9 ∘ co)) :
    (z.1, Q.scale_transfer_props (μ : L) z.2) ∈ Q.forms2 (M'.coordinate9 ∘ co) := by
  obtain ⟨b, D, hTwistSpec, hDz⟩ := (hQ.forms2 L M hM z).1 hz
  obtain ⟨D', -, -, hDs, -, -⟩ := (hml L g n D hg hTwistSpec.2.1).2.1 μ
  obtain ⟨b', hb'⟩ := (hml L g n M hg hM.2).2.2.2.2.1 μ M' D D' (cell z.1) b hs hDs hTwistSpec
  refine (hQ.forms2 L M' hM' _).2 ⟨b', D', hb', ?_⟩
  rw [← hDz]
  exact coordinates_eq_system_scale hQ hDs

private theorem split_along_of_scaling (hb : BasisReduction) (hml : MarkedBasisChangeProperties) (hg : 0 < g) {S₀ : Finset ℕ} {Q : System}
    {co : Fin Q.N → PointedFiltrationCoord n} {cell : Fin Q.r → Finset ℕ} (hQ : MarkedSystemPresentation g n S₀ Q co cell) {E : Type} [Field E]
    [CharZero E] {M M' : PointedFiltration E g n} (hM : M.IsForm2 S₀) (hM' : M'.IsForm2 S₀) {μ : Eˣ} (hs : M.IsWeightedScaling μ M')
    (h : Q.IsSplitAlong (M.coordinate9 ∘ co)) : Q.IsSplitAlong (M'.coordinate9 ∘ co) := by
  intro L' _ ρ z hz
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  rw [← Function.comp_assoc, ← coordinate_map3] at hz
  have h1 := scaled_mem_system_forms hml hg hQ (is_form_map hb hml hg ρ hM') (is_form_map hb hml hg ρ hM)
    (scale_constraints_symm (scale_constraints_map ρ hs)) hz
  rw [coordinate_map3, Function.comp_assoc] at h1
  obtain ⟨z', hz', hPairEq10⟩ := h L' ρ _ h1
  refine ⟨(z'.1, Q.scale_transfer_props (μ : E) z'.2), scaled_mem_system_forms hml hg hQ hM hM' hs hz', ?_⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj hPairEq10
  refine Prod.ext e1 (funext fun p => ?_)
  have hCoordEq2 := congrFun e2 p
  simp only [System.scale_transfer_props, Function.comp_apply, map_mul, map_zpow₀] at hCoordEq2 ⊢
  rw [← hCoordEq2]
  simp only [Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, inv_zpow]
  rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ ((map_ne_zero ρ).2 μ.ne_zero)), one_mul]

theorem system_condition_of_good_models : GoodModelSystemConditionReduction := by
  intro hFieldInputs hLabelBound hml _ g n S₀ Q co cell hg hQ F _ _ M S hM hGood E _ _ _ _ hsplit v hv hW
  have hb := hFieldInputs.cells.order_zero_constant_coeff.hReduce
  have hvu : v ∈ ArithmeticModel.four_point_height_bound E (Set.univ : Set (FinitePlace F)) := by
    rw [((hFieldInputs.hFacts.2.2.1 F E).1)]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have hvw : v ∈ ArithmeticModel.four_point_height_bound E {w} := ⟨w, rfl, hw⟩
  have hwNotMem : w ∉ S := fun hwNotMem => hv ⟨w, hwNotMem, hw⟩
  have hcomp := (hFieldInputs.hFacts.2.2.1 F E).2.2 w v hvw
  have hSmallNe : small g ≠ 0 := Nat.factorial_ne_zero _
  have hSmallVal : w (small g : F) = 1 := (hcomp _).2.1 (by rw [map_natCast, ← hQ.weightEq2.1]; exact hW)
  obtain ⟨O, D, μ, Ψ, hO, hD, hMu, hiso⟩ := hGood w hwNotMem
  have hSmallUnit : IsUnit (small g : O) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨(small g : F)⁻¹, (hO _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, hSmallVal, inv_one]
    · simp [hSmallNe]
  obtain ⟨O', K', L, _, _, _, _, _, _, _, _, ρ, ρ', τ, ι, h1, h2, hTau⟩ :=
    hFieldInputs.fieldBounds F E w O hO v hvw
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
  have hDStd : (D.map ρ).IsStandard := ((hml O g n D hg hD).2.2.2.2.2.2 O' ρ).1
  have hSmallUnitO : IsUnit (small g : O') := by simpa using hSmallUnit.map ρ
  obtain ⟨Dc, Φ, hDcStd, hDcAux, hPhiAux9, hBasisChange⟩ := exists_normalized_dvr_basis_change (K' := K') hFieldInputs.cells hg hSmallUnitO hDStd.1
  have hEntryRep : ∀ i, ∃ p', IsPoint2 Dc p' ∧ ∀ j, (D.map ρ).val i j = nonpositiveCoeffPairing p' (Φ ((D.map ρ).f j)) := fun i =>
    (((hLabelBound O' g (D.map ρ).toSaturatedFiltration hDStd.1).2 _ (hDStd.2 i)).2.2.2.2.2 Dc 1 Φ hDcStd hBasisChange).1.exists
  choose entries4 hEntries5 using hEntryRep
  let denomPoly : PointedFiltration O' g n := ⟨Dc, entries4⟩
  have hDenomStd : denomPoly.IsStandard := ⟨hDcStd, fun i => (hEntries5 i).1⟩
  have hFactor : (D.map ρ).EquivariantBasisChanges denomPoly 1 Φ := ⟨hBasisChange, fun i j => (hEntries5 i).2 j⟩
  have hDenomReg : denomPoly.IsGeometricallyGood :=
    ((hml O' g n (D.map ρ) hg hDStd).2.2.2.1 denomPoly 1 Φ hDenomStd hFactor).2.1 (geometrically_good_map ρ hMu)
  obtain ⟨Sc, hSc⟩ : denomPoly.order_nonpos_and_gap_encard_eq ∈ Set.range cell := by
    rw [hQ.cells.2.2]; exact ⟨hDcStd.card, hDcStd.range⟩
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (MvPolynomial.aeval (denomPoly.coordinate9 ∘ co) (Q.δ Sc l)) := by
    have hδ := hQ.discr O' denomPoly Sc hSmallUnitO hDenomStd hDcAux hSc.symm
    set ρ₀ : O' →+* AlgebraicClosure (ResidueField O') :=
      (algebraMap (ResidueField O') (AlgebraicClosure (ResidueField O'))).comp (residue O') with hBoundAux
    have hic := (hDenomReg _ ρ₀).1 ⟨(), by simp⟩
    obtain ⟨l, hl⟩ := (hδ _ ρ₀).2 hic
    refine ⟨l, ?_⟩
    by_contra hUnit
    apply hl
    have hm : MvPolynomial.aeval (denomPoly.coordinate9 ∘ co) (Q.δ Sc l) ∈ maximalIdeal O' :=
      (mem_maximalIdeal _).2 hUnit
    rw [hBoundAux, RingHom.comp_apply, (residue_eq_zero_iff _).2 hm, map_zero]
  obtain ⟨M₁, Φ₁, hM₁, hs, hMOneSpec, hPhiBound3⟩ := (hml F g n M hg hM.2).2.1 μ
  have hMappedForm : M₁.IsForm2 S₀ := hPhiBound3 S₀ hM
  have hMReg := (hml F g n M hg hM.2).2.2.2.2.2.2 L κ
  have hMappedModel := (hml F g n M₁ hg hM₁).2.2.2.2.2.2 L κ
  obtain ⟨hAEq, ha⟩ := hMReg.2.2 M₁ μ Φ₁ hM₁ hMOneSpec
  have hDSubStd : (D.map O.subtype).IsStandard := ((hml O g n D hg hD).2.2.2.2.2.2 F O.subtype).1
  obtain ⟨hBEq, hb'⟩ := hMReg.2.2 _ μ Ψ hDSubStd hiso
  rw [marked_map_map, ← hθ, ← marked_map_map] at hb'
  have hBaseChangedModel := ((hml O' g n (D.map ρ) hg hDStd).2.2.2.2.2.2 L σ)
  obtain ⟨hCEq, hc⟩ := hBaseChangedModel.2.2 denomPoly 1 Φ hDenomStd hFactor
  have hReducedModel := ((hml O' g n denomPoly hg hDenomStd).2.2.2.2.2.2 L σ).1
  have ha' := ((hml L g n (M.map κ) hg hMReg.1).2.2.2.1 _ _ _ hMappedModel.1 ha).1
  have hCombined := ((hml L g n (M₁.map κ) hg hMappedModel.1).2.2.2.1 _ _ _ hMReg.1 ha').2.2.2 _ _ _ hBaseChangedModel.1 hb'
  have hL := ((hml L g n (M₁.map κ) hg hMappedModel.1).2.2.2.1 _ _ _ hBaseChangedModel.1 hCombined).2.2.2 _ _ _ hReducedModel hc
  rw [map_one, mul_one, inv_mul_cancel] at hL
  have hFormBaseChange := is_form_map hb hml hg κ hMappedForm
  have hSmallUnitL : IsUnit (small g : L) := (Nat.cast_ne_zero.2 hSmallNe).isUnit
  have hStdMap := (hb O' g Dc hDcStd).2.2.2.2.2.1 L σ
  obtain ⟨bL, hbL, hbLSpec⟩ := (hFieldInputs.cells.hSeriesAux2 L g (M₁.map κ).toSaturatedFiltration hg hSmallUnitL hFormBaseChange.1.1).2
    (denomPoly.map σ).toSaturatedFiltration _ hStdMap.1 hL.1 (hStdMap.2.2.1 hDcAux).1
  have hCellRel : (M₁.map κ).IsGlobalSection (cell Sc) bL (denomPoly.map σ) := by
    rw [hSc]
    refine ⟨⟨hbL, hStdMap.2.2.1 hDcAux, ?_⟩, hReducedModel, _, hL, hbLSpec⟩
    show IsUnit (Dc.map σ).base_scale_input
    rw [hStdMap.2.1]
    exact hPhiAux9.map σ
  have hMemPair : (Sc, (denomPoly.map σ).coordinate9 ∘ co) ∈ Q.forms2 ((M₁.map κ).coordinate9 ∘ co) :=
    (hQ.forms2 L _ hFormBaseChange _).2 ⟨bL, denomPoly.map σ, hCellRel, rfl⟩
  rw [coordinate_map3 κ M₁, Function.comp_assoc] at hMemPair
  have hQProp : Q.IsSplitAlong ((M.map (algebraMap F E)).coordinate9 ∘ co) := by
    rw [coordinate_map3, Function.comp_assoc]; exact hsplit
  have hReduction := split_along_of_scaling hb hml hg hQ (is_form_map hb hml hg (algebraMap F E) hM)
    (is_form_map hb hml hg (algebraMap F E) hMappedForm) (scale_constraints_map (algebraMap F E) hs) hQProp
  rw [coordinate_map3, Function.comp_assoc] at hReduction
  obtain ⟨z, hz, hPairEq10⟩ := hReduction L ι _ hMemPair
  obtain ⟨hzFst, hz2⟩ := Prod.mk.inj hPairEq10
  have hCoordEq : ∀ p, ι (z.2 p) = τ (algebraMap O' K' (denomPoly.coordinate9 (co p))) := fun p =>
    (congrFun hz2 p).symm.trans (congrFun (coordinate_map3 σ denomPoly) (co p))
  have hx : Q.scale_transfer_props (μ : F) (M.coordinate9 ∘ co) = M₁.coordinate9 ∘ co := (coordinates_eq_system_scale hQ hs).symm
  refine ⟨μ, μ.ne_zero, z, ?_, fun p => ((hTau _ _ (hCoordEq p)).1).2 (RingHom.mem_range.2 ⟨_, rfl⟩), ?_, ?_⟩
  · rw [hx]; exact hz
  · refine ⟨l, ?_⟩
    set u := MvPolynomial.aeval (denomPoly.coordinate9 ∘ co) (Q.δ Sc l)
    set a := MvPolynomial.aeval z.2 (Q.δ z.1 l)
    have hIotaEq : ι a = τ (algebraMap O' K' u) := by
      rw [map_aeval_int, ← hzFst, ← hz2]
      change _ = (τ.comp (algebraMap O' K')) u
      rw [map_aeval_int, coordinate_map3]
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
        exact (Subfield.mem_comap).2 (RingHom.mem_fieldRange.2 ⟨_, (hCoordEq p).symm⟩))
    obtain ⟨b, hb⟩ := RingHom.mem_fieldRange.1 ((Subfield.mem_comap).1 (hT ha))
    exact (hTau a b hb.symm).2

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
