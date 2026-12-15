/- Reading edition
Combines valuation bounds for normalized Laurent coefficients with bounds on coordinate
weights and scaling indices to establish the marked system box estimates.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies

open scoped LaurentSeries
open MvPolynomial

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2
open Cone

variable {g n : ℕ}

private lemma is_unit_small_of_char_zero2 (L : Type) [Field L] [CharZero L] (g : ℕ) : IsUnit (Genus2.small g : L) :=
  IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma small_is_unit_of_valuation_eq_one {L : Type} [Field L] {O : ValuationSubring L}
    (h : O.valuation (Genus2.small g : L) = 1) : IsUnit (Genus2.small g : O) :=
  (O.valuation_eq_one_iff _).2 (by simpa using h)

private lemma small_is_unit_of_rat_mem {L : Type} [Field L] [CharZero L] {O : ValuationSubring L}
    (h : ∀ c : ℚ, (c : L) ∈ O) : IsUnit (Genus2.small g : O) := by
  have hNonzero : (Genus2.small g : L) ≠ 0 := (is_unit_small_of_char_zero2 L g).ne_zero
  refine isUnit_iff_exists_inv.2 ⟨⟨(Genus2.small g : L)⁻¹, by simpa using h (Genus2.small g : ℚ)⁻¹⟩, Subtype.ext ?_⟩
  simp [hNonzero]

private lemma filtration_map_coeff {R R' : Type} [CommRing R] [CommRing R'] (C : Genus2.SaturatedFiltration R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) :=
  rfl

private lemma filtration_ext_of_gaps_and_coeff {R : Type} [CommRing R] {C C' : Genus2.SaturatedFiltration R g} (hg : C.order_nonpos_and_gap_encard_eq = C'.order_nonpos_and_gap_encard_eq)
    (hc : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  cases C
  cases C'
  simp only at hg
  subst hg
  congr
  funext j
  ext n
  simpa [Genus2.SaturatedFiltration.c] using hc j (n + j)

private lemma filtration_map_injective {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'}
    (hρ : Function.Injective ρ) {C C' : Genus2.SaturatedFiltration R g} (h : C.map ρ = C'.map ρ) : C = C' := by
  have hg : C.order_nonpos_and_gap_encard_eq = C'.order_nonpos_and_gap_encard_eq := by simpa [Genus2.SaturatedFiltration.map] using congrArg Genus2.SaturatedFiltration.order_nonpos_and_gap_encard_eq h
  exact filtration_ext_of_gaps_and_coeff hg fun j w => hρ (by rw [← filtration_map_coeff, ← filtration_map_coeff, h])

private lemma eq_of_map_eq_of_injective2 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {M M' : PointedFiltration R g n} (h : M.map ρ = M'.map ρ) : M = M' := by
  have hc : M.toSaturatedFiltration = M'.toSaturatedFiltration := filtration_map_injective hρ (congrArg PointedFiltration.toSaturatedFiltration h)
  have hWitness : M.val = M'.val := by
    funext i j
    exact hρ (congrFun (congrFun (congrArg PointedFiltration.val h) i) j)
  cases M
  cases M'
  simp only at hc hWitness
  subst hc hWitness
  rfl

private lemma coordinate_map_apply {R R' : Type} [CommRing R] [CommRing R'] (M : PointedFiltration R g n) (ρ : R →+* R') (p : PointedFiltrationCoord n) :
    (M.map ρ).coordinate9 p = ρ (M.coordinate9 p) := by
  rcases p with ⟨j, w⟩ | ⟨i, k⟩ <;> rfl

private lemma equivariant_basis_changes_refl (cells : Genus2.LaurentFiltrations.CellDecomposition) {R : Type} [CommRing R] (C : Genus2.SaturatedFiltration R g) :
    C.EquivariantBasisChanges C 1 AlgEquiv.refl :=
  ⟨(cells.order_zero_constant_coeff.base2 R).1, by rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private lemma basis_change_symm_trans (cells : Genus2.LaurentFiltrations.CellDecomposition) {R : Type} [CommRing R] {C D D' : Genus2.SaturatedFiltration R g}
    {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.EquivariantBasisChanges D 1 Φ) (h' : C.EquivariantBasisChanges D' 1 Ψ) : D.EquivariantBasisChanges D' 1 (Φ.symm.trans Ψ) := by
  have hc := ((cells.order_zero_constant_coeff.base2 R).2 1).2 Φ h.1
  have hc' := ((cells.order_zero_constant_coeff.base2 R).2 1⁻¹).2 Φ.symm hc.1
  refine ⟨by simpa using hc'.2.1 1 Ψ h'.1, ?_⟩
  rw [← h.2, ← h'.2, Subalgebra.map_map]
  congr 1
  ext y
  simp

private lemma underlying_detects_one_of_good {R : Type} [CommRing R] {M : PointedFiltration R g n} (h : M.IsGeometricallyGood) :
    M.toSaturatedFiltration.DetectsGeometricGoodReduction fun _ : Unit => 1 := fun L _ _ ρ =>
  ⟨fun _ => ((h L ρ).1 ⟨(), by simp⟩).1, fun _ => ⟨(), by simp⟩⟩

private lemma form_relation_refl_zero (cells : Genus2.LaurentFiltrations.CellDecomposition) (hStructure4 : MarkedBasisChangeProperties) {L : Type} [Field L] [CharZero L]
    {M : PointedFiltration L g n} {S : Finset ℕ} (hg : 0 < g) (hM : M.IsForm2 S) : M.IsGlobalSection S 0 M := by
  obtain ⟨⟨hV, hE, hN, hS⟩, hRest⟩ := hM
  have hSubstZero : M.subst_computed_inputs (0 : Fin (2 * g) → L) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 := by
    simp only [Genus2.SaturatedFiltration.subst_computed_inputs, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact hN.1
  refine ⟨⟨⟨fun _ _ => rfl, hV, hS, AlgEquiv.refl, equivariant_basis_changes_refl cells M.toSaturatedFiltration, hSubstZero⟩, hN,
    (cells.normalForm L g M.toSaturatedFiltration hg (is_unit_small_of_char_zero2 L g) hV hE).1⟩, hRest, AlgEquiv.refl,
    (hStructure4 L g n M hg hRest).1, hSubstZero⟩

private lemma not_error_subspace_of_standard (cells : Genus2.LaurentFiltrations.CellDecomposition) (hScaling3 : Genus2.ScaleStepCompatibility) {L : Type} [Field L]
    {D : Genus2.SaturatedFiltration L g} (hg : 0 < g) (hD : D.IsStandard) (hδ : D.DetectsGeometricGoodReduction fun _ : Unit => 1) : ¬ D.errorSubspace := fun hb =>
  (hScaling3 L g D D hg hD).2.2 hδ L (RingHom.id L) ((cells.hBoxAux4 L g D hg hD).2.2.2 L (RingHom.id L) hb)

private lemma exists_scaling_coeff_valuation_ge_one (maximal : Genus2.ResiduePowersOfSmallCoordinates) (hScaling3 : Genus2.ScaleStepCompatibility) {L : Type} [Field L]
    {O : ValuationSubring L} (hg : 0 < g) (hs : IsUnit (Genus2.small g : O)) {D₀ : Genus2.SaturatedFiltration O g}
    {D' : Genus2.SaturatedFiltration L g} {Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩} (h₀ : D₀.IsStandard) (hδ : D₀.DetectsGeometricGoodReduction fun _ : Unit => 1)
    (hV : D'.IsStandard) (hN : D'.MatchedGenerated) (hiso : (D₀.map O.subtype).EquivariantBasisChanges D' 1 Φ) :
    ∃ q ∈ Genus2.scalingBox g, ¬ O.valuation (D'.c q.1 q.2) < 1 := by
  by_contra h
  push Not at h
  exact (hScaling3 O g D₀ D₀ hg h₀).2.2 hδ _ (IsLocalRing.residue O) (maximal L O g D₀ D' Φ hg hs h₀ hV hN hiso h)

private lemma matched_generated_of_scaling (cells : Genus2.LaurentFiltrations.CellDecomposition) {R : Type} [CommRing R] {M M' : PointedFiltration R g n} {μ : Rˣ}
    (hV : M.toSaturatedFiltration.IsStandard) (hN : M.MatchedGenerated) (h : M.IsWeightedScaling μ M') : M'.MatchedGenerated := by
  obtain ⟨C', -, -, hScaled8, -, -, -, hN', -⟩ := (cells.order_zero_constant_coeff.hReduce R g M.toSaturatedFiltration hV).2.2.2.2.1 μ
  have hC : M'.toSaturatedFiltration = C' := filtration_ext_of_gaps_and_coeff (h.1.trans hScaled8.1.symm) fun j w => by
    have hj := h.2 (Sum.inl (j, w))
    simp only [PointedFiltration.coordinate9, Sum.elim_inl, PointedFiltrationCoord.lossWeight] at hj
    rw [hj, hScaled8.2]
  have hC' : C'.MatchedGenerated := hN' hN
  rw [← hC] at hC'
  exact hC'

private lemma coordinate_box_weight_nat_abs_le {p : PointedFiltrationCoord n} (hp : p ∈ coordinateBox g n) : p.lossWeight.natAbs ≤ (4 * g + 2) ^ 4 := by
  have h1 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
  rcases p with ⟨j, w⟩ | ⟨i, k⟩
  · rw [coordinateBox, Finset.inl_mem_disjSum] at hp
    simp only [Genus2.coordinateBox, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
    have h3 : (4 * (g : ℤ) + 2) ^ 2 = (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h3] at hp
    simp only [PointedFiltrationCoord.lossWeight, Sum.elim_inl]
    generalize (4 * g + 2) ^ 2 = M at h1 h2 hp
    omega
  · rw [coordinateBox, Finset.inr_mem_disjSum] at hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hp
    simp only [PointedFiltrationCoord.lossWeight, Sum.elim_inr, Int.natAbs_natCast]
    omega

private lemma loss_weight_pos_of_mem (hg : 0 < g) {p : PointedFiltrationCoord n} (hp : p ∈ scalingBox g n) : 0 < p.lossWeight := by
  rcases p with ⟨j, w⟩ | ⟨i, k⟩
  · rw [scalingBox, Finset.inl_mem_disjSum] at hp
    simp only [Genus2.scalingBox, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [PointedFiltrationCoord.lossWeight, Sum.elim_inl]
    omega
  · rw [scalingBox, Finset.inr_mem_disjSum] at hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hp
    simp only [PointedFiltrationCoord.lossWeight, Sum.elim_inr]
    omega

private lemma exists_system_index_of_scaling_mem {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → PointedFiltrationCoord n} {cell : Fin Q.r → Finset ℕ}
    (hQ : MarkedSystemPresentation g n S₀ Q co cell) {q : ℕ × ℤ} (hq : q ∈ Genus2.scalingBox g) : ∃ p ∈ Q.additional_joint_input_proof, co p = Sum.inl q := by
  have hq' : (Sum.inl q : PointedFiltrationCoord n) ∈ coordinateBox g n := by
    rw [coordinateBox, Finset.inl_mem_disjSum]
    simp only [Genus2.scalingBox, Genus2.coordinateBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hq ⊢
    omega
  have hr : (Sum.inl q : PointedFiltrationCoord n) ∈ Set.range co := by
    rw [hQ.box.1]
    exact hq'
  obtain ⟨p, hp⟩ := hr
  refine ⟨p, (hQ.box.2.2 p).2 ?_, hp⟩
  rw [hp, scalingBox, Finset.inl_mem_disjSum]
  exact hq

theorem marked_system_box_estimates : MarkedSystemBoxReduction := by
  intro hTable2 hStructure4 table g n S₀ Q co cell hg hQ
  have cells := hTable2.cells
  have hwt : ∀ p, Q.wt p = (co p).lossWeight := hQ.box.2.1
  have hcell : ∀ p, co p ∈ coordinateBox g n := fun p => by
    have h : co p ∈ Set.range co := Set.mem_range_self p
    rw [hQ.box.1] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hQ.weightEq2.1]
      exact Nat.factorial_pos _
    · rw [hwt] at hp ⊢
      rw [hQ.weightEq2.1, Genus2.small, ← Int.natAbs_dvd]
      exact Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hp) (coordinate_box_weight_nat_abs_le (hcell p)))
    · rw [hwt]
      exact loss_weight_pos_of_mem hg ((hQ.box.2.2 p).1 hp)
  · intro L _ _ x hx
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    have hGood : M.IsGeometricallyGood := ((table g n S₀ Q co cell hg hQ L).1 M hM).1.1 hx
    have hStruct := hStructure4 L g n M hg hM.2
    refine ⟨?_, fun p hp => ?_, fun z hz => ?_, fun μ hμ => ?_⟩
    · refine (hQ.forms2 L M hM (Q.base, M.coordinate9 ∘ co)).2 ⟨0, M, ?_, rfl⟩
      rw [hQ.cells.1]
      exact form_relation_refl_zero cells hStructure4 hg hM
    · rw [hwt] at hp ⊢
      simp only [Function.comp_apply]
      rcases hCoEq : co p with ⟨j, w⟩ | ⟨i, k⟩
      · rw [hCoEq] at hp
        simp only [PointedFiltrationCoord.lossWeight, Sum.elim_inl, PointedFiltration.coordinate9] at hp ⊢
        rcases hp.lt_or_eq with h | h
        · exact Or.inl (hM.1.2.1 _ _ h)
        · by_cases hj : j ∈ M.order_nonpos_and_gap_encard_eq
          · left
            simp [Genus2.SaturatedFiltration.c, hM.1.1.zero _ hj]
          · right
            refine ⟨h, ?_⟩
            rw [Genus2.SaturatedFiltration.c, h, zero_sub]
            simpa using hM.1.1.coeffSingle _ hj _ hj
      · have hk := hcell p
        rw [hCoEq, coordinateBox, Finset.inr_mem_disjSum] at hk
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hk
        rw [hCoEq] at hp
        simp only [PointedFiltrationCoord.lossWeight, Sum.elim_inr] at hp
        omega
    · obtain ⟨b, D, hD, hz⟩ := (hQ.forms2 L M hM z).1 hz
      obtain ⟨Φ, hΦ, -⟩ := hD.2.2
      have hDValid : D.IsStandard := hD.2.1
      have hTower : D.toSaturatedFiltration.DetectsGeometricGoodReduction fun _ : Unit => 1 :=
        underlying_detects_one_of_good ((hStruct.2.2.2.1 D 1 Φ hDValid hΦ).2.1 hGood)
      by_contra hNonzero
      push Not at hNonzero
      refine not_error_subspace_of_standard cells hTable2.scale hg hDValid.1 hTower
        ((cells.hBoxAux4 L g D.toSaturatedFiltration hg hDValid.1).2.1 (is_unit_small_of_char_zero2 L g).ne_zero hD.1.2.1 ?_)
      intro q hq
      obtain ⟨p, hp, hcop⟩ := exists_system_index_of_scaling_mem hQ hq
      have h0 := hNonzero p hp
      rw [← hz] at h0
      simpa [PointedFiltration.coordinate9, hcop] using h0
    · obtain ⟨M', Φ, hExtra2, hScaled8, hiso, hIsoAux⟩ := hStruct.2.1 (Units.mk0 μ hμ)
      have hCoEq : M'.coordinate9 ∘ co = Q.scale_transfer_props μ (M.coordinate9 ∘ co) := by
        funext p
        simp only [Function.comp_apply, System.scale_transfer_props, hScaled8.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have hForm2 : M'.IsForm2 S₀ := hIsoAux S₀ hM
      have hGoodM : M'.IsGeometricallyGood := (hStruct.2.2.2.1 M' _ Φ hExtra2 hiso).2.1 hGood
      refine ⟨hCoEq ▸ ((table g n S₀ Q co cell hg hQ L).1 M' hForm2).1.2 hGoodM, fun z hz => ?_⟩
      obtain ⟨b, D, hD, hz⟩ := (hQ.forms2 L M hM z).1 hz
      obtain ⟨D', -, -, hUnitProp, -⟩ := (hStructure4 L g n D hg hD.2.1).2.1 (Units.mk0 μ hμ)
      obtain ⟨b', hb'⟩ := hStruct.2.2.2.2.1 _ M' D D' (cell z.1) b hScaled8 hUnitProp hD
      rw [← hCoEq]
      refine (hQ.forms2 L M' hForm2 _).2 ⟨b', D', hb', ?_⟩
      rw [← hz]
      funext p
      simp only [Function.comp_apply, System.scale_transfer_props, hUnitProp.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · intro L _ _ x S b hx hS v hWitness
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    exact hQ.pullback_unique L M S b hM hS v hWitness
  · intro L _ _ x O hx hW z hz hO hl
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    obtain ⟨b, D, hD, hz2⟩ := (hQ.forms2 L M hM z).1 hz
    rw [hQ.weightEq2.1] at hW
    have hs : IsUnit (Genus2.small g : O) := small_is_unit_of_valuation_eq_one hW
    have hMemO19 : ∀ p, D.coordinate9 (co p) ∈ O := fun p => by
      have h := hO p
      rw [← hz2] at h
      exact h
    have hTable := table g n S₀ Q co cell hg hQ L
    obtain ⟨D₀, h₀, hMapEq12, hiff⟩ := hTable.2.2 O D z.1 hs hD.2.1 hD.1.2.1 hD.1.1.2.2.1 hMemO19
    have hδ₀ : D₀.IsGeometricallyGood := hiff.1 (by rw [hz2]; exact hl)
    have hFiltrationMap : D₀.toSaturatedFiltration.map O.subtype = D.toSaturatedFiltration := congrArg PointedFiltration.toSaturatedFiltration hMapEq12
    refine ⟨?_, fun η hη => ?_⟩
    · obtain ⟨q, hq, hnot⟩ := exists_scaling_coeff_valuation_ge_one hTable2.maximal hTable2.scale hg hs h₀.1 (underlying_detects_one_of_good hδ₀)
        hD.2.1.1 hD.1.2.1 (by rw [hFiltrationMap]; exact equivariant_basis_changes_refl cells D.toSaturatedFiltration)
      obtain ⟨p, hp, hcop⟩ := exists_system_index_of_scaling_mem hQ hq
      refine ⟨p, hp, ?_⟩
      have hmem : D.c q.1 q.2 ∈ O := by simpa [PointedFiltration.coordinate9, hcop] using hMemO19 p
      rw [← hz2]
      simp only [Function.comp_apply, hcop, PointedFiltration.coordinate9, Sum.elim_inl]
      exact le_antisymm ((O.valuation_le_one_iff _).2 hmem) (not_lt.1 hnot)
    · have hEtaNe : η ≠ 0 := by
        rintro rfl
        simp at hη
      have hEtaMem : η ∈ O := (O.valuation_le_one_iff _).1 hη.le
      obtain ⟨u, hu⟩ := (O.valuation_eq_one_iff ⟨η, hEtaMem⟩).2 hη
      have hPowEq : ∀ w : ℤ, O.subtype ↑(u ^ w) = η ^ w := fun w => by
        have h : ((Units.map (O.subtype : O →* L) (u ^ w) : Lˣ) : L) = η ^ w := by
          rw [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map, hu]
          rfl
        exact h
      have hSetup3 := hStructure4 L g n D hg hD.2.1
      obtain ⟨D', -, hDPrime, hUnitProp, -⟩ := hSetup3.2.1 (Units.mk0 η hEtaNe)
      obtain ⟨E, Ψ, hExtra, hIso, hPsiIso, -⟩ := (hStructure4 O g n D₀ hg h₀).2.1 u
      have hGoodE : E.IsGeometricallyGood := ((hStructure4 O g n D₀ hg h₀).2.2.2.1 E u Ψ hExtra hPsiIso).2.1 hδ₀
      have hc : D'.coordinate9 ∘ co = Q.scale_transfer_props η z.2 := by
        rw [← hz2]
        funext p
        simp only [Function.comp_apply, System.scale_transfer_props, hUnitProp.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have hCoMem : ∀ p, D'.coordinate9 (co p) ∈ O := fun p => by
        have h : (D'.coordinate9 ∘ co) p ∈ O := by
          rw [hc]
          refine O.mul_mem _ _ ((O.valuation_le_one_iff _).1 ?_) (hO p)
          rw [map_zpow₀, hη, one_zpow]
        exact h
      obtain ⟨E', -, hMapEq2, hIsoE⟩ := hTable.2.2 O D' z.1 hs hDPrime (matched_generated_of_scaling cells hD.2.1.1 hD.1.2.1 hUnitProp)
        (hUnitProp.1.trans hD.1.1.2.2.1) hCoMem
      have hMapEq : E.map O.subtype = D' := by
        refine hSetup3.2.2.1 (Units.mk0 η hEtaNe) _ _ ⟨?_, fun p => ?_⟩ hUnitProp
        · rw [← hMapEq12]
          exact hIso.1
        · rw [← hMapEq12, coordinate_map_apply, coordinate_map_apply, hIso.2, map_mul, hPowEq, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have hEq : E' = E := eq_of_map_eq_of_injective2 (ρ := O.subtype) Subtype.val_injective (hMapEq2.trans hMapEq.symm)
      rw [hEq] at hIsoE
      rw [← hc]
      exact hIsoE.2 hGoodE
  · rintro L _ _ x O hx hOInput ⟨z, hz, hO, hl⟩ z' hz'
    obtain ⟨M, hM, rfl⟩ := (hQ.point L x).1 hx.1
    obtain ⟨b, D, hD, hz2⟩ := (hQ.forms2 L M hM z).1 hz
    obtain ⟨b', D', hD', hZRepresentation⟩ := (hQ.forms2 L M hM z').1 hz'
    have hs : IsUnit (Genus2.small g : O) := small_is_unit_of_rat_mem hOInput
    have hMemO19 : ∀ p, D.coordinate9 (co p) ∈ O := fun p => by
      have h := hO p
      rw [← hz2] at h
      exact h
    obtain ⟨D₀, h₀, hMapEq12, hiff⟩ :=
      (table g n S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.2.1 hD.1.2.1 hD.1.1.2.2.1 hMemO19
    have hδ₀ : D₀.IsGeometricallyGood := hiff.1 (by rw [hz2]; exact hl)
    have hFiltrationMap : D₀.toSaturatedFiltration.map O.subtype = D.toSaturatedFiltration := congrArg PointedFiltration.toSaturatedFiltration hMapEq12
    obtain ⟨Φ, hΦ, -⟩ := hD.1.1.2.2.2
    obtain ⟨Ψ, hΨ, -⟩ := hD'.1.1.2.2.2
    obtain ⟨q, hq, hnot⟩ := exists_scaling_coeff_valuation_ge_one hTable2.maximal hTable2.scale hg hs h₀.1 (underlying_detects_one_of_good hδ₀)
      hD'.2.1.1 hD'.1.2.1 (by rw [hFiltrationMap]; exact basis_change_symm_trans cells hΦ hΨ)
    obtain ⟨p, hp, hcop⟩ := exists_system_index_of_scaling_mem hQ hq
    refine ⟨p, hp, ?_⟩
    rw [one_zpow, map_one, ← hZRepresentation]
    simpa [PointedFiltration.coordinate9, hcop] using not_lt.1 hnot

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
