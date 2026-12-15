/- Reading edition
Combines unit factorial facts, identity and composed basis changes, nondegeneracy of good
reduction and valuation bounds on box coefficients to prove the box estimates for genus
systems.
-/

import P.GeometricBounds.A.AuxiliaryReductionStatements

open scoped LaurentSeries
open MvPolynomial

namespace ArithmeticCore.MilnorWood2.Genus2.Scheme2
open LaurentFiltrations Cone

variable {g : ℕ}

private lemma is_unit_small3 (L : Type) [Field L] [CharZero L] (g : ℕ) : IsUnit (small g : L) :=
  IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma is_unit_small_of_valuation_eq_one {L : Type} [Field L] {O : ValuationSubring L}
    (h : O.valuation (small g : L) = 1) : IsUnit (small g : O) :=
  (O.valuation_eq_one_iff _).2 (by simpa using h)

private lemma is_unit_small_of_rat_mem {L : Type} [Field L] [CharZero L] {O : ValuationSubring L}
    (h : ∀ c : ℚ, (c : L) ∈ O) : IsUnit (small g : O) := by
  have hNonzero : (small g : L) ≠ 0 := (is_unit_small3 L g).ne_zero
  refine isUnit_iff_exists_inv.2 ⟨⟨(small g : L)⁻¹, by simpa using h (small g : ℚ)⁻¹⟩, Subtype.ext ?_⟩
  simp [hNonzero]

private lemma map_c6 {R R' : Type} [CommRing R] [CommRing R'] (C : SaturatedFiltration R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) :=
  rfl

private lemma ext_of_gaps_and_coeffs2 {R : Type} [CommRing R] {C C' : SaturatedFiltration R g} (hg : C.order_nonpos_and_gap_encard_eq = C'.order_nonpos_and_gap_encard_eq)
    (hc : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  cases C
  cases C'
  simp only at hg
  subst hg
  congr
  funext j
  ext n
  simpa [SaturatedFiltration.c] using hc j (n + j)

private lemma map_injective9 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C C' : SaturatedFiltration R g} (h : C.map ρ = C'.map ρ) : C = C' := by
  have hg : C.order_nonpos_and_gap_encard_eq = C'.order_nonpos_and_gap_encard_eq := by simpa [SaturatedFiltration.map] using congrArg SaturatedFiltration.order_nonpos_and_gap_encard_eq h
  exact ext_of_gaps_and_coeffs2 hg fun j w => hρ (by rw [← map_c6, ← map_c6, h])

private lemma equivariant_basis_changes_refl2 (cells : CellDecomposition) {R : Type} [CommRing R] (C : SaturatedFiltration R g) : C.EquivariantBasisChanges C 1 AlgEquiv.refl :=
  ⟨(cells.order_zero_constant_coeff.base2 R).1, by rw [AlgEquiv.refl_toAlgHom, Subalgebra.map_id]⟩

private lemma form_relation_zero_refl (cells : CellDecomposition) {L : Type} [Field L] [CharZero L] {C : SaturatedFiltration L g} {S : Finset ℕ}
    (hg : 0 < g) (hC : C.IsForm2 S) : C.IsGlobalSection S 0 C := by
  obtain ⟨hV, hE, hN, hS⟩ := hC
  refine ⟨⟨fun _ _ => rfl, hV, hS, AlgEquiv.refl, equivariant_basis_changes_refl2 cells C, ?_⟩, hN, ?_⟩
  · simp only [SaturatedFiltration.subst_computed_inputs, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact hN.1
  · exact (cells.normalForm L g C hg (is_unit_small3 L g) hV hE).1

private lemma equivariant_basis_changes_symm_trans (cells : CellDecomposition) {R : Type} [CommRing R] {C D D' : SaturatedFiltration R g} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h : C.EquivariantBasisChanges D 1 Φ) (h' : C.EquivariantBasisChanges D' 1 Ψ) : D.EquivariantBasisChanges D' 1 (Φ.symm.trans Ψ) := by
  have hc := ((cells.order_zero_constant_coeff.base2 R).2 1).2 Φ h.1
  have hc' := ((cells.order_zero_constant_coeff.base2 R).2 1⁻¹).2 Φ.symm hc.1
  refine ⟨by simpa using hc'.2.1 1 Ψ h'.1, ?_⟩
  rw [← h.2, ← h'.2, Subalgebra.map_map]
  congr 1
  ext y
  simp

private lemma not_error_subspace_of_unit_condition (cells : CellDecomposition) (scalingProps : ScaleStepCompatibility) {L : Type} [Field L] {D : SaturatedFiltration L g} (hg : 0 < g)
    (hD : D.IsStandard) (hδ : D.DetectsGeometricGoodReduction fun _ : Unit => 1) : ¬ D.errorSubspace := fun hb =>
  (scalingProps L g D D hg hD).2.2 hδ L (RingHom.id L) ((cells.hBoxAux4 L g D hg hD).2.2.2 L (RingHom.id L) hb)

private lemma exists_coeff_valuation_not_lt_one (maximal : ResiduePowersOfSmallCoordinates) (scalingProps : ScaleStepCompatibility) {L : Type} [Field L]
    {O : ValuationSubring L} (hg : 0 < g) (hs : IsUnit (small g : O)) {D₀ : SaturatedFiltration O g} {D' : SaturatedFiltration L g}
    {Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩} (h₀ : D₀.IsStandard) (hδ : D₀.DetectsGeometricGoodReduction fun _ : Unit => 1) (hV : D'.IsStandard) (hN : D'.MatchedGenerated)
    (hiso : (D₀.map O.subtype).EquivariantBasisChanges D' 1 Φ) : ∃ q ∈ scalingBox g, ¬ O.valuation (D'.c q.1 q.2) < 1 := by
  by_contra h
  push Not at h
  exact (scalingProps O g D₀ D₀ hg h₀).2.2 hδ _ (IsLocalRing.residue O) (maximal L O g D₀ D' Φ hg hs h₀ hV hN hiso h)

private lemma exists_index_of_mem_weighted_indices {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ}
    (hQ : MarkedSystemPresentation g S₀ Q co cell) {q : ℕ × ℤ} (hq : q ∈ scalingBox g) : ∃ p ∈ Q.additional_joint_input_proof, co p = q := by
  have hq' : q ∈ (coordinateBox g : Set (ℕ × ℤ)) := by
    simp only [scalingBox, coordinateBox, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_range] at hq ⊢
    omega
  obtain ⟨p, hp⟩ := hQ.box.1 ▸ hq'
  exact ⟨p, (hQ.box.2.2 p).2 (hp ▸ hq), hp⟩

private lemma exists_form_of_is_point {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ} {cell : Fin Q.r → Finset ℕ}
    (hQ : MarkedSystemPresentation g S₀ Q co cell) {L : Type} [Field L] [CharZero L] {x : Fin Q.N → L} (hx : Q.IsPoint2 x) :
    ∃ C : SaturatedFiltration L g, C.IsForm2 S₀ ∧ C.coordValue3 co = x :=
  (hQ.point L x).1 hx.1

theorem genus_system_box_estimates : GenusBoxEstimatesReduction := by
  intro cells maximal scalingProps local_estimate g S₀ Q co cell hg hQ
  have hwt : ∀ p, Q.wt p = (co p).2 := hQ.box.2.1
  have hcell : ∀ p, co p ∈ coordinateBox g := fun p => by
    have h : co p ∈ Set.range co := Set.mem_range_self p
    rw [hQ.box.1] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hQ.weightEq2.1]
      exact Nat.factorial_pos _
    · have hb := hcell p
      simp only [coordinateBox, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hb
      have h1 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have h2 : 4 * g + 2 ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
      have h3 : (4 * (g : ℤ) + 2) ^ 2 = (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [h3] at hb
      rw [hwt] at hp ⊢
      rw [hQ.weightEq2.1, small, ← Int.natAbs_dvd]
      refine Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (Int.natAbs_pos.mpr hp) ?_)
      generalize (4 * g + 2) ^ 2 = M at h1 h2 hb
      omega
    · rw [hwt]
      have h := (hQ.box.2.2 p).1 hp
      simp only [scalingBox, Finset.mem_product, Finset.mem_Icc] at h
      omega
  · intro L _ _ x hx
    obtain ⟨C, hC, rfl⟩ := exists_form_of_is_point hQ hx
    have hCellProp : C.DetectsGeometricGoodReduction fun _ : Unit => 1 := ((local_estimate g S₀ Q co cell hg hQ L).1 C hC).1.1 hx
    refine ⟨?_, fun p hp => ?_, fun z hz => ?_, fun μ hμ => ?_⟩
    · refine (hQ.forms2 L C hC (Q.base, C.coordValue3 co)).2 ⟨0, C, ?_, rfl⟩
      rw [hQ.cells.1]
      exact form_relation_zero_refl cells hg hC
    · rw [hwt] at hp
      rw [hwt]
      simp only [SaturatedFiltration.coordValue3]
      rcases hp.lt_or_eq with h | h
      · exact Or.inl (hC.2.1 _ _ h)
      · by_cases hj : (co p).1 ∈ C.order_nonpos_and_gap_encard_eq
        · left
          simp [SaturatedFiltration.c, hC.1.zero _ hj]
        · right
          refine ⟨h, ?_⟩
          rw [SaturatedFiltration.c, h, zero_sub]
          simpa using hC.1.coeffSingle _ hj _ hj
    · obtain ⟨b, D, hD, hz⟩ := (hQ.forms2 L C hC z).1 hz
      have hDAux := hD.1.2.1
      obtain ⟨Φ, hΦ, -⟩ := hD.1.2.2.2
      have hCellEst := (scalingProps L g C D hg hC.1).2.1 1 Φ hDAux hΦ hCellProp
      by_contra hNonzero
      push Not at hNonzero
      refine not_error_subspace_of_unit_condition cells scalingProps hg hDAux hCellEst ((cells.hBoxAux4 L g D hg hDAux).2.1 (is_unit_small3 L g).ne_zero hD.2.1 ?_)
      intro q hq
      obtain ⟨p, hp, rfl⟩ := exists_index_of_mem_weighted_indices hQ hq
      rw [← hz] at hNonzero
      exact hNonzero p hp
    · obtain ⟨C', Φ, hCPrime, hPhiSpec, hiso, -, -, hN, hE⟩ :=
        (cells.order_zero_constant_coeff.hReduce L g C hC.1).2.2.2.2.1 (Units.mk0 μ hμ)
      have hRestrict : C'.coordValue3 co = Q.scale_transfer_props μ (C.coordValue3 co) := by
        funext p
        simp only [SaturatedFiltration.coordValue3, System.scale_transfer_props, hPhiSpec.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have hCPrimeForm : C'.IsForm2 S₀ := ⟨hCPrime, hE hC.2.1, hN hC.2.2.1, hPhiSpec.1.trans hC.2.2.2⟩
      have hEst := (scalingProps L g C C' hg hC.1).2.1 _ Φ hCPrime hiso hCellProp
      refine ⟨hRestrict ▸ ((local_estimate g S₀ Q co cell hg hQ L).1 C' hCPrimeForm).1.2 hEst, fun z hz => ?_⟩
      obtain ⟨b, D, hD, hz⟩ := (hQ.forms2 L C hC z).1 hz
      obtain ⟨D', Ψ, hUnit31, hValue2, -⟩ := (cells.order_zero_constant_coeff.hReduce L g D hD.1.2.1).2.2.2.2.1 (Units.mk0 μ hμ)
      obtain ⟨b', hb'⟩ := (scalingProps L g C D hg hC.1).1 _ C' D' _ b hPhiSpec hValue2 hD
      rw [← hRestrict]
      refine (hQ.forms2 L C' hCPrimeForm _).2 ⟨b', D', hb', ?_⟩
      rw [← hz]
      funext p
      simp only [SaturatedFiltration.coordValue3, System.scale_transfer_props, hValue2.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · intro L _ _ x S b hx hS v hvSpec
    obtain ⟨C, hC, rfl⟩ := exists_form_of_is_point hQ hx
    exact hQ.pullback_unique L C S b hC hS v hvSpec
  · intro L _ _ x O hx hW z hz hO hl
    obtain ⟨C, hC, rfl⟩ := exists_form_of_is_point hQ hx
    obtain ⟨b, D, hD, hz2⟩ := (hQ.forms2 L C hC z).1 hz
    rw [hQ.weightEq2.1] at hW
    have hs : IsUnit (small g : O) := is_unit_small_of_valuation_eq_one hW
    have hCoeffMem63 : ∀ p, D.coordValue3 co p ∈ O := by rw [hz2]; exact hO
    obtain ⟨D₀, h₀, hMapEq12, hiff⟩ :=
      (local_estimate g S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.1.2.1 hD.2.1 hD.1.2.2.1 hCoeffMem63
    have hδ₀ := hiff.1 (by rw [hz2]; exact hl)
    refine ⟨?_, fun η hη => ?_⟩
    · obtain ⟨q, hq, hnot⟩ := exists_coeff_valuation_not_lt_one maximal scalingProps hg hs h₀ hδ₀ hD.1.2.1 hD.2.1
        (by rw [hMapEq12]; exact equivariant_basis_changes_refl2 cells D)
      obtain ⟨p, hp, rfl⟩ := exists_index_of_mem_weighted_indices hQ hq
      refine ⟨p, hp, ?_⟩
      rw [← hz2]
      exact le_antisymm ((O.valuation_le_one_iff _).2 (hCoeffMem63 p)) (not_lt.1 hnot)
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
      obtain ⟨D', -, hUnit31, hValue2, -, -, -, hN', -⟩ :=
        (cells.order_zero_constant_coeff.hReduce L g D hD.1.2.1).2.2.2.2.1 (Units.mk0 η hEtaNe)
      obtain ⟨E, Ψ, hExtra, hReduceAux, hPsiIso, -⟩ := (cells.order_zero_constant_coeff.hReduce O g D₀ h₀).2.2.2.2.1 u
      have hCellBound := (scalingProps O g D₀ E hg h₀).2.1 u Ψ hExtra hPsiIso hδ₀
      have hc : D'.coordValue3 co = Q.scale_transfer_props η z.2 := by
        rw [← hz2]
        funext p
        simp only [SaturatedFiltration.coordValue3, System.scale_transfer_props, hValue2.2, hwt, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have hCoordMem : ∀ p, D'.coordValue3 co p ∈ O := fun p => by
        rw [hc]
        refine O.mul_mem _ _ ((O.valuation_le_one_iff _).1 ?_) (hO p)
        rw [map_zpow₀, hη, one_zpow]
      obtain ⟨E', -, hEMap, hEProp⟩ :=
        (local_estimate g S₀ Q co cell hg hQ L).2.2 O D' z.1 hs hUnit31 (hN' hD.2.1) (hValue2.1.trans hD.1.2.2.1) hCoordMem
      have hMapEq : E.map O.subtype = D' := by
        refine ext_of_gaps_and_coeffs2 ?_ fun j w => ?_
        · rw [hValue2.1, ← hMapEq12]
          exact hReduceAux.1
        · rw [map_c6, hReduceAux.2, map_mul, hPowEq, ← map_c6, hMapEq12, hValue2.2, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have hEq : E' = E := map_injective9 (ρ := O.subtype) Subtype.val_injective (hEMap.trans hMapEq.symm)
      rw [hEq] at hEProp
      rw [← hc]
      exact hEProp.2 hCellBound
  · rintro L _ _ x O hx hOSpec ⟨z, hz, hO, hl⟩ z' hz'
    obtain ⟨C, hC, rfl⟩ := exists_form_of_is_point hQ hx
    obtain ⟨b, D, hD, hz2⟩ := (hQ.forms2 L C hC z).1 hz
    obtain ⟨b', D', hD', hDSpec⟩ := (hQ.forms2 L C hC z').1 hz'
    have hs : IsUnit (small g : O) := is_unit_small_of_rat_mem hOSpec
    have hCoeffMem63 : ∀ p, D.coordValue3 co p ∈ O := by rw [hz2]; exact hO
    obtain ⟨D₀, h₀, hMapEq12, hiff⟩ :=
      (local_estimate g S₀ Q co cell hg hQ L).2.2 O D z.1 hs hD.1.2.1 hD.2.1 hD.1.2.2.1 hCoeffMem63
    have hδ₀ := hiff.1 (by rw [hz2]; exact hl)
    obtain ⟨Φ, hΦ, -⟩ := hD.1.2.2.2
    obtain ⟨Ψ, hΨ, -⟩ := hD'.1.2.2.2
    obtain ⟨q, hq, hnot⟩ := exists_coeff_valuation_not_lt_one maximal scalingProps hg hs h₀ hδ₀ hD'.1.2.1 hD'.2.1
      (by rw [hMapEq12]; exact equivariant_basis_changes_symm_trans cells hΦ hΨ)
    obtain ⟨p, hp, rfl⟩ := exists_index_of_mem_weighted_indices hQ hq
    refine ⟨p, hp, ?_⟩
    rw [one_zpow, map_one, ← hDSpec]
    exact not_lt.1 hnot

end ArithmeticCore.MilnorWood2.Genus2.Scheme2
