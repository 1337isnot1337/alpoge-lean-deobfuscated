/- Reading edition
Proves uniqueness of scaled filtrations, transfer of good-reduction detection across basis
changes, and that a standard filtration detecting good reduction stays nondegenerate over
every field, assembling the system scaling properties.
-/

import P.GeometricBounds.A.AuxiliaryReductionStatements

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace ArithmeticCore.MilnorWood2.Genus2.Scheme2
open LaurentFiltrations

variable {R : Type} [CommRing R] {g : ℕ}

private lemma SaturatedFiltration.IsWeightedScaling.unique2 {C C' C'' : SaturatedFiltration R g} {μ : Rˣ} (h' : C.IsWeightedScaling μ C')
    (h'' : C.IsWeightedScaling μ C'') : C' = C'' := by
  obtain ⟨G', f'⟩ := C'
  obtain ⟨G'', f''⟩ := C''
  obtain ⟨hg', hc'⟩ := h'
  obtain ⟨hFPrime, hFDoublePrime⟩ := h''
  have hf : f' = f'' := by
    funext j
    ext n
    have h1 := hc' j (n + j)
    have h2 := hFDoublePrime j (n + j)
    simp only [SaturatedFiltration.c, add_sub_cancel_right] at h1 h2
    rw [h1, h2]
  simp only at hg' hFPrime
  subst hf
  rw [hg', hFPrime]

private lemma SaturatedFiltration.EquivariantBasisChanges.unit_condition (cells : CellDecomposition) {C D : SaturatedFiltration R g} (hC : C.IsStandard) (hD : D.IsStandard)
    {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.EquivariantBasisChanges D μ Φ) (hd : C.DetectsGeometricGoodReduction fun _ : Unit => (1 : R)) :
    D.DetectsGeometricGoodReduction fun _ : Unit => (1 : R) := by
  intro L _ _ ρ
  refine ⟨fun _ => ?_, fun _ => ⟨(), by simp⟩⟩
  obtain ⟨Φ', hPhiIso, hcomm⟩ := (((cells.order_zero_constant_coeff.base2 R).2 μ).2 Φ hiso.1).2.2.1 L ρ
  have hResult := ((cells.order_zero_constant_coeff.hReduce R g C hC).2.2.2.2.2.1 L ρ).2.2.2.2 D μ Φ Φ' hD hiso hPhiIso hcomm
  have hic : IsIntegrallyClosed (C.map ρ).ring := (hd L ρ).1 ⟨(), by simp⟩
  rw [← hResult.2]
  exact IsIntegrallyClosed.of_equiv (AlgEquiv.subalgebraMap Φ' (C.map ρ).ring).toRingEquiv

private lemma SaturatedFiltration.map_map2 {R' R'' : Type} [CommRing R'] [CommRing R''] (C : SaturatedFiltration R g) (ρ : R →+* R')
    (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [SaturatedFiltration.map, SaturatedFiltration.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map]

private lemma SaturatedFiltration.map_not_degenerate_of_detects_one (cells : CellDecomposition) {C : SaturatedFiltration R g} (hg : 0 < g) (hC : C.IsStandard)
    (hd : C.DetectsGeometricGoodReduction fun _ : Unit => (1 : R)) (L : Type) [Field L] (ρ : R →+* L) : ¬ (C.map ρ).errorSubspace := by
  intro hL
  let ι : L →+* AlgebraicClosure L := algebraMap L (AlgebraicClosure L)
  have hMapProp : (C.map ρ).IsStandard := ((cells.order_zero_constant_coeff.hReduce R g C hC).2.2.2.2.2.1 L ρ).1
  have hv' : (C.map (ι.comp ρ)).IsStandard :=
    ((cells.order_zero_constant_coeff.hReduce R g C hC).2.2.2.2.2.1 _ (ι.comp ρ)).1
  have hMapClosure : (C.map (ι.comp ρ)).errorSubspace := by
    rw [← SaturatedFiltration.map_map2]
    exact (cells.hBoxAux4 L g (C.map ρ) hg hMapProp).2.2.2 _ ι hL
  have hic : IsIntegrallyClosed (C.map (ι.comp ρ)).ring := (hd _ (ι.comp ρ)).1 ⟨(), by simp⟩
  exact (cells.hBoxAux4 _ g _ hg hv').1 hMapClosure hic

private lemma SaturatedFiltration.IsGlobalSection.exists_of_scale_constraints (cells : CellDecomposition) {C D C' D' : SaturatedFiltration R g} (hC : C.IsStandard) {μ : Rˣ}
    {S : Finset ℕ} {b : Fin (2 * g) → R} (hC' : C.IsWeightedScaling μ C') (hD' : D.IsWeightedScaling μ D')
    (hs : C.IsGlobalSection S b D) : ∃ b', C'.IsGlobalSection S b' D' := by
  obtain ⟨⟨hBaseCoordNeZero, hDSpec, hDLe, Φ, hiso, hPairingNeg⟩, hN, hJac⟩ := hs
  obtain ⟨C₁, hResidueChart, -, hC₁, hIso, hC1Aux, -, -, -⟩ := (cells.order_zero_constant_coeff.hReduce R g C hC).2.2.2.2.1 μ
  obtain ⟨D₁, hDiff, hDProperty, hDBound, hDAux, hDeriv, hDerivEq, hND, -⟩ :=
    (cells.order_zero_constant_coeff.hReduce R g D hDSpec).2.2.2.2.1 μ
  obtain rfl := SaturatedFiltration.IsWeightedScaling.unique2 hC' hC₁
  obtain rfl := SaturatedFiltration.IsWeightedScaling.unique2 hD' hDBound
  have hSymmData := cells.order_zero_constant_coeff.base2 R
  have hsymm := ((hSymmData.2 μ).2 hResidueChart hIso.1).1
  have h1 := ((hSymmData.2 1).2 Φ hiso.1).2.1 μ hDiff hDAux.1
  have h2 := ((hSymmData.2 μ⁻¹).2 hResidueChart.symm hsymm).2.1 _ _ h1
  rw [one_mul, inv_mul_cancel] at h2
  have hSmulComm : ∀ (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (y : R⸨X⸩), Ψ (r • y) = r • Ψ y := fun Ψ r y => by
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
    congr 1
    have h : (algebraMap R R⸨X⸩ r) = HahnSeries.C r := by
      rw [HahnSeries.algebraMap_apply']
      simp
    rw [← h]
    exact Ψ.commutes r
  have hf : ∀ j, C'.f j = (μ : R) ^ j • hResidueChart (C.f j) := by
    intro j
    ext n
    have h := hC'.2 j (n + j)
    simp only [SaturatedFiltration.c, add_sub_cancel_right] at h
    rw [h, HahnSeries.coeff_smul, hC1Aux, smul_eq_mul, zpow_add, zpow_natCast, Units.val_mul,
      Units.val_pow_eq_pow_val]
    ring
  have hEvalScale : C'.subst_computed_inputs (fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      (μ : R) ^ (2 * g) • hResidueChart (C.subst_computed_inputs b) := by
    simp only [SaturatedFiltration.subst_computed_inputs, hf, map_add, map_sum, hSmulComm, smul_add, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h.2.le]
  refine ⟨fun h => (μ : R) ^ (2 * g - h.1) * b h,
    ⟨⟨fun h hh => ?_, hDProperty, ?_, hResidueChart.symm.trans (Φ.trans hDiff), ⟨h2, ?_⟩, ?_⟩, hND hN, ?_⟩⟩
  · simp [hBaseCoordNeZero h (hC'.1 ▸ hh)]
  · rw [hD'.1, hDLe]
  · rw [← hDAux.2, ← hiso.2, ← hIso.2, Subalgebra.map_map, Subalgebra.map_map]
    congr 1
    ext y
    simp
  · rw [hEvalScale, AlgEquiv.trans_apply, AlgEquiv.trans_apply, hSmulComm, AlgEquiv.symm_apply_apply,
      hSmulComm, hPairingNeg, hSmulComm]
    ext n
    rw [HahnSeries.coeff_smul, hDeriv, smul_eq_mul, HahnSeries.coeff_single]
    split_ifs with hn
    · subst hn
      rw [mul_one, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast,
        mul_inv_cancel, Units.val_one]
    · simp
  · rw [hDerivEq]
    exact hJac

theorem form_relation_scaling_compatibility : SystemScalingFromCells := by
  intro cells R _ g C D hg hC
  exact ⟨fun _ _ _ _ _ hC' hD' hs => SaturatedFiltration.IsGlobalSection.exists_of_scale_constraints cells hC hC' hD' hs,
    fun _ _ hD hiso hd => SaturatedFiltration.EquivariantBasisChanges.unit_condition cells hC hD hiso hd,
    fun hd L _ ρ => SaturatedFiltration.map_not_degenerate_of_detects_one cells hg hC hd L ρ⟩

end ArithmeticCore.MilnorWood2.Genus2.Scheme2
