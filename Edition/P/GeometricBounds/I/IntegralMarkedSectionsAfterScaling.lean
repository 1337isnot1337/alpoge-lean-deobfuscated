/- Reading edition
Shows that forgetting markings preserves completeness of section families and uses this to
obtain an integral marked section after scaling over a discrete valuation ring.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2
open Genus2

private theorem filtration_ext_of_gaps_and_coeff2 {R : Type} [CommRing R] {g : ℕ} {C C' : SaturatedFiltration R g} (h₁ : C.order_nonpos_and_gap_encard_eq = C'.order_nonpos_and_gap_encard_eq)
    (h₂ : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  obtain ⟨S, f⟩ := C
  obtain ⟨S', f'⟩ := C'
  dsimp only at h₁
  subst h₁
  congr
  funext j
  ext m
  simpa [SaturatedFiltration.c] using h₂ j (m + j)

private theorem marked_model_ext2 {R : Type} [CommRing R] {g n : ℕ} {M M' : PointedFiltration R g n}
    (h₁ : M.toSaturatedFiltration = M'.toSaturatedFiltration) (h₂ : M.val = M'.val) : M = M' := by
  obtain ⟨C, v⟩ := M
  obtain ⟨C', v'⟩ := M'
  dsimp only at h₁ h₂
  subst h₁ h₂
  rfl

private theorem complete_section_family_forget_marks (hStructure4 : MarkedBasisChangeProperties) {K ι : Type} [Field K] {g n : ℕ} (M : PointedFiltration K g n)
    (M' : ι → PointedFiltration K g n) (hg : 0 < g) (hs : IsUnit (small g : K)) (hM : M.IsStandard) (h : M.IsCompleteSectionFamily M') :
    M.toSaturatedFiltration.IsCompleteSectionFamily fun a => (M' a).toSaturatedFiltration := by
  refine ⟨fun a => ?_, fun L _ ρ S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := h.1 a
    exact ⟨b, hb.1⟩
  · obtain ⟨hBase, -, -⟩ := (hStructure4 K g n M hg hM).2.2.2.2.2.2 L ρ
    have hsL : IsUnit (small g : L) := by simpa using hs.map ρ
    obtain ⟨p, hp, -⟩ := (hStructure4 L g n (M.map ρ) hg hBase).2.2.2.2.2.1 hsL S b D hD
    obtain ⟨a, ha⟩ := h.2 L ρ S b _ hp
    exact ⟨a, congrArg PointedFiltration.toSaturatedFiltration ha⟩

theorem integral_section_after_scaling : IntegralSectionScalingReduction := by
  intro hFieldInputs hCellsInput hStructure4 O K ι _ _ _ _ _ _ g n M M' D μ Φ hg hs hM hSlashHolo hD hiso
  have hsK : IsUnit (small g : K) := by simpa using hs.map (algebraMap O K)
  obtain ⟨a, Dc, Ψ, hCellsSpec, hCellsBound, hΨ, -⟩ := hFieldInputs.cells.exists_dominated_localRing O K ι g M.toSaturatedFiltration (fun a => (M' a).toSaturatedFiltration)
    D.toSaturatedFiltration μ Φ hg hs hM.1 (complete_section_family_forget_marks hStructure4 M M' hg hsK hM hSlashHolo) hD.1 hiso.1
  choose p hp using fun i =>
    (((hCellsInput O g D.toSaturatedFiltration hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.2 Dc 1 Ψ hCellsSpec hΨ).1.exists
  let D' : PointedFiltration O g n := ⟨Dc, p⟩
  have hD' : D'.IsStandard := ⟨hCellsSpec, fun i => (hp i).1⟩
  have hRel : D.EquivariantBasisChanges D' 1 Ψ := ⟨hΨ, fun i j => (hp i).2 j⟩
  refine ⟨a, D', Ψ, hD', ?_, hRel⟩
  obtain ⟨hDFirst, -, hDLast⟩ := (hStructure4 O g n D hg hD).2.2.2.2.2.2 K (algebraMap O K)
  obtain ⟨Φ₁, hΦ₁⟩ := hDLast D' 1 Ψ hD' hRel
  rw [map_one] at hΦ₁
  obtain ⟨hDPrimeFirst, -, -⟩ := (hStructure4 O g n D' hg hD').2.2.2.2.2.2 K (algebraMap O K)
  have hPhiOneSpec := ((hStructure4 K g n M hg hM).2.2.2.1 _ μ Φ hDFirst hiso).2.2.2 _ 1 Φ₁ hDPrimeFirst hΦ₁
  rw [mul_one] at hPhiOneSpec
  obtain ⟨b, -, hBMap, hPhiEq, hBLast, -⟩ := hSlashHolo.1 a
  obtain ⟨N, Φ₂, hN, hsN, hΦ₂, -⟩ := (hStructure4 K g n (M' a) hg hBMap).2.1 μ
  have hMN := ((hStructure4 K g n M hg hM).2.2.2.1 _ 1 hPhiEq hBMap hBLast).2.2.2 N μ Φ₂ hN hΦ₂
  rw [one_mul] at hMN
  have hc : N.toSaturatedFiltration = (D'.map (algebraMap O K)).toSaturatedFiltration := by
    refine filtration_ext_of_gaps_and_coeff2 (hsN.1.trans hCellsBound.1.symm) fun j w => ?_
    have := hsN.2 (Sum.inl (j, w))
    simp only [PointedFiltration.coordinate9, Sum.elim_inl, PointedFiltrationCoord.lossWeight] at this
    rw [this]
    exact (hCellsBound.2 j w).symm
  have hMRel : M.toSaturatedFiltration.EquivariantBasisChanges (D'.map (algebraMap O K)).toSaturatedFiltration μ (hPhiEq.trans Φ₂) := hc ▸ hMN.1
  have hΘ := (hFieldInputs.cells.hNormalFormData K g M.toSaturatedFiltration μ hM.1).1 _ _ _ hg hsK.ne_zero hMRel hPhiOneSpec.1
  have hValEq : N.val = (D'.map (algebraMap O K)).val := by
    funext i
    have hu := (((hCellsInput K g M.toSaturatedFiltration hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 _ μ _ hDPrimeFirst.1 hPhiOneSpec.1).1
    refine hu.unique ⟨hc ▸ hN.2 i, fun j => ?_⟩ ⟨hDPrimeFirst.2 i, hPhiOneSpec.2 i⟩
    rw [← hΘ]
    exact hMN.2 i j
  rw [← marked_model_ext2 hc hValEq]
  exact hsN

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
