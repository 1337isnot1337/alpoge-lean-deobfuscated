/- Reading edition
Combines truncated coefficient integrality, marked value bounds and basis changes to
obtain a standard marked model over a discrete valuation ring with the prescribed scaling.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2.ScaledIntegralMarkedModels
open Genus2
open HahnSeries (single)

private theorem exists_integral_multiple_of_low_basis (hS : LaurentFiltrations.FiltrationProperties) {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g : ℕ} (hg : 0 < g) (hUnit25 : IsUnit (small g : O)) {E : SaturatedFiltration K g} (hE : E.IsStandard)
    {z : ℕ → K⸨X⸩} (hz : IsNormalizedGenerators g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), LowCoeffsIn ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j))
    (h : ℕ) (hh : h < 2 * g) : ∃ a ≠ (0 : K), SupportedIn ((algebraMap O K).range : Set K) (a • E.f h) := by
  classical
  have hSmallUnitRange : IsUnit (small g : (algebraMap O K).range) := by
    simpa using hUnit25.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E hg hSmallUnitRange hE).1 z hz hzw
  by_cases hMem162 : h ∈ E.order_nonpos_and_gap_encard_eq
  · refine ⟨1, one_ne_zero, fun n => ?_⟩
    rw [hE.zero h hMem162, smul_zero, HahnSeries.coeff_zero]
    exact Subring.zero_mem _
  · obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors O)
      ((Finset.range (2 * g * (2 * g + 1) + 1)).image fun w : ℕ => (E.f h).coeff ((w : ℤ) - (2 * g : ℕ)))
    have hMapBNeZero : algebraMap O K (b : O) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    refine ⟨algebraMap O K (b : O), hMapBNeZero, ?_⟩
    have hmem : E.f h ∈ E.ring := Algebra.subset_adjoin (Set.mem_range_self h)
    refine hgen.2 _ (smul_mem_laurent_subalgebra _ _ hmem) ?_ ?_
    · intro n hn
      rw [HahnSeries.coeff_smul]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
      have hm : m ∉ E.order_nonpos_and_gap_encard_eq := fun hm => by
        have := (hE.range m hm).2
        omega
      rw [hE.coeffSingle h hMem162 m hm]
      simp [show m ≠ h by omega]
    · intro w hw
      rw [HahnSeries.coeff_smul]
      obtain ⟨x, hx⟩ := hb _ (Finset.mem_image.2 ⟨w, Finset.mem_range.2 (by omega), rfl⟩)
      refine ⟨x, ?_⟩
      rw [hx, Algebra.smul_def]
      rfl


private theorem value_single_one {R : Type} [CommRing R] (p : ℕ → R) (k : ℕ) :
    nonpositiveCoeffPairing p (single (-(k : ℤ)) 1) = p k := by
  unfold nonpositiveCoeffPairing
  rw [finsum_eq_single _ k]
  · simp
  · intro l hl
    rw [HahnSeries.coeff_single_of_ne (by omega), zero_mul]

private theorem scale_unique2 {R : Type} [CommRing R] {g : ℕ} {C C' C'' : SaturatedFiltration R g} {μ : Rˣ}
    (h' : C.IsWeightedScaling μ C') (h'' : C.IsWeightedScaling μ C'') : C' = C'' := by
  cases C' with
  | mk G' f' =>
  cases C'' with
  | mk G'' f'' =>
  obtain ⟨rfl, h1⟩ := h'
  obtain ⟨rfl, h2⟩ := h''
  congr 1
  funext j
  ext n
  have a := h1 j (n + j)
  have b := h2 j (n + j)
  simp only [SaturatedFiltration.c, add_sub_cancel_right] at a b
  rw [a, b]


theorem scaled_model_of_integral_truncations (field_arithmetic_inputs : StepBoundInputs) (pointEval2 : PointEvaluationProperties2) (hInitial13 : PointDescentOfIntegralMonicPoleValue)
    (hStructure4 : MarkedBasisChangeProperties) (hStructureAux3 : IntegralSectionAfterScaling)
    {O K ι : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g n : ℕ} (hg : 0 < g) (hUnit25 : IsUnit (small g : O)) {M : PointedFiltration K g n}
    {M' : ι → PointedFiltration K g n} (hM : M.IsStandard) (hCompat76 : M.IsCompleteSectionFamily M') {E : PointedFiltration K g n} (hE : E.IsStandard) {ν : Kˣ}
    {Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩} (hΦ : M.EquivariantBasisChanges E ν Φ) {z : ℕ → K⸨X⸩} (hz : IsNormalizedGenerators g E.ring z)
    (hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), LowCoeffsIn ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (z j))
    (hValEq14 : ∀ i, E.val i (2 * g) ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : PointedFiltration O g n), D.IsStandard ∧ (M' a).IsWeightedScaling ν (D.map (algebraMap O K)) := by
  classical
  have hS := field_arithmetic_inputs.cells.order_zero_constant_coeff
  have hSmallUnitRange : IsUnit (small g : (algebraMap O K).range) := by
    simpa using hUnit25.map (algebraMap O K).rangeRestrict
  have hgen := (hS.generate K (algebraMap O K).range g E.toSaturatedFiltration hg hSmallUnitRange hE.1).1 z hz hzw
  obtain ⟨D₀, hD0Prop, hD0Bound, -⟩ := field_arithmetic_inputs.cells.model O K g E.toSaturatedFiltration hg hE.1
    (fun j hj => by
      have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
      exact ⟨z j, (hz.2 j hj').1, (hz.2 j hj').2, hgen.1 j hj'⟩)
    (fun h hh => exists_integral_multiple_of_low_basis hS hg hUnit25 hE.1 hz hzw h hh)
  have hStdMap : (D₀.map (algebraMap O K)).IsStandard :=
    ((hS.hReduce O g D₀ hD0Prop).2.2.2.2.2.1 K (algebraMap O K)).1
  have hiso : E.toSaturatedFiltration.EquivariantBasisChanges (D₀.map (algebraMap O K)) 1 AlgEquiv.refl := by
    refine ⟨(hS.base2 K).1, ?_⟩
    rw [hD0Bound]
    exact Subalgebra.map_id _
  have h2g : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have hLiftP : ∀ i, ∃ p₀ : ℕ → O, IsPoint2 D₀ p₀ ∧
      ∀ j, E.val i j = nonpositiveCoeffPairing (algebraMap O K ∘ p₀) ((AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) (E.f j)) := by
    intro i
    have hPL := (pointEval2 K g E.toSaturatedFiltration hE.1).2 (E.val i) (hE.2 i)
    obtain ⟨⟨p', ⟨hp', hpPrimeAux⟩, -⟩, hIntegral91⟩ := hPL.2.2.2.2.2 _ 1 AlgEquiv.refl hStdMap hiso
    have hLastValue : p' (2 * g) = E.val i (2 * g) := by
      have h := hIntegral91 p' hp' hpPrimeAux (z (2 * g)) (hz.2 (2 * g) h2g).1
      rw [hz.1] at h
      change _ = nonpositiveCoeffPairing p' (single (-((2 * g : ℕ) : ℤ)) 1) at h
      rw [value_single_one, value_single_one] at h
      exact h.symm
    have hmonic : IsMonicPole (2 * g) (D₀.f (2 * g)) := (hS.hReduce O g D₀ hD0Prop).2.1 (2 * g) le_rfl
    have hValRange : nonpositiveCoeffPairing p' ((D₀.f (2 * g)).map (algebraMap O K)) ∈ (algebraMap O K).range := by
      have h := ((pointEval2 K g _ hStdMap).2 p' hp').2.1 (2 * g)
      change nonpositiveCoeffPairing p' ((D₀.map (algebraMap O K)).f (2 * g)) ∈ _
      rw [h, hLastValue]
      exact hValEq14 i
    obtain ⟨p₀, hp₀, hpInitial⟩ := hInitial13 O K g (2 * g) D₀ p' (D₀.f (2 * g)) hD0Prop hp' (by omega)
      (Algebra.subset_adjoin ⟨_, rfl⟩) hmonic hValRange
    exact ⟨p₀, hp₀, fun j => by rw [hpInitial]; exact hpPrimeAux j⟩
  choose P hP hPe using hLiftP
  let D : PointedFiltration O g n := ⟨D₀, P⟩
  have hDStd : D.IsStandard := ⟨hD0Prop, hP⟩
  have hDMapStd : (D.map (algebraMap O K)).IsStandard := ((hStructure4 O g n D hg hDStd).2.2.2.2.2.2 K (algebraMap O K)).1
  have hIso : E.EquivariantBasisChanges (D.map (algebraMap O K)) 1 AlgEquiv.refl := ⟨hiso, hPe⟩
  have hIso2 := ((hStructure4 K g n M hg hM).2.2.2.1 E ν Φ hE hΦ).2.2.2 _ 1 AlgEquiv.refl hDMapStd hIso
  rw [mul_one] at hIso2
  obtain ⟨a, D', -, hD', hs, -⟩ := hStructureAux3 O K ι g n M M' D ν _ hg hUnit25 hM hCompat76 hDStd hIso2
  exact ⟨a, D', hD', hs⟩

theorem scaled_model_of_weighted_integrality (field_arithmetic_inputs : StepBoundInputs) (pointEval2 : PointEvaluationProperties2) (hInitial13 : PointDescentOfIntegralMonicPoleValue)
    (hStructure4 : MarkedBasisChangeProperties) (hStructureAux3 : IntegralSectionAfterScaling)
    {O K ι : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] {g n : ℕ} (hg : 0 < g) (hUnit25 : IsUnit (small g : O)) {M : PointedFiltration K g n}
    {M' : ι → PointedFiltration K g n} {μ : Kˣ} (hM : M.IsStandard) (hCompat76 : M.IsCompleteSectionFamily M') (a₀ : ι)
    (ha₀ : ∀ p ∈ scalingBox g n, (μ : K) ^ p.lossWeight * (M' a₀).coordinate9 p ∈ (algebraMap O K).range) :
    ∃ (a : ι) (D : PointedFiltration O g n) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), D.IsStandard ∧ (M' a).IsWeightedScaling μ (D.map (algebraMap O K)) ∧
      M.EquivariantBasisChanges (D.map (algebraMap O K)) μ Φ := by
  have hS := field_arithmetic_inputs.cells.order_zero_constant_coeff
  obtain ⟨b, ⟨hcs, hbSpec, Φ₁, hΦ₁, -⟩⟩ := hCompat76.1 a₀
  obtain ⟨E, Φ₂, hEStruct, hSpecialized, hEIndep, -⟩ := (hStructure4 K g n (M' a₀) hg hbSpec).2.1 μ
  obtain ⟨E', -, -, hEPrime, -, -, -, hReductionAux5, -⟩ := (hS.hReduce K g (M' a₀).toSaturatedFiltration hbSpec.1).2.2.2.2.1 μ
  have hRefine : (M' a₀).toSaturatedFiltration.IsWeightedScaling μ E.toSaturatedFiltration := ⟨hSpecialized.1, fun j w => hSpecialized.2 (Sum.inl (j, w))⟩
  have hEStd : E.toSaturatedFiltration.MatchedGenerated := by
    rw [scale_unique2 hRefine hEPrime]
    exact hReductionAux5 hcs.2.1
  have hReduce2 := hS.hReduce K g E.toSaturatedFiltration hEStruct.1
  have hchain : IsNormalizedGenerators g E.ring E.f :=
    ⟨hEStd.1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, hReduce2.2.1 j (Set.mem_Icc.1 hj).1⟩⟩
  have hzw : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
      LowCoeffsIn ((algebraMap O K).range : Set K) j ((4 * g + 2) ^ 2) (E.f j) := by
    intro j hj w hw
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have := (hReduce2.2.1 j (Set.mem_Icc.1 hj).1).1
      simp only [Nat.cast_zero, zero_sub]
      rw [this]
      exact Subring.one_mem _
    · have hmem : (Sum.inl (j, (w : ℤ)) : PointedFiltrationCoord n) ∈ scalingBox g n := by
        rw [scalingBox, Finset.inl_mem_disjSum, Genus2.scalingBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨Set.mem_Icc.1 hj, by dsimp only; omega, by dsimp only; exact_mod_cast hw⟩
      have h1 : E.c j (w : ℤ) = _ := hSpecialized.2 (Sum.inl (j, (w : ℤ)))
      have h2 := ha₀ _ hmem
      change E.c j (w : ℤ) ∈ _
      rw [h1, Units.val_zpow_eq_zpow_val]
      exact h2
  have hIntegral91 : ∀ i, E.val i (2 * g) ∈ (algebraMap O K).range := by
    intro i
    have hmem : (Sum.inr (i, 2 * g) : PointedFiltrationCoord n) ∈ scalingBox g n := by
      rw [scalingBox, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc]
      exact ⟨Finset.mem_univ _, le_rfl, by omega⟩
    have h1 : E.val i (2 * g) = _ := hSpecialized.2 (Sum.inr (i, 2 * g))
    rw [h1, Units.val_zpow_eq_zpow_val]
    exact ha₀ _ hmem
  have hTrans := ((hStructure4 K g n M hg hM).2.2.2.1 (M' a₀) 1 Φ₁ hbSpec hΦ₁).2.2.2 E μ Φ₂ hEStruct hEIndep
  rw [one_mul] at hTrans
  obtain ⟨a, D, hD, hDs⟩ := scaled_model_of_integral_truncations field_arithmetic_inputs pointEval2 hInitial13 hStructure4 hStructureAux3 hg hUnit25
    hM hCompat76 hEStruct hTrans hchain hzw hIntegral91
  obtain ⟨b', ⟨-, hv', Φ₃, hΦ₃, -⟩⟩ := hCompat76.1 a
  obtain ⟨M'', hMStruct, hStructureAux4, hMSpec, hMAux, -⟩ := (hStructure4 K g n (M' a) hg hv').2.1 μ
  have heq : M'' = D.map (algebraMap O K) := (hStructure4 K g n (M' a) hg hv').2.2.1 μ _ _ hMSpec hDs
  subst heq
  have hIso2 := ((hStructure4 K g n M hg hM).2.2.2.1 (M' a) 1 Φ₃ hv' hΦ₃).2.2.2 _ μ hMStruct hStructureAux4 hMAux
  rw [one_mul] at hIso2
  exact ⟨a, D, _, hD, hDs, hIso2⟩

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2.ScaledIntegralMarkedModels
