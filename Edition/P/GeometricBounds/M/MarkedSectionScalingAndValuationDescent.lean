/- Reading edition
Combines integral root lifting and scaled section existence with fraction field extensions
and descent of maximal ideal membership to establish marked section and scaling
properties.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies
import P.GeometricBounds.M.MarkedFamilyExtensionAndBaseChange
import P.GeometricBounds.S.ScaledIntegralMarkedModels
import P.GeometricBounds.M.MarkedMonomialReductionLift
import P.GeometricBounds.R.RamifiedMarkedGeneratorIntegrality

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2
open Genus2 MarkedFamilies ScaledIntegralMarkedModels MarkedMonomialLift RamifiedMarkedIntegrality

private theorem coordinate_map7 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : PointedFiltration R g n) (ρ : R →+* R')
    (p : PointedFiltrationCoord n) : (M.map ρ).coordinate9 p = ρ (M.coordinate9 p) := by
  rcases p with p | p <;> rfl

private theorem one_le_weight_of_mem {g n : ℕ} (hg : 0 < g) {p : PointedFiltrationCoord n} (hp : p ∈ scalingBox g n) : 1 ≤ p.lossWeight := by
  rcases p with p | p
  · rw [scalingBox, Finset.inl_mem_disjSum, Genus2.scalingBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    exact hp.2.1
  · rw [scalingBox, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc] at hp
    change (1 : ℤ) ≤ (p.2 : ℤ)
    have := hp.2.1
    omega

private theorem exists_fraction_field_extension {O K O' : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] [CommRing O'] [IsDomain O'] (ρ : O →+* O') (hρ : Function.Injective ρ) :
    ∃ ringHom3 : K →+* FractionRing O', ∀ o, ringHom3 (algebraMap O K o) = algebraMap O' (FractionRing O') (ρ o) := by
  exact ⟨IsLocalization.map (M := nonZeroDivisors O) (T := nonZeroDivisors O') (FractionRing O') ρ
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ρ hρ), fun o => IsLocalization.map_eq _ _⟩

private theorem maximal_ideal_mem_of_fraction_map {O K O' K' : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Field K'] [Algebra O' K'] [IsFractionRing O' K'] (ρ : O →+* O')
    (ringHom3 : K →+* K') (hcomm : ∀ o, ringHom3 (algebraMap O K o) = algebraMap O' K' (ρ o)) {x : K}
    (hx : ringHom3 x ∈ algebraMap O' K' '' (maximalIdeal O' : Set O')) : x ∈ algebraMap O K '' (maximalIdeal O : Set O) := by
  by_cases hx0 : x = 0
  · exact ⟨0, Ideal.zero_mem _, by rw [hx0, map_zero]⟩
  obtain ⟨p, hp, hpx⟩ := hx
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨o, ho⟩ | ⟨o, ho⟩
  · refine ⟨o, ?_, ho⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rw [← ho, hcomm] at hpx
    rw [IsFractionRing.injective O' K' hpx] at hp
    exact (IsLocalRing.mem_maximalIdeal _).1 hp (hu.map ρ)
  · exfalso
    have h1 : algebraMap O' K' (p * ρ o) = algebraMap O' K' 1 := by
      rw [map_mul, hpx, ← hcomm, ho, ← map_mul, mul_inv_cancel₀ hx0, map_one, map_one]
    have h2 := IsFractionRing.injective O' K' h1
    have hu : IsUnit p := ⟨⟨p, ρ o, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).1 hp hu


theorem marked_section_and_scaling_properties : MarkedSectionAndScalingReduction := by
  intro fieldInputs modelMetric hInitial13 hStructure hStructureAux3
  refine ⟨fun R ι _ g n M C' hg hUnit25 hM hCompat76 => exists_markings_for_filtration_family fieldInputs modelMetric M C' hg hUnit25 hM hCompat76,
    ?_⟩
  intro O K ι _ _ _ _ _ _ g n M M' μ hg hUnit25 hM hCompat76 hint hIntAux
  obtain ⟨a₀, ha₀⟩ := hint
  obtain ⟨a, D, Φ, hD, hDs, hBound⟩ :=
    scaled_model_of_weighted_integrality fieldInputs modelMetric hInitial13 hStructure hStructureAux3 hg hUnit25 hM hCompat76 a₀ ha₀
  by_contra hno
  have hResDProp : (D.map (residue O)).errorSubspace := by
    by_contra hnb
    exact hno ⟨a, D, hD, hDs, hnb⟩
  obtain ⟨Ψ, y, L, hΨ, hy, hMarked, hL, hL2, hRest2⟩ := exists_marked_monomial_lift fieldInputs modelMetric hg hUnit25 hD hResDProp
  obtain ⟨O', _, _, _, ρ, hρ, hle⟩ := (fieldInputs.cells.extensions O).2 ((4 * g + 2) ^ 2)
  obtain ⟨ringHom3, hcomm⟩ := exists_fraction_field_extension (K := K) ρ hρ
  obtain ⟨π, ν, E, Θ, hπ, hNu, hE, hDE, ⟨z, hz, hzw⟩, hRest⟩ :=
    integral_marked_data_of_ramification fieldInputs modelMetric hD ρ hle hΨ hy hMarked hL hL2 hRest2
  have hSmallUnit : IsUnit (small g : O') := by simpa using hUnit25.map ρ
  have hDisc : (D.map (algebraMap O K)).IsStandard := ((hStructure O g n D hg hD).2.2.2.2.2.2 K (algebraMap O K)).1
  have hStructK := (hStructure K g n M hg hM).2.2.2.2.2.2 _ ringHom3
  obtain ⟨Φ', hPhi⟩ := hStructK.2.2 _ μ Φ hDisc hBound
  have hMapDComp : (D.map (algebraMap O K)).map ringHom3 = D.map ((algebraMap O' (FractionRing O')).comp ρ) := by
    have h : ringHom3.comp (algebraMap O K) = (algebraMap O' (FractionRing O')).comp ρ := RingHom.ext hcomm
    rw [← h]
    rfl
  rw [hMapDComp] at hPhi
  have hMapProp : (D.map ((algebraMap O' (FractionRing O')).comp ρ)).IsStandard :=
    ((hStructure O g n D hg hD).2.2.2.2.2.2 _ _).1
  have hCE := ((hStructure _ g n (M.map ringHom3) hg hStructK.1).2.2.2.1 _ _ _ hMapProp hPhi).2.2.2 E ν Θ hE hDE
  obtain ⟨a', D₃, -, hD3⟩ := scaled_model_of_integral_truncations fieldInputs modelMetric hInitial13 hStructure hStructureAux3 hg
    hSmallUnit hStructK.1 (marked_family_map_of_field_hom hStructure ringHom3 hg hM hCompat76) hE hCE hz hzw hRest
  obtain ⟨p, hp, hpn⟩ := hIntAux a'
  apply hpn
  apply maximal_ideal_mem_of_fraction_map ρ ringHom3 hcomm
  have hw := one_le_weight_of_mem hg hp
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p.lossWeight = m := ⟨p.lossWeight.toNat, by omega⟩
  have h3 := hD3.2 p
  rw [coordinate_map7, coordinate_map7, hm] at h3
  refine ⟨π ^ m * D₃.coordinate9 p, Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ _ (by omega)), ?_⟩
  rw [hm, map_mul, map_pow, h3, map_mul, map_zpow₀, zpow_natCast, zpow_natCast]
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, mul_pow]
  calc algebraMap O' (FractionRing O') π ^ m * ((ringHom3 μ) ^ m * (ν : FractionRing O') ^ m * ringHom3 ((M' a').coordinate9 p))
      = (algebraMap O' (FractionRing O') π * ν) ^ m * ((ringHom3 μ) ^ m * ringHom3 ((M' a').coordinate9 p)) := by ring
    _ = (ringHom3 μ) ^ m * ringHom3 ((M' a').coordinate9 p) := by rw [hNu, one_pow, one_mul]

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
