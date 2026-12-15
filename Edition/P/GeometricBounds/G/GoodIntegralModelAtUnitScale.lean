/- Reading edition
Uses integrality of finitely many filtration coordinates to descend a standard filtration
to a valuation subring and establish the good integral model conclusion at unit scale.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.L.LocalModelGrowthDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.StepBounds.LocalModelGrowth2

open Genus2.LocalModelGrowth
open Genus2.LocalModelGrowth Set Cone Genus2
open scoped LaurentSeries

namespace good_integral_model_at_unit_scale

theorem natCast_isUnit_of_rat_mem {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O) := by
  have hmem : (n : K)⁻¹ ∈ O := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem natCast_isUnit_subring_of_rat_mem {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O.toSubring) := by
  have hmem : (n : K)⁻¹ ∈ O.toSubring := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem map_c_apply {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (D : SaturatedFiltration R g) (ρ : R →+* R')
    (j : ℕ) (w : ℤ) : (D.map ρ).c j w = ρ (D.c j w) := by
  simp [SaturatedFiltration.c, SaturatedFiltration.map, HahnSeries.map_coeff]

theorem coordinate_map_apply {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (D : PointedFiltration R g n)
    (ρ : R →+* R') (p : PointedFiltrationCoord n) : (D.map ρ).coordinate9 p = ρ (D.coordinate9 p) := by
  rcases p with p | p
  · exact map_c_apply D.toSaturatedFiltration ρ p.1 p.2
  · rfl

theorem value_map_of_injective {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (hρ : Function.Injective ρ) (p : ℕ → R) (y : R⸨X⸩) :
    nonpositiveCoeffPairing (ρ ∘ p) (y.map ρ) = ρ (nonpositiveCoeffPairing p y) := by
  unfold nonpositiveCoeffPairing
  have e : (fun l : ℕ => (y.map ρ).coeff (-(l : ℤ)) * (ρ ∘ p) l) =
      fun l : ℕ => ρ (y.coeff (-(l : ℤ)) * p l) := by
    funext l
    simp [HahnSeries.map_coeff]
  rw [e]
  by_cases hf : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite
  · exact (map_finsum ρ hf).symm
  · have hs : (Function.support fun l : ℕ => ρ (y.coeff (-(l : ℤ)) * p l)) =
        Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l := by
      ext l
      simp only [Function.mem_support, ne_eq]
      exact not_congr (map_eq_zero_iff ρ hρ)
    rw [finsum_of_infinite_support hf, finsum_of_infinite_support (hs ▸ hf), map_zero]

theorem exists_factor_of_surjective (cells : Genus2.LaurentFiltrations.CellDecomposition) {K : Type} [Field K] [CharZero K]
    (O : ValuationSubring K) (hq : ∀ c : ℚ, (c : K) ∈ O) {g : ℕ} (hg : 0 < g)
    (D : SaturatedFiltration K g) (hWitness : D.IsStandard) (hn : D.MatchedGenerated)
    (hCoeffMem57 : ∀ p ∈ Genus2.coordinateBox g, D.c p.1 p.2 ∈ O) :
    ∃ D₀ : SaturatedFiltration O g, D₀.IsStandard ∧ D₀.MatchedGenerated ∧ D₀.map O.subtype = D := by
  have imported_bound_spec := (cells.order_zero_constant_coeff.generate K O.toSubring g D hg
    (natCast_isUnit_subring_of_rat_mem O hq _ (Nat.factorial_ne_zero _)) hWitness).2 hn hCoeffMem57
  obtain ⟨D₀, h1, h2, h3, -⟩ :=
    (cells.order_zero_constant_coeff.hReduce K g D hWitness).2.2.2.2.2.2 O O.subtype O.subtype_injective
    (fun j w => ⟨⟨_, imported_bound_spec j w⟩, rfl⟩)
  exact ⟨D₀, h1, h3 hn, h2⟩

end good_integral_model_at_unit_scale

theorem good_integral_model_at_unit_scale : UnitScaleModelFromInputs := by
  intro hStalkCompat g n S₀ Q co cell hg hD K _ _ r M M' hCorrForm hEigenPre hSlashHolo O ev hKey hGood
  obtain ⟨z, hz, hzSpec, l, hl⟩ := hGood
  obtain ⟨b, D, hSolution, hSelection⟩ := (hD.forms2 K M hCorrForm z).1 hz
  obtain ⟨⟨⟨-, -, hSpan, -⟩, hSumBound, -⟩, hDSpec, Φ, hΦ, -⟩ := hSolution
  have hq : ∀ c : ℚ, (c : K) ∈ O := hKey.2.1
  have hDMemO : ∀ p ∈ coordinateBox g n, D.coordinate9 p ∈ O := by
    intro p hp
    have hp' : p ∈ Set.range co := by rw [hD.box.1]; exact hp
    obtain ⟨q, rfl⟩ := hp'
    have h := hzSpec q
    rw [← hSelection] at h
    exact h
  have hCoeffMem57 : ∀ p ∈ Genus2.coordinateBox g, D.c p.1 p.2 ∈ O := fun p hp =>
    hDMemO (Sum.inl p) (Finset.inl_mem_disjSum.2 hp)
  obtain ⟨D₀, hD0Spec, hD0Aux, hHeightIff⟩ :=
    good_integral_model_at_unit_scale.exists_factor_of_surjective hStalkCompat.cells O hq hg D.toSaturatedFiltration hDSpec.1 hSumBound hCoeffMem57
  have imported_bound_spec : ∀ j w, D.c j w ∈ O := by
    intro j w
    rw [← hHeightIff, good_integral_model_at_unit_scale.map_c_apply]
    exact (D₀.c j w).2
  have hDValMem : ∀ i j, D.val i j ∈ O := by
    intro i j
    have hBaseStalk := hStalkCompat.hPointEval K g D.toSaturatedFiltration hDSpec.1
    refine (hBaseStalk.2 (D.val i) (hDSpec.2 i)).2.2.2.1 O.toSubring imported_bound_spec ?_ j
    intro j' hj'
    exact hDMemO (Sum.inr (i, j')) (Finset.inr_mem_disjSum.2 (Finset.mem_product.2
      ⟨Finset.mem_univ _, Finset.mem_Icc.2 hj'⟩))
  obtain ⟨dVal, hD0Mem⟩ := D
  simp only at hHeightIff hDValMem hSpan hSumBound hDSpec hSelection hΦ hDMemO
  subst hHeightIff
  let D₁ : PointedFiltration O g n := ⟨D₀, fun i j => ⟨hD0Mem i j, hDValMem i j⟩⟩
  have hD1 : D₁.map O.subtype = ⟨D₀.map O.subtype, hD0Mem⟩ := rfl
  have hD1Compat : ∀ i, IsPoint2 D₀ (D₁.val i) := by
    intro i
    obtain ⟨h0, hEqOn, hmul⟩ := hDSpec.2 i
    refine ⟨Subtype.ext h0, fun j hj => Subtype.ext (hEqOn j hj), fun a b => ?_⟩
    apply O.subtype_injective
    have e := good_integral_model_at_unit_scale.value_map_of_injective O.subtype O.subtype_injective (D₁.val i)
      (D₀.f a * D₀.f b)
    have hm : (D₀.f a * D₀.f b).map O.subtype =
        (D₀.map O.subtype).f a * (D₀.map O.subtype).f b := by
      exact HahnSeries.map_mul (O.subtype.toNonUnitalRingHom) (x := D₀.f a) (y := D₀.f b)
    rw [hm] at e
    rw [← e, map_mul]
    exact hmul a b
  have hv1 : D₁.IsStandard := ⟨hD0Spec, hD1Compat⟩
  refine ⟨D₁, Φ, hv1, hD0Aux, hΦ, ?_⟩
  have hdisc := hD.discr O D₁ z.1
    (good_integral_model_at_unit_scale.natCast_isUnit_of_rat_mem O hq _ (Nat.factorial_ne_zero _)) hv1 hD0Aux hSpan
  apply (hdisc ℂ ev).1
  refine ⟨l, ?_⟩
  have hcoe : ((MvPolynomial.aeval (D₁.coordinate9 ∘ co) (Q.δ z.1 l) : O) : K) =
      MvPolynomial.aeval z.2 (Q.δ z.1 l) := by
    have h := MvPolynomial.comp_aeval_apply (D₁.coordinate9 ∘ co) O.subtype.toIntAlgHom (Q.δ z.1 l)
    have e : (fun i => O.subtype.toIntAlgHom ((D₁.coordinate9 ∘ co) i)) =
        (D₁.map O.subtype).coordinate9 ∘ co := by
      funext i
      simp [good_integral_model_at_unit_scale.coordinate_map_apply]
    rw [e, hD1, hSelection] at h
    rw [← h]
    rfl
  have hunit : IsUnit (MvPolynomial.aeval (D₁.coordinate9 ∘ co) (Q.δ z.1 l) : O) :=
    (O.valuation_eq_one_iff _).2 (by rw [hcoe]; exact hl)
  exact (hunit.map ev).ne_zero

end ArithmeticCore.MilnorWood2.StepBounds.LocalModelGrowth2
