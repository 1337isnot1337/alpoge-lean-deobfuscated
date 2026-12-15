/- Reading edition
Lifts a standard matched-generated filtration with valuation-integral coordinate box
coefficients to a valuation subring and proves the unscaled integral valuation-model step
with integrally closed residue ring.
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

namespace integral_valuation_model_step

theorem is_unit_nat_cast_of_rat_mem {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O) := by
  have hmem : (n : K)⁻¹ ∈ O := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem is_unit_nat_cast_subring_of_rat_mem {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : O.toSubring) := by
  have hmem : (n : K)⁻¹ ∈ O.toSubring := by simpa using hq ((n : ℚ)⁻¹)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  have : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp [this]

theorem map_c5 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (D : SaturatedFiltration R g) (ρ : R →+* R')
    (j : ℕ) (w : ℤ) : (D.map ρ).c j w = ρ (D.c j w) := by
  simp [SaturatedFiltration.c, SaturatedFiltration.map, HahnSeries.map_coeff]

theorem exists_factor_of_surjective (cells : CellDecomposition) {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hq : ∀ c : ℚ, (c : K) ∈ O) {g : ℕ} (hg : 0 < g) (D : SaturatedFiltration K g) (hWitness : D.IsStandard)
    (hn : D.MatchedGenerated) (hCoeffMem55 : ∀ p ∈ coordinateBox g, D.c p.1 p.2 ∈ O) :
    ∃ D₀ : SaturatedFiltration O g, D₀.IsStandard ∧ D₀.MatchedGenerated ∧ D₀.map O.subtype = D := by
  have hGenerate := (cells.order_zero_constant_coeff.generate K O.toSubring g D hg
    (is_unit_nat_cast_subring_of_rat_mem O hq _ (Nat.factorial_ne_zero _)) hWitness).2 hn hCoeffMem55
  obtain ⟨D₀, h1, h2, h3, -⟩ := (cells.order_zero_constant_coeff.hReduce K g D hWitness).2.2.2.2.2.2 O O.subtype
    O.subtype_injective (fun j w => ⟨⟨_, hGenerate j w⟩, rfl⟩)
  exact ⟨D₀, h1, h3 hn, h2⟩

end integral_valuation_model_step

theorem integral_valuation_model_step : IntegralValuationModelStep := by
  intro cells g S₀ Q co cell hg hD K _ _ r C C' hC hCPrime hCompat O ev hev hExists
  obtain ⟨z, hz, hzProp, l, hl⟩ := hExists
  obtain ⟨b, D, hDSpec2, hbSpec⟩ := (hD.forms2 K C hC z).1 hz
  obtain ⟨⟨-, hDCond, hDProp, Φ, hΦ, -⟩, hDCompat, -⟩ := hDSpec2
  have hq : ∀ c : ℚ, (c : K) ∈ O := hev.2.1
  have hCoeffMem55 : ∀ p ∈ coordinateBox g, D.c p.1 p.2 ∈ O := by
    intro p hp
    have hp' : p ∈ Set.range co := by rw [hD.box.1]; exact hp
    obtain ⟨q, rfl⟩ := hp'
    have h := hzProp q
    rw [← hbSpec] at h
    exact h
  obtain ⟨D₀, hD0Spec, hD0Rel, hD0Lift⟩ := integral_valuation_model_step.exists_factor_of_surjective cells O hq hg D hDCond hDCompat hCoeffMem55
  subst hD0Lift
  refine ⟨D₀, Φ, hD0Spec, hD0Rel, hΦ, ?_⟩
  have hdisc := hD.discr O D₀ z.1
    (integral_valuation_model_step.is_unit_nat_cast_of_rat_mem O hq _ (Nat.factorial_ne_zero _)) hD0Spec hD0Rel hDProp
  apply (hdisc ℂ ev).1
  refine ⟨l, ?_⟩
  have hcoe : ((MvPolynomial.aeval (D₀.coordValue3 co) (Q.δ z.1 l) : O) : K) =
      MvPolynomial.aeval z.2 (Q.δ z.1 l) := by
    have h := MvPolynomial.comp_aeval_apply (D₀.coordValue3 co) O.subtype.toIntAlgHom (Q.δ z.1 l)
    have e : (fun i => O.subtype.toIntAlgHom (D₀.coordValue3 co i)) =
        (D₀.map O.subtype).coordValue3 co := by
      funext i
      simp [SaturatedFiltration.coordValue3, integral_valuation_model_step.map_c5]
    rw [e] at h
    rw [← hbSpec, ← h]
    rfl
  have hunit : IsUnit (MvPolynomial.aeval (D₀.coordValue3 co) (Q.δ z.1 l) : O) :=
    (O.valuation_eq_one_iff _).2 (by rw [hcoe]; exact hl)
  exact (hunit.map ev).ne_zero

end ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth
