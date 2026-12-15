/- Reading edition
Uses filtration extensionality, scale constraint uniqueness, and transitivity of
equivariant basis changes to prove the scaled valuation-ring model existence and
integrality criterion from cell decomposition.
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

namespace scaled_valuation_model_step

variable {g : ℕ} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem map_map2 (C : SaturatedFiltration R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [SaturatedFiltration.map, SaturatedFiltration.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map_coeff]

theorem map_c4 (C : SaturatedFiltration R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := by
  simp [SaturatedFiltration.c, SaturatedFiltration.map, HahnSeries.map_coeff]

theorem ext_of_gaps_and_coeffs {C D : SaturatedFiltration R g} (hg : C.order_nonpos_and_gap_encard_eq = D.order_nonpos_and_gap_encard_eq) (hc : ∀ j w, C.c j w = D.c j w) : C = D := by
  cases C
  cases D
  simp only [SaturatedFiltration.mk.injEq]
  refine ⟨hg, ?_⟩
  funext j
  ext n
  have := hc j (n + j)
  simpa [SaturatedFiltration.c] using this

theorem scale_constraints_unique {C D D' : SaturatedFiltration R g} {μ : Rˣ} (h : C.IsWeightedScaling μ D) (h' : C.IsWeightedScaling μ D') :
    D = D' :=
  ext_of_gaps_and_coeffs (h.1.trans h'.1.symm) fun j w => by rw [h.2, h'.2]

theorem map_injective6 {ρ : R →+* R'} (hρ : Function.Injective ρ) {x y : R⸨X⸩} (h : x.map ρ = y.map ρ) :
    x = y := by
  ext n
  apply hρ
  have := congrArg (fun z : R'⸨X⸩ => z.coeff n) h
  simpa [HahnSeries.map_coeff] using this

theorem matched_generated_of_map {ρ : R →+* R'} (hρ : Function.Injective ρ) (D : SaturatedFiltration R g)
    (h : (D.map ρ).MatchedGenerated) : D.MatchedGenerated := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨map_injective6 hρ ?_, fun k hk hgk => ?_⟩
  · rw [show (D.f (2 * g)).map ρ = (D.map ρ).f (2 * g) from rfl, h1]
    ext n
    simp [HahnSeries.map_coeff, HahnSeries.coeff_single]
  · have := h2 k hk hgk
    simp only [SaturatedFiltration.map, HahnSeries.map_coeff] at this
    exact (map_eq_zero_iff ρ hρ).1 (by simpa [SaturatedFiltration.top] using this)

theorem equivariant_basis_changes_trans5 (hEquiv9 : ScaledAutoGroupoidProperties) {C D E : SaturatedFiltration R g} {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h1 : C.EquivariantBasisChanges D μ Φ) (h2 : D.EquivariantBasisChanges E ν Ψ) : C.EquivariantBasisChanges E (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((hEquiv9 R).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

end scaled_valuation_model_step

theorem scaled_valuation_model_step : ScaledValuationModelStep := by
  intro cells g S₀ Q co cell hg hD K _ _ r C C' hCorrelation _ hLift O ev μ hLabelBound hPeriodBound hIndependent
  obtain ⟨hDVR, hLogHeightLe, hsurj, hPeriodDet⟩ := hLabelBound
  have := hDVR
  have hsub : algebraMap O K = O.subtype := RingHom.ext fun _ => rfl
  have hinj : Function.Injective (algebraMap O K) := by
    rw [hsub]; exact Subtype.val_injective
  have hSmallUnit : IsUnit (small g : O) := by
    have hSmallNe : (small g : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hinv : ((small g : K))⁻¹ ∈ O := by simpa using hLogHeightLe ((small g : ℚ)⁻¹)
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [hSmallNe])⟩
  obtain ⟨a, D, hDBound, hDEval, hnb⟩ := cells.hWeightRelation2 O K (Fin r) g C C' μ hg hSmallUnit hCorrelation.1 hLift
    (by
      obtain ⟨a, ha⟩ := hPeriodBound
      exact ⟨a, fun p hp => ⟨⟨_, ha p hp⟩, rfl⟩⟩)
    (by
      intro a
      obtain ⟨p, hp, hWitness⟩ := hIndependent a
      refine ⟨p, hp, ?_⟩
      rintro ⟨y, hy, hyx⟩
      rw [SetLike.mem_coe, ValuationSubring.valuation_lt_one_iff] at hy
      rw [ValuationSubring.algebraMap_apply] at hyx
      rw [hyx] at hy
      exact absurd hWitness (not_le.mpr hy))
  obtain ⟨b, hSystem⟩ := hLift.1 a
  obtain ⟨⟨-, hStd, -, Φ₁, hΦ₁, -⟩, hnLarge, -⟩ := id hSystem
  obtain ⟨C'', Φ₂, -, hDegSqLe, hPhiSpec, -, -, hn2, -⟩ :=
    (cells.order_zero_constant_coeff.hReduce K g (C' a) hStd).2.2.2.2.1 μ
  have hDMapEq : D.map (algebraMap O K) = C'' := scaled_valuation_model_step.scale_constraints_unique hDEval hDegSqLe
  have hDGood : D.MatchedGenerated := scaled_valuation_model_step.matched_generated_of_map hinj D (hDMapEq ▸ hn2 hnLarge)
  refine ⟨D, Φ₁.trans Φ₂, hDBound, hDGood, ?_, ?_, ?_⟩
  · rw [← hsub, hDMapEq]
    simpa using scaled_valuation_model_step.equivariant_basis_changes_trans5 cells.order_zero_constant_coeff.base2 hΦ₁ hPhiSpec
  ·
    intro hKerEv
    have hMaxIdealEq : maximalIdeal O = RingHom.ker ev := hPeriodDet.symm
    let ψ : ResidueField O ≃+* ℂ :=
      (Ideal.quotEquivOfEq hMaxIdealEq).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hψ : (ψ.symm : ℂ →+* ResidueField O).comp ev = residue O := by
      ext x
      apply ψ.injective
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      show ev x = (RingHom.quotientKerEquivOfSurjective hsurj)
        ((Ideal.quotEquivOfEq hMaxIdealEq) (Ideal.Quotient.mk _ x))
      rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    have hWitness : (D.map ev).IsStandard := ((cells.order_zero_constant_coeff.hReduce O g D hDBound).2.2.2.2.2.1 ℂ ev).1
    have := (cells.hBoxAux4 ℂ g (D.map ev) hg hWitness).2.2.2 (ResidueField O) ψ.symm hKerEv
    rw [scaled_valuation_model_step.map_map2, hψ] at this
    exact hnb this
  · intro hμ hic
    subst hμ
    have hCoeffCast : ∀ j w, (C' a).c j w = (D.c j w : K) := by
      intro j w
      have := hDEval.2 j w
      rw [scaled_valuation_model_step.map_c4, ValuationSubring.algebraMap_apply] at this
      simpa using this.symm
    have hcell : (C' a).order_nonpos_and_gap_encard_eq ∈ Set.range cell := by
      rw [hD.cells.2.2]; exact ⟨hStd.card, hStd.range⟩
    obtain ⟨S, hS⟩ := hcell
    have hCellEq : D.order_nonpos_and_gap_encard_eq = cell S := by
      rw [hS]; exact hDEval.1
    have hdisc := hD.discr O D S hSmallUnit hDBound hDGood hCellEq
    obtain ⟨l, hl⟩ := (hdisc ℂ ev).2 hic
    refine ⟨(S, (C' a).coordValue3 co),
      (hD.forms2 K C hCorrelation _).2 ⟨b, C' a, by rw [hS]; exact hSystem, rfl⟩,
      fun p => ?_, l, ?_⟩
    · simp only [SaturatedFiltration.coordValue3, hCoeffCast]
      exact (D.c _ _).2
    · have hu : IsUnit (MvPolynomial.aeval (D.coordValue3 co) (Q.δ S l)) := by
        by_contra hUnit
        apply hl
        rw [← RingHom.mem_ker, hPeriodDet]
        exact (IsLocalRing.mem_maximalIdeal _).2 hUnit
      rw [ValuationSubring.valuation_eq_one_iff] at hu
      refine (congrArg O.valuation ?_).trans hu
      rw [MvPolynomial.aeval_eq_eval₂Hom]
      change _ = O.subtype _
      rw [MvPolynomial.map_aeval]
      have hx : (S, (C' a).coordValue3 co).2 = fun i => O.subtype (D.coordValue3 co i) := by
        funext p
        simp [SaturatedFiltration.coordValue3, hCoeffCast]
      rw [hx, RingHom.ext_int (algebraMap ℤ K) (O.subtype.comp (algebraMap ℤ O))]

end ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth
