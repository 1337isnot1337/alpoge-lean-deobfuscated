/- Reading edition
Combines compatibility of coefficient maps, uniqueness of scaled filtrations and
preservation of point evaluations to derive the integral model conclusion from the scaling
threshold.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.L.LocalModelGrowthDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.StepBounds.LocalModelGrowth2

open Genus2.LocalModelGrowth
open Genus2.LocalModelGrowth Set Cone Genus2
open scoped LaurentSeries

namespace integral_model_from_scaling_threshold

variable {g n : ℕ} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

theorem filtration_map_map (C : SaturatedFiltration R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [SaturatedFiltration.map, SaturatedFiltration.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map_coeff]

theorem map_map2 (D : PointedFiltration R g n) (ρ : R →+* R') (σ : R' →+* R'') :
    (D.map ρ).map σ = D.map (σ.comp ρ) := by
  have h := filtration_map_map D.toSaturatedFiltration ρ σ
  simp only [PointedFiltration.map, h]
  rfl

theorem filtration_coeff_map2 (C : SaturatedFiltration R g) (ρ : R →+* R') (j : ℕ) (w : ℤ) :
    (C.map ρ).c j w = ρ (C.c j w) := by
  simp [SaturatedFiltration.c, SaturatedFiltration.map, HahnSeries.map_coeff]

theorem coordinate_map_apply (D : PointedFiltration R g n) (ρ : R →+* R') (p : PointedFiltrationCoord n) :
    (D.map ρ).coordinate9 p = ρ (D.coordinate9 p) := by
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · exact filtration_coeff_map2 D.toSaturatedFiltration ρ j w
  · rfl

theorem filtration_ext_of_gaps_coeffs {C D : SaturatedFiltration R g} (hg : C.order_nonpos_and_gap_encard_eq = D.order_nonpos_and_gap_encard_eq) (hc : ∀ j w, C.c j w = D.c j w) :
    C = D := by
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
  filtration_ext_of_gaps_coeffs (h.1.trans h'.1.symm) fun j w => by rw [h.2, h'.2]

theorem eq_of_map_eq_of_injective {ρ : R →+* R'} (hρ : Function.Injective ρ) {x y : R⸨X⸩}
    (h : x.map ρ = y.map ρ) : x = y := by
  ext n
  apply hρ
  have := congrArg (fun z : R'⸨X⸩ => z.coeff n) h
  simpa [HahnSeries.map_coeff] using this

theorem matched_generated_of_injective_map {ρ : R →+* R'} (hρ : Function.Injective ρ) (D : SaturatedFiltration R g)
    (h : (D.map ρ).MatchedGenerated) : D.MatchedGenerated := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨eq_of_map_eq_of_injective hρ ?_, fun k hk hgk => ?_⟩
  · rw [show (D.f (2 * g)).map ρ = (D.map ρ).f (2 * g) from rfl, h1]
    ext n
    simp [HahnSeries.map_coeff, HahnSeries.coeff_single]
  · have := h2 k hk hgk
    simp only [SaturatedFiltration.map, HahnSeries.map_coeff] at this
    exact (map_eq_zero_iff ρ hρ).1 (by simpa [SaturatedFiltration.top] using this)

theorem equivariant_basis_changes_trans3 (hIso4 : Genus2.ScaledAutoGroupoidProperties) {C D E : SaturatedFiltration R g} {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (h1 : C.EquivariantBasisChanges D μ Φ) (h2 : D.EquivariantBasisChanges E ν Ψ) : C.EquivariantBasisChanges E (μ * ν) (Φ.trans Ψ) := by
  refine ⟨(((hIso4 R).2 μ).2 Φ h1.1).2.1 ν Ψ h2.1, ?_⟩
  rw [← h2.2, ← h1.2, Subalgebra.map_map]
  rfl

theorem map_pow2 (ρ : R →+* R') (T : R⸨X⸩) (j : ℕ) : (T ^ j).map ρ = (T.map ρ) ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero]
    exact HahnSeries.map_one ρ.toMonoidWithZeroHom
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact HahnSeries.map_mul ρ.toNonUnitalRingHom

theorem value_eq_of_scaled_coeffs (μ : Rˣ) (p q : ℕ → R) (hq : ∀ l : ℕ, q l = ((μ ^ (l : ℤ) : Rˣ) : R) * p l)
    (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : ∀ y n, (Φ y).coeff n = ((μ ^ n : Rˣ) : R) * y.coeff n)
    (y : R⸨X⸩) : nonpositiveCoeffPairing q (Φ y) = nonpositiveCoeffPairing p y := by
  unfold nonpositiveCoeffPairing
  congr 1
  funext l
  rw [hΦ, hq]
  have h1 : ((μ ^ (-(l : ℤ)) : Rˣ) : R) * ((μ ^ (l : ℤ) : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  linear_combination (y.coeff (-(l : ℤ)) * p l) * h1

theorem marked_standard_map (hPL : PointEvaluationProperties2) (hBasis32 : Genus2.BasisReduction) (D : PointedFiltration R g n) (hWitness : D.IsStandard)
    (ρ : R →+* R') : (D.map ρ).IsStandard :=
  ⟨((hBasis32 R g D.toSaturatedFiltration hWitness.1).2.2.2.2.2.1 R' ρ).1,
    fun i => (((hPL R g D.toSaturatedFiltration hWitness.1).2 (D.val i) (hWitness.2 i)).2.2.2.2.1 R' ρ).1⟩

theorem error_subspace_map (hPL : PointEvaluationProperties2) (hBasis32 : Genus2.BasisReduction) (D : PointedFiltration R g n) (hWitness : D.IsStandard)
    (ρ : R →+* R') (h : D.errorSubspace) : (D.map ρ).errorSubspace := by
  obtain ⟨T, hT, hTSpec⟩ := h
  refine ⟨T.map ρ, ⟨?_, fun m hm => ?_⟩, fun j hj => ⟨?_, fun i => ?_⟩⟩
  · show ρ (T.coeff _) = 1
    rw [hT.1, map_one]
  · simp [HahnSeries.map_coeff, hT.2 m hm]
  · rw [← map_pow2]
    exact ((hBasis32 R g D.toSaturatedFiltration hWitness.1).2.2.2.2.2.1 R' ρ).2.2.2.1 _ (hTSpec j hj).1
  · rw [← map_pow2]
    have := (((hPL R g D.toSaturatedFiltration hWitness.1).2 (D.val i) (hWitness.2 i)).2.2.2.2.1 R' ρ).2 (T ^ j)
    show nonpositiveCoeffPairing (ρ ∘ D.val i) ((T ^ j).map ρ) = 0
    rw [this, (hTSpec j hj).2 i, map_zero]

end integral_model_from_scaling_threshold

theorem integral_model_from_scaling_threshold : IntegralModelFromInputs := by
  intro hBaseStalk g n S₀ Q co cell hg hD K _ _ r M M' hCorrelation _ hSlashLift O ev μ hLabelBound hPeriodBound hIndepFns
  obtain ⟨hDVR, hLogHeightLe, hsurj, hPeriodDet⟩ := hLabelBound
  have := hDVR
  have hPL := hBaseStalk.hPointEval
  have hBasis32 := hBaseStalk.cells.order_zero_constant_coeff.hReduce
  have hsub : algebraMap O K = O.subtype := RingHom.ext fun _ => rfl
  have hinj : Function.Injective O.subtype := Subtype.val_injective
  have hSmallUnit : IsUnit (small g : O) := by
    have hSmallNe : (small g : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hinv : ((small g : K))⁻¹ ∈ O := by simpa using hLogHeightLe ((small g : ℚ)⁻¹)
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [hSmallNe])⟩
  obtain ⟨a, D, hDSpec, hEvalHom, hnb⟩ := hBaseStalk.hMarked5.2 O K (Fin r) g n M M' μ hg hSmallUnit hCorrelation.2 hSlashLift
    (by
      obtain ⟨a, ha⟩ := hPeriodBound
      exact ⟨a, fun p hp => ⟨⟨_, ha p hp⟩, rfl⟩⟩)
    (by
      intro a
      obtain ⟨p, hp, hWitness⟩ := hIndepFns a
      refine ⟨p, hp, ?_⟩
      rintro ⟨y, hy, hyx⟩
      rw [SetLike.mem_coe, ValuationSubring.valuation_lt_one_iff] at hy
      rw [ValuationSubring.algebraMap_apply] at hyx
      rw [hyx] at hy
      exact absurd hWitness (not_le.mpr hy))
  rw [hsub] at hEvalHom
  obtain ⟨b, hbSpec⟩ := hSlashLift.1 a
  obtain ⟨⟨-, hnLarge, -⟩, hPhiBound12, Φ₁, hΦ₁, -⟩ := id hbSpec
  obtain ⟨C'', Φ₂, -, hDegSqLe, hDegBound, hΦ₂, -, hn2, -⟩ :=
    (hBasis32 K g (M' a).toSaturatedFiltration hPhiBound12.1).2.2.2.2.1 μ
  have hTower : (M' a).toSaturatedFiltration.IsWeightedScaling μ (D.toSaturatedFiltration.map O.subtype) :=
    ⟨hEvalHom.1, fun j w => hEvalHom.2 (Sum.inl (j, w))⟩
  have hMapEq : D.toSaturatedFiltration.map O.subtype = C'' := integral_model_from_scaling_threshold.scale_constraints_unique hTower hDegSqLe
  have hDProp : D.MatchedGenerated := integral_model_from_scaling_threshold.matched_generated_of_injective_map hinj D.toSaturatedFiltration (hMapEq ▸ hn2 hnLarge)
  refine ⟨D, Φ₁.trans Φ₂, hDSpec, hDProp, ⟨?_, fun i j => ?_⟩, ?_, ?_⟩
  · show M.toSaturatedFiltration.EquivariantBasisChanges (D.toSaturatedFiltration.map O.subtype) μ (Φ₁.trans Φ₂)
    rw [hMapEq]
    simpa using integral_model_from_scaling_threshold.equivariant_basis_changes_trans3 hBaseStalk.cells.order_zero_constant_coeff.base2 hΦ₁.1 hDegBound
  · rw [hΦ₁.2 i j, AlgEquiv.trans_apply]
    exact (integral_model_from_scaling_threshold.value_eq_of_scaled_coeffs μ _ _ (fun l => hEvalHom.2 (Sum.inr (i, l))) Φ₂ hΦ₂ _).symm
  ·
    intro hEvSurj
    have hMaxEqKer : IsLocalRing.maximalIdeal O = RingHom.ker ev := hPeriodDet.symm
    let ψ : IsLocalRing.ResidueField O ≃+* ℂ :=
      (Ideal.quotEquivOfEq hMaxEqKer).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hψ : (ψ.symm : ℂ →+* IsLocalRing.ResidueField O).comp ev = IsLocalRing.residue O := by
      ext x
      apply ψ.injective
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      show ev x = (RingHom.quotientKerEquivOfSurjective hsurj)
        ((Ideal.quotEquivOfEq hMaxEqKer) (Ideal.Quotient.mk _ x))
      rw [Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    have hWitness : (D.map ev).IsStandard := integral_model_from_scaling_threshold.marked_standard_map hPL hBasis32 D hDSpec ev
    have := integral_model_from_scaling_threshold.error_subspace_map hPL hBasis32 (D.map ev) hWitness
      (ψ.symm : ℂ →+* IsLocalRing.ResidueField O) hEvSurj
    rw [integral_model_from_scaling_threshold.map_map2, hψ] at this
    exact hnb this
  · intro hμ hap
    subst hμ
    have hCoeffEq : ∀ p, (M' a).coordinate9 p = (D.coordinate9 p : K) := by
      intro p
      have := hEvalHom.2 p
      rw [integral_model_from_scaling_threshold.coordinate_map_apply] at this
      simpa using this.symm
    have hcell : (M' a).order_nonpos_and_gap_encard_eq ∈ Set.range cell := by
      rw [hD.cells.2.2]; exact ⟨hPhiBound12.1.card, hPhiBound12.1.range⟩
    obtain ⟨S, hS⟩ := hcell
    have hCellEq : D.order_nonpos_and_gap_encard_eq = cell S := by
      rw [hS]; exact hEvalHom.1
    have hdisc := hD.discr O D S hSmallUnit hDSpec hDProp hCellEq
    obtain ⟨l, hl⟩ := (hdisc ℂ ev).2 hap
    refine ⟨(S, (M' a).coordinate9 ∘ co),
      (hD.forms2 K M hCorrelation _).2 ⟨b, M' a, by show M.IsGlobalSection (cell S) b (M' a); rw [hS]; exact hbSpec,
        rfl⟩, fun p => ?_, l, ?_⟩
    · simp only [Function.comp, hCoeffEq]
      exact (D.coordinate9 _).2
    · have hu : IsUnit (MvPolynomial.aeval (D.coordinate9 ∘ co) (Q.δ S l)) := by
        by_contra hUnit
        apply hl
        rw [← RingHom.mem_ker, hPeriodDet]
        exact (IsLocalRing.mem_maximalIdeal _).2 hUnit
      rw [ValuationSubring.valuation_eq_one_iff] at hu
      refine (congrArg O.valuation ?_).trans hu
      rw [MvPolynomial.aeval_eq_eval₂Hom]
      change _ = O.subtype _
      rw [MvPolynomial.map_aeval]
      have hx : (S, (M' a).coordinate9 ∘ co).2 = fun i => O.subtype (D.coordinate9 (co i)) := by
        funext p
        simp [hCoeffEq]
      rw [hx, RingHom.ext_int (algebraMap ℤ K) (O.subtype.comp (algebraMap ℤ O))]
      rfl

end ArithmeticCore.MilnorWood2.StepBounds.LocalModelGrowth2
