/- Reading edition
Uses separating parameters, powers of Kähler differentials, and compatibility of scalar
extension to establish equivalence between curve bounds and frame bounds.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

namespace curve_bound_iff_frame_bound

variable {E K : Type} [Field E] [NumberField E] [Algebra E Qbar] [Field K] [Algebra Qbar K]

theorem mem_range_of_algebraic_over_algClosure2 {y : K} (hy : IsAlgebraic Qbar y) : y ∈ (algebraMap Qbar K).range := by
  have hi := hy.isIntegral
  rw [← minpoly.natDegree_eq_one_iff]
  have := IsAlgClosed.degree_eq_one_of_irreducible Qbar (minpoly.irreducible hi)
  exact Polynomial.natDegree_eq_of_degree_eq_some this

section
variable (C : SmoothCurveData E)

theorem separating_parameter_of_transcendental (hS : Scheme.SchemeInputs) {t : C.field} (ht : Transcendental E t) :
    SmoothCurveData.IsSeparatingTranscendental E t := by
  have hCMField2 := (hS.curveFieldComparison E C).1
  have hsep := hS.separable2 E C.field hCMField2.1
  have := hsep.1 t ht
  exact ⟨ht, inferInstance⟩

theorem bijective_smul_differential_power (hS : Scheme.SchemeInputs) {t : C.field} (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field =>
      s • SmoothCurveData.power2 E m (KaehlerDifferential.D E C.field t) :=
  (hS.powers E C.field (hS.curveFieldComparison E C).1.1 t m (separating_parameter_of_transcendental C hS ht)).1

theorem differential_power_smul2 (hS : Scheme.SchemeInputs) {t : C.field} (ht : Transcendental E t) (m : ℕ) (c : C.field) :
    SmoothCurveData.power2 E m (c • KaehlerDifferential.D E C.field t) =
      c ^ m • SmoothCurveData.power2 E m (KaehlerDifferential.D E C.field t) := by
  have := (hS.powers E C.field (hS.curveFieldComparison E C).1.1 t m (separating_parameter_of_transcendental C hS ht)).2 (fun _ => c)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem algClosure_algebraic_over_numberField : Algebra.IsAlgebraic E Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) E

theorem exists_preimage_of_constant_mem_range [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
    [IsScalarTower E Qbar K]
    (hS : Scheme.SchemeInputs) (a : Qbar) (h : algebraMap Qbar K a ∈ Set.range (algebraMap C.field K)) :
    ∃ c : E, up c = a := by
  obtain ⟨φ, hφ⟩ := h
  have h1 : IsAlgebraic E (algebraMap Qbar K a) := ((algClosure_algebraic_over_numberField (E := E)).isAlgebraic a).algebraMap
  rw [← hφ] at h1
  have h2 : IsAlgebraic E φ := (isAlgebraic_algebraMap_iff (algebraMap C.field K).injective).1 h1
  obtain ⟨c, hc⟩ := (hS.curveFieldComparison E C).1.2 φ h2
  refine ⟨c, (algebraMap Qbar K).injective ?_⟩
  rw [← hφ, ← hc, ← IsScalarTower.algebraMap_apply E Qbar K,
    ← IsScalarTower.algebraMap_apply E C.field K]

end

section
variable (C : SmoothCurveData E) [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
  [IsScalarTower E Qbar K]

theorem transcendental_of_map_eq_frame_x (X : Frame Qbar K) {t : C.field} (ht : algebraMap C.field K t = X.x) :
    Transcendental E t := by
  intro halg
  have h1 : IsAlgebraic E (algebraMap C.field K t) := halg.algebraMap
  have h2 : IsAlgebraic Qbar X.x := ht ▸ h1.tower_top Qbar
  obtain ⟨c, hc⟩ := mem_range_of_algebraic_over_algClosure2 h2
  have := X.hD
  rw [← hc, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem frame_derivation_algebra_map (X : Frame Qbar K) {t : C.field} (ht : algebraMap C.field K t = X.x)
    (d : Derivation E C.field C.field)
    (hd : ∀ u, KaehlerDifferential.D E C.field u = d u • KaehlerDifferential.D E C.field t)
    (a : C.field) : X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
  let δ : Derivation E C.field K := (X.D.restrictScalars E).compAlgebraMap C.field
  have hδ : ∀ u, δ u = X.D (algebraMap C.field K u) := fun u => rfl
  have key : δ a = d a • δ t := by
    rw [← Derivation.liftKaehlerDifferential_comp_D, hd a, LinearMap.map_smul,
      Derivation.liftKaehlerDifferential_comp_D]
  rw [hδ, hδ, ht, X.hD, Algebra.smul_def, mul_one] at key
  exact key

theorem map_sum_smul_eq_sum_up_smul {n : ℕ} (a : Fin n → E) (v : Fin n → C.field) :
    algebraMap C.field K (∑ j, a j • v j) = ∑ j, up (a j) • algebraMap C.field K (v j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply E Qbar K,
    ← Algebra.smul_def]

theorem algebra_map_mem_span_of_mem_span2 {n : ℕ} (v : Fin n → C.field) (φ : C.field)
    (hφ : φ ∈ Submodule.span E (Set.range v)) :
    algebraMap C.field K φ ∈
      Submodule.span Qbar (Set.range fun i => algebraMap C.field K (v i)) := by
  have : Submodule.span E (Set.range v) ≤
      ((Submodule.span Qbar (Set.range fun i => algebraMap C.field K (v i))).restrictScalars
        E).comap
        (IsScalarTower.toAlgHom E C.field K).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  exact this hφ

theorem infinite_place_mk_comp_eq (σ : Qbar →+* ℂ) (v : InfinitePlace E) (h : ∀ a : E, ‖σ (up a)‖ = v a) :
    InfinitePlace.mk (σ.comp (algebraMap E Qbar)) = v := by
  ext a
  rw [InfinitePlace.apply]
  exact h a

variable [IsCurveFunctionField Qbar K]

theorem curve_bound_of_frame_bound (hS : Scheme.SchemeInputs) (hDerivation4 : Scheme.TranscendentalDerivationPluriforms) (hTwoVariety2 : Scheme.GaloisDescentProperties) (hMembership9 : Scheme.PluriformMembershipTransfer)
    (hDimensions : Scheme.PluriformSpaceDimensions) (hParamChange : Scheme.PluriformParameterChange) (hMassBaseChange : EmbeddingMassBaseChange)
    (hL : IsGeneratingCurveEmbedding C (algebraMap C.field K)) (X : Frame Qbar K) {t₀ : C.field}
    (ht₀ : algebraMap C.field K t₀ = X.x) (m : ℕ) (hm : 0 < m) (h : ℝ) :
    VolumeBoundedBy E (Set.range (algebraMap C.field K)) X m h → DeterminantHeightBound C m h := by
  intro hF n t s γ γ' hGamma hs hUnit hinf hfin hunit
  have hInit2 := transcendental_of_map_eq_frame_x C X ht₀
  obtain ⟨d, hdt, hdProp, hreg, -, hReg⟩ := hDerivation4 E C t₀ hInit2
  have hCMField2 := (hS.curveFieldComparison E C).1
  have hXD := frame_derivation_algebra_map C X ht₀ d hdProp
  have hadj : adjoin Qbar (Set.range (algebraMap C.field K)) = ⊤ := hL.2
  have hx : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, ht₀⟩
  have hG := hTwoVariety2 E C.field hCMField2 K X d hadj hx hXD
  have hSize18 := hMembership9 E C.field hCMField2 K X d hadj hx hXD
  have hAdj := hDimensions E C.field hCMField2 K X d hadj hx hXD
  obtain ⟨c, hc0, hc⟩ := hParamChange E C m t t₀ hm hGamma hInit2
  have hbij := bijective_smul_differential_power C hS hInit2 m
  have hmem : ∀ φ,
      φ • SmoothCurveData.power2 E m (KaehlerDifferential.D E C.field t₀) ∈ C.pluriforms2 ∅ m ↔
      φ ∈ Submodule.span E (Set.range fun i => s i * c) := by
    intro φ
    rw [← hUnit, Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, hbij.1 ?_⟩
      show (∑ i, a i • (s i * c)) • _ = φ • _
      rw [← ha, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hc (s i)).1, smul_assoc]
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [← ha, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hc (s i)).1, smul_assoc]
  have hsum : ∀ a : Fin n → E, algebraMap C.field K ((∑ j, a j • s j) * c) =
      ∑ j, up (a j) • algebraMap C.field K (s j * c) := by
    intro a
    rw [Finset.sum_mul, ← map_sum_smul_eq_sum_up_smul C a (fun j => s j * c)]
    simp only [smul_mul_assoc]
  have hli : LinearIndependent E fun i => s i * c :=
    hs.map' (LinearMap.mulRight E c) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hc0))
  refine hF n (fun i => algebraMap C.field K (s i * c)) γ γ'
    ⟨fun i => ⟨_, rfl⟩, ⟨hG.2.2 n _ hli, ?_⟩, fun v => ⟨(hinf v).1, ?_⟩,
      fun v => ⟨(hfin v).1, ?_⟩, hunit⟩
  · refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hSize18 m (s i * c)).1
        ((hreg m (s i * c)).1 ((hmem _).2 (Submodule.subset_span ⟨i, rfl⟩)))
    · rw [(hAdj m).1, Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      exact algebra_map_mem_span_of_mem_span2 C _ φ ((hmem φ).1 ((hreg m φ).2 hφ))
  · intro i σ hσ
    have h1 := (hinf v).2 i _ (infinite_place_mk_comp_eq σ v hσ)
    rw [(hc _).2, ← hMassBaseChange E K C (algebraMap C.field K) hL σ m, ht₀, hsum] at h1
    exact h1
  · intro i v' V hv' hV
    have h1 := (hfin v).2 i
    rw [(hc _).1] at h1
    obtain ⟨c', hC, u, hu⟩ := hReg m _ v.1 h1 (V.comap (algebraMap C.field K)) (fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply E Qbar K, hV, hv']
      rfl)
    refine ⟨algebraMap C.field K c', hC, algebraMap C.field K u, ⟨u, rfl⟩, ?_⟩
    rw [hXD u, ← map_div₀, ← map_pow, ← map_mul, ← hu, hsum]

end

section
variable (C : SmoothCurveData E) [Algebra C.field K] [Algebra E K] [IsScalarTower E C.field K]
  [IsScalarTower E Qbar K] [IsCurveFunctionField Qbar K]

theorem frame_bound_of_curve_bound (hS : Scheme.SchemeInputs) (hDerivation4 : Scheme.TranscendentalDerivationPluriforms) (hTwoVariety2 : Scheme.GaloisDescentProperties) (hMembership9 : Scheme.PluriformMembershipTransfer)
    (hConstruction5 : Scheme.ValuationExtensionExists2) (hMassBaseChange : EmbeddingMassBaseChange) (hPL : PlaceProperties)
    (hL : IsGeneratingCurveEmbedding C (algebraMap C.field K)) (X : Frame Qbar K) {t₀ : C.field}
    (ht₀ : algebraMap C.field K t₀ = X.x) (m : ℕ) (h : ℝ) :
    DeterminantHeightBound C m h → VolumeBoundedBy E (Set.range (algebraMap C.field K)) X m h := by
  intro hV N f γ γ' hF
  have hInit2 := transcendental_of_map_eq_frame_x C X ht₀
  obtain ⟨d, hdt, hdProp, hreg, -, -⟩ := hDerivation4 E C t₀ hInit2
  have hCMField2 := (hS.curveFieldComparison E C).1
  have hXD := frame_derivation_algebra_map C X ht₀ d hdProp
  have hadj : adjoin Qbar (Set.range (algebraMap C.field K)) = ⊤ := hL.2
  have hx : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, ht₀⟩
  have hG := hTwoVariety2 E C.field hCMField2 K X d hadj hx hXD
  have hSize18 := hMembership9 E C.field hCMField2 K X d hadj hx hXD
  choose s hs using hF.mem
  obtain rfl : f = fun j => algebraMap C.field K (s j) := funext fun j => (hs j).symm
  have hbij := bijective_smul_differential_power C hS hInit2 m
  have hli : LinearIndependent E s := by
    have h1 : LinearIndependent E (fun j => algebraMap C.field K (s j)) :=
      hF.basis.1.restrict_scalars' E
    exact LinearIndependent.of_comp (IsScalarTower.toAlgHom E C.field K).toLinearMap h1
  refine hV N t₀ s γ γ' hInit2 hli ?_ (fun v => ⟨(hF.inf v).1, ?_⟩) (fun v => ⟨(hF.fin v).1, ?_⟩)
    hF.unit
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (hreg m (s i)).2 ((hSize18 m (s i)).2 (hF.basis.2 ▸ Submodule.subset_span ⟨i, rfl⟩))
    · intro ω hω
      obtain ⟨φ, rfl⟩ := hbij.2 ω
      have hφ : algebraMap C.field K φ ∈ X.R m 0 := (hSize18 m φ).1 ((hreg m φ).1 hω)
      have hSpan2 : φ ∈ Submodule.span E (Set.range s) := by
        by_contra hn
        have h2 := hG.2.2 (N + 1) (Fin.cons φ s) (linearIndependent_finCons.2 ⟨hli, hn⟩)
        rw [Fin.comp_cons] at h2
        exact (linearIndependent_finCons.1 h2).2 (hF.basis.2 ▸ hφ)
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hSpan2
      show (∑ i, a i • s i) • _ ∈ _
      rw [Finset.sum_smul]
      exact Submodule.sum_mem _ fun i _ => by
        rw [smul_assoc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro i σ hσ
    let _ : Algebra E ℂ := σ.toAlgebra
    have : Algebra.IsAlgebraic E Qbar := algClosure_algebraic_over_numberField
    let σ' : Qbar →+* ℂ := (IsAlgClosed.lift (R := E) (S := Qbar) (M := ℂ)).toRingHom
    have hσ' : σ'.comp (algebraMap E Qbar) = σ := by
      ext a
      exact (IsAlgClosed.lift (R := E) (S := Qbar) (M := ℂ)).commutes a
    have h1 := (hF.inf v).2 i σ' (fun a => by
      rw [← hσ, InfinitePlace.apply, ← hσ']
      rfl)
    have h2 := hMassBaseChange E K C (algebraMap C.field K) hL σ' m (∑ j, γ v i j • s j) t₀
    rw [hσ', ht₀, map_sum_smul_eq_sum_up_smul] at h2
    rw [hS.basicInput, ← h2]
    exact h1
  · intro i W hW
    obtain ⟨T, hT⟩ := hPL.ext E
    let K' := (algebraMap C.field K).fieldRange
    have hsurj : Function.Surjective (algebraMap C.field K).rangeRestrictField := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.1 hy
      exact ⟨x, rfl⟩
    let e : C.field ≃+* K' := RingEquiv.ofBijective (algebraMap C.field K).rangeRestrictField
      ⟨(algebraMap C.field K).rangeRestrictField.injective, hsurj⟩
    have he : ∀ x, (e x : K) = algebraMap C.field K x := fun x => rfl
    let W' : ValuationSubring K' := W.comap e.symm.toRingHom
    obtain ⟨V, hVl, hVW⟩ := hConstruction5 K K' W' (T.fin v) (by rw [RingHom.coe_fieldRange]; exact hadj)
      (hT.fin v) (fun a ha => by
        obtain ⟨c, rfl⟩ := exists_preimage_of_constant_mem_range C hS a (RingHom.mem_fieldRange.1 ha)
        have : e.symm ⟨algebraMap Qbar K (up c), ha⟩ = algebraMap E C.field c := by
          rw [RingEquiv.symm_apply_eq]
          apply Subtype.ext
          show algebraMap Qbar K (up c) = _
          rw [he]
          exact (IsScalarTower.algebraMap_apply E Qbar K c).symm.trans
            (IsScalarTower.algebraMap_apply E C.field K c)
        rw [ValuationSubring.mem_comap]
        change e.symm _ ∈ W ↔ _
        rw [this, hW, T.finPow]
        rfl)
    obtain ⟨c, hCMem, u, ⟨u₀, rfl⟩, hu⟩ := (hF.fin v).2 i (T.fin v) V (T.finPow v) hVl
    rw [hXD, ← map_div₀, ← map_pow, ← map_sum_smul_eq_sum_up_smul] at hu
    have hDiffEq : SmoothCurveData.power2 E m ((u₀⁻¹) • KaehlerDifferential.D E C.field u₀) =
        (d u₀ / u₀) ^ m • SmoothCurveData.power2 E m (KaehlerDifferential.D E C.field t₀) := by
      rw [hdProp, smul_smul, differential_power_smul2 C hS hInit2, div_eq_inv_mul]
    by_cases hz : (d u₀ / u₀) ^ m = 0
    · rw [hz, map_zero, mul_zero, map_eq_zero] at hu
      refine ⟨0, W.zero_mem, u₀, ?_⟩
      rw [hu, zero_smul, zero_smul]
    · refine ⟨(∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m, ?_, u₀, ?_⟩
      · have hc : algebraMap C.field K ((∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m) = c := by
          rw [map_div₀, hu, mul_div_assoc, div_self ((_root_.map_ne_zero _).2 hz), mul_one]
        have h3 := (hVW (e ((∑ j, γ' v i j • s j) / (d u₀ / u₀) ^ m))).1 (by rw [he, hc]; exact hCMem)
        rw [ValuationSubring.mem_comap] at h3
        simpa using h3
      · rw [hDiffEq, smul_smul, div_mul_cancel₀ _ hz]

end

end curve_bound_iff_frame_bound

theorem curve_bound_iff_frame_bound : VolumeBoundEquivalenceOfSchemeInputs := by
  intro hCover hPL hS hDerivation4 hTwoVariety2 hMembership9 hDimensions hConstruction5 hParamChange hMassBaseChange E K _ _ _ _ _ _ C j hL X m h hx hm
  letI : Algebra C.field K := j.toAlgebra
  letI : Algebra E K := ((algebraMap Qbar K).comp (algebraMap E Qbar)).toAlgebra
  have : IsScalarTower E Qbar K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (hL.1 a).symm
  obtain ⟨t₀, ht₀⟩ := hx
  exact ⟨curve_bound_iff_frame_bound.frame_bound_of_curve_bound C hS hDerivation4 hTwoVariety2 hMembership9 hConstruction5 hMassBaseChange hPL hL X ht₀ m h,
    curve_bound_iff_frame_bound.curve_bound_of_frame_bound C hS hDerivation4 hTwoVariety2 hMembership9 hDimensions hParamChange hMassBaseChange hL X ht₀ m hm h⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
