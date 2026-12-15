/- Reading edition
Proves a unimodular sector step for integral models by unpacking an integrality hypothesis
into generic point, chart and range data and then combining these local facts.
-/

import P.SurfaceInequalities.C.ChartDifferentialsOnIntegralModels
import P.SurfaceInequalities.A.AffineChartSectionsOverValuationRing
import P.SurfaceInequalities.L.LogChartReductionProof
import P.SurfaceInequalities.D.DerivationQuotientReductionProof
import P.SurfaceInequalities.S.SmoothPrimeDerivationInput

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential SmoothCurveData TopologicalSpace
open scoped TensorProduct

open ChartDifferentials in
theorem ChartDifferentials : NodalChartsOfIntegral := by
  intro hMain hI E A _ _ _ _ _ _ C _ _ 𝒳 t i hM d hd U δ' h hch
  obtain ⟨_, e, hg, hc, hr, hloc, hrange⟩ := hI E A C 𝒳 t i hM
  have := hM.proper
  have hη : genericPoint 𝒳 ∈ U := hg ▸ h
  obtain ⟨V, hUV, hU, hV, δ, hDeltaPos, hKey, hDeltaN⟩ := hch
  let := (t.appLE V U hUV).hom.toAlgebra
  have hUne : Nonempty U := ⟨⟨_, hη⟩⟩
  let : Algebra A Γ(𝒳, U) := (baseToSections2 t U).toAlgebra
  let γ : Γ(𝒳, U) →+* C.field := genericPointMap2 C i U h
  have hγ : ∀ a, e (𝒳.presheaf.germ U _ hη a) = γ a := hr U hη h
  have hGammaInj : Function.Injective γ := fun a b hab =>
    germ_injective_of_isIntegral 𝒳 _ hη (e.injective (by rw [hγ, hγ, hab]))
  have hGammaAlgebraMap : ∀ a : A, γ (baseToSections2 t U a) = algebraMap A C.field a := fun a => by
    rw [← hγ, ← hc]
    exact congrArg e (germ_constMap t U hη a)
  let ψ : Γ(𝒳, U) →ₐ[A] C.field := { γ with commutes' := hGammaAlgebraMap }
  have hGammaMemRange : ∀ a, γ a ∈ ψ.range := fun a => ⟨a, rfl⟩
  obtain ⟨hS1, hS2, hSections⟩ := hMain.sections A 𝒳 t U hη
  obtain ⟨hSFirst, hSFour⟩ := hSections hU
  obtain ⟨-, eL, hExpAux⟩ := hMain.baseData13 E C
  have hRationalF := (hMain.local_sections 𝒳).2.2 U hη
  have hEConstants : ∀ a : A, e (constants2 t a) = algebraMap E C.field (algebraMap A E a) := fun a => by
    rw [hc, IsScalarTower.algebraMap_apply A E C.field]
  have hConstNeZero : ∀ a : A, a ≠ 0 → constants2 t a ≠ 0 := fun a ha h0 => by
    have := hEConstants a
    rw [h0, map_zero, eq_comm, map_eq_zero_iff _ (algebraMap E C.field).injective,
      map_eq_zero_iff _ (IsFractionRing.injective A E)] at this
    exact ha this
  have hmem : ∀ x f, f ∈ (eL x).1 ↔ e.symm f ∈ localRing2 (i x) := fun x f => by
    rw [← hloc x, e.apply_symm_apply]
    show f ∈ (eL x).1.toSubring ↔ _
    rw [(hExpAux x).1]
  have hRangeSubset : ∀ x, i x ∈ U → (ψ.range : Set C.field) ⊆ (eL x).1 := fun x hx b hb => by
    obtain ⟨s, rfl⟩ := hb
    refine (hmem x _).mpr ?_
    change e.symm (γ s) ∈ _
    rw [← hγ, e.symm_apply_apply]
    exact (hRationalF s _ hx).1
  have hFracRing : IsFractionRing ψ.range C.field := by
    have : FaithfulSMul ψ.range C.field :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
    have hfr := functionField_isFractionRing_of_isAffineOpen 𝒳 U hU
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := Γ(𝒳, U)) (e.symm z)
    refine ⟨ψ.rangeRestrict a, ψ.rangeRestrict b, ?_⟩
    have : z = e (e.symm z) := (e.apply_symm_apply z).symm
    rw [this, ← hab, map_div₀]
    exact congrArg₂ (· / ·) (hγ a) (hγ b)
  obtain ⟨θ, hφ⟩ := exists_smul_factor_of_dualising_nodal hMain.cramer δ hKey hDeltaN γ hGammaInj (fun a => d (γ a)) (fun a b => by simp)
    (fun a b => by rw [map_mul, Derivation.leibniz]) (fun a => by
      obtain ⟨r, hr⟩ := base_proof U t hUV hη a
      obtain ⟨x, y, hxy⟩ := base_elem_eq_div t r
      have : γ (algebraMap _ _ a) = algebraMap E C.field (algebraMap A E x / algebraMap A E y) := by
        rw [← hγ, map_div₀, ← hEConstants, ← hEConstants, ← map_div₀, ← hxy]
        exact congrArg e hr
      rw [this, Derivation.map_algebraMap])
  simp only [smul_eq_mul] at hφ
  have hNotAllZero : ¬ ∀ a, d (γ a) = 0 := by
    intro h
    apply hd
    ext z
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := ψ.range) z
    rw [Derivation.zero_apply]
    have hy0 : algebraMap ψ.range C.field y ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    obtain ⟨a, ha⟩ := x.2
    obtain ⟨b, hb⟩ := y.2
    refine Scheme.log_chart_reduction_proof.deriv_eq_zero_of_mul_eq d hy0 (div_mul_cancel₀ _ hy0) ?_ ?_
    · show d (x : C.field) = 0
      rw [← ha]; exact h a
    · show d (y : C.field) = 0
      rw [← hb]; exact h b
  have hThetaNeZero : θ ≠ 0 := fun h0 => hNotAllZero fun a => by rw [hφ a, h0, mul_zero]
  have hex : ∃ b, γ (δ b) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hNotAllZero fun a => by rw [hφ a, hc a, zero_mul]
  have hDivMemRange : ∀ a ∈ ψ.range, d a / θ ∈ ψ.range := by
    rintro _ ⟨x, rfl⟩
    change d (γ x) / θ ∈ _
    rw [hφ x, mul_div_cancel_right₀ _ hThetaNeZero]
    exact hGammaMemRange _
  have hft : Algebra.FiniteType Γ(Spec (.of A), V) Γ(𝒳, U) := by
    obtain ⟨n, P, -⟩ := hKey
    exact P.toGenerators.finiteType
  have hValSubringKey : ∀ W : ValuationSubring C.field, SmoothCurveData.Over E W → (ψ.range : Set C.field) ⊆ W →
      ∃ x, i x ∈ U ∧ ∀ z, z ∈ W ↔ e.symm z ∈ localRing2 (i x) := by
    intro W hW hRangeSub
    let W' : ValuationSubring 𝒳.functionField := W.comap e.toRingHom
    have hUSubW : regularFunctions U ⊆ W' := by
      rintro _ ⟨_, s, rfl⟩
      show e _ ∈ W
      rw [hγ]
      exact hRangeSub (hGammaMemRange s)
    obtain ⟨y, hyU, hyMemW, hySpec⟩ := hSFour W' hUSubW
    have hyr : y ∈ Set.range i := (hrange y).mpr ((Submodule.eq_bot_iff _).mpr fun a hay => by
      by_contra ha
      refine (mem_basicOpen_constMap_iff t U a y hyU).mp ((hRationalF _ y hyU).2.mp ?_) hay
      erw [germ_constMap t U hη a]
      refine ⟨hConstNeZero a ha, (hS2 _).mp (hS1 a) y hyU, ?_⟩
      apply hySpec _ ((hS2 _).mp (hS1 a) y hyU)
      rw [Scheme.affine_chart_reduction_proof.valuation_eq_one_iff_mem_and_inv_mem2 W' (hConstNeZero a ha)]
      constructor
      · show e (constants2 t a) ∈ W
        rw [hEConstants]; exact hW _
      · show e (constants2 t a)⁻¹ ∈ W
        rw [map_inv₀, hEConstants, ← map_inv₀]; exact hW _)
    obtain ⟨x, rfl⟩ := hyr
    have hVW : ∀ f ∈ (eL x).1, f ∈ W := fun f hf => by
      have := hyMemW ((hmem x f).mp hf)
      simpa [W'] using this
    refine ⟨x, hyU, fun z => ⟨fun hz => (hmem x z).mp ?_, fun hz => hVW z ((hmem x z).mpr hz)⟩⟩
    rcases (eL x).1.mem_or_inv_mem z with h | h
    · exact h
    by_cases hzZero5 : z = 0
    · rw [hzZero5]; exact zero_mem _
    have hValInvOne : W'.valuation (e.symm z⁻¹) = 1 := by
      rw [Scheme.affine_chart_reduction_proof.valuation_eq_one_iff_mem_and_inv_mem2 W' (by simpa using hzZero5)]
      constructor
      · show e (e.symm z⁻¹) ∈ W
        simpa using hVW _ h
      · show e (e.symm z⁻¹)⁻¹ ∈ W
        simpa using hz
    have := hySpec _ ((hmem x _).mp h) hValInvOne
    rw [hmem]; simpa using this
  refine ⟨ψ.range, θ, rfl, ⟨hThetaNeZero, ?_, hFracRing, ?_, hDivMemRange, ?_, ?_, ?_, ?_⟩, fun a => hDeltaPos a ▸ hφ a⟩
  · have : Algebra.FiniteType A Γ(𝒳, U) := RingHom.finiteType_algebraMap.mp (constMap_finiteType t U hU)
    exact Algebra.FiniteType.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  · intro k _ _
    have hReducedApp := geometrically_reduced_sections t U hM.reduced hU k
    let E : k ⊗[A] ψ.range ≃ₐ[A] Γ(𝒳, U) ⊗[A] k :=
      (Algebra.TensorProduct.congr AlgEquiv.refl (AlgEquiv.ofInjective ψ hGammaInj).symm).trans
        (Algebra.TensorProduct.comm A k Γ(𝒳, U))
    exact isReduced_of_injective E.toAlgHom E.injective
  · intro W hW
    obtain ⟨u, hu1, hu2, hu3⟩ :=
      Scheme.derivation_quotient_reduction_proof hMain.toSchemeInputs _ _ _ δ γ hft hDeltaN hex hGammaInj W (fun b => hW (hGammaMemRange b))
    refine ⟨γ u / γ (δ u), hu3, γ u, ?_⟩
    rw [hφ u]
    field_simp
  · intro z hz
    by_contra hn
    let I : Ideal Γ(𝒳, U) :=
      { carrier := {b | γ b * z ∈ ψ.range}
        add_mem' := fun {a b} ha hb => by
          show γ (a + b) * z ∈ ψ.range
          rw [map_add, add_mul]
          exact add_mem ha hb
        zero_mem' := by
          show γ 0 * z ∈ ψ.range
          rw [map_zero, zero_mul]
          exact zero_mem _
        smul_mem' := fun c a ha => by
          show γ (c * a) * z ∈ ψ.range
          rw [map_mul, mul_assoc]
          exact mul_mem (hGammaMemRange c) ha }
    obtain ⟨p, hp, hIp, hpd⟩ := I.exists_le_prime_disjoint ((nonZeroDivisors A).map (baseToSections2 t U)) (by
      rw [Set.disjoint_left]
      rintro _ hb ⟨c, hc, rfl⟩
      refine hn ⟨c, nonZeroDivisors.ne_zero hc, ?_⟩
      rw [Algebra.smul_def, ← hGammaAlgebraMap]
      exact hb)
    let y : 𝒳 := hU.fromSpec (⟨p, hp⟩ : PrimeSpectrum Γ(𝒳, U))
    have hyU : y ∈ U := by
      have : y ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
      rwa [hU.range_fromSpec] at this
    have hyb : ∀ s : Γ(𝒳, U), y ∈ 𝒳.basicOpen s ↔ s ∉ p := fun s => by
      change (⟨p, hp⟩ : PrimeSpectrum Γ(𝒳, U)) ∈ hU.fromSpec ⁻¹ᵁ 𝒳.basicOpen s ↔ _
      rw [hU.fromSpec_preimage_basicOpen]
      rfl
    obtain ⟨x, hx⟩ := (hrange y).mpr ((Submodule.eq_bot_iff _).mpr fun a hay => by
      by_contra ha
      refine (mem_basicOpen_constMap_iff t U a y hyU).mp ((hyb _).mpr fun hap => ?_) hay
      exact Set.disjoint_left.mp hpd hap ⟨a, mem_nonZeroDivisors_of_ne_zero ha, rfl⟩)
    have hzx := (hmem x z).mp (hz _ (eL x).2 (hRangeSubset x (hx ▸ hyU)))
    rw [hx] at hzx
    obtain ⟨_, ⟨_, s, rfl⟩, hs0, hsMem22, _, b, hb⟩ := hSFirst y hyU _ hzx
    refine (hyb s).mp ((hRationalF s y hyU).2.mp ⟨hs0, (hRationalF s y hyU).1, hsMem22⟩) (hIp ⟨b, ?_⟩)
    change γ b = γ s * z
    rw [← hγ, ← hγ, hb, map_mul, e.apply_symm_apply]
  · intro W hWOpen2 hW z hz
    obtain ⟨x, hx, hWx⟩ := hValSubringKey W hWOpen2 hW
    obtain ⟨_, ⟨_, s, rfl⟩, hs0, hsMem22, _, b, hb⟩ := hSFirst _ hx _ ((hWx z).mp hz)
    have hb' : γ b = γ s * z := by rw [← hγ, ← hγ, hb, map_mul, e.apply_symm_apply]
    have hGammaSNeZero : γ s ≠ 0 := by rw [← hγ]; simpa using hs0
    have hsi : (γ s)⁻¹ ∈ W := by rw [hWx, ← hγ]; simpa using hsMem22
    have h1 : d (γ s * z) / θ ∈ W := hW (hDivMemRange _ (hb' ▸ hGammaMemRange b))
    have h2 : d (γ s) / θ ∈ W := hW (hDivMemRange _ (hGammaMemRange s))
    have heq : d z / θ = (γ s)⁻¹ * (d (γ s * z) / θ - z * (d (γ s) / θ)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [heq]
    exact mul_mem hsi (sub_mem h1 (mul_mem hz h2))
  · intro W hWOpen2 hW
    obtain ⟨x, hx, hWx⟩ := hValSubringKey W hWOpen2 hW
    have hStalkSmooth := (formallySmooth_stalkMap_iff V hV U hU hUV hx).mp (smooth_chart_consequence C hM.fibre x)
    have : IsDomain Γ(𝒳, U) := IsIntegral.component_integral U
    have hDeltaNeZero : δ ≠ 0 := by
      rintro rfl
      obtain ⟨b, hb⟩ := hex
      exact hb (by simp)
    obtain ⟨b, hb⟩ := Scheme.smooth_prime_has_derivation_proof hMain.toSchemeInputs _ _ δ hKey hDeltaNeZero (hU.primeIdealOf ⟨_, hx⟩).asIdeal hStalkSmooth
    have hbo : i x ∈ 𝒳.basicOpen (δ b) := by
      rw [← PrimeSpectrum.mem_basicOpen, ← hU.fromSpec_preimage_basicOpen] at hb
      have hb' : hU.fromSpec (hU.primeIdealOf ⟨_, hx⟩) ∈ 𝒳.basicOpen (δ b) := hb
      rwa [hU.fromSpec_primeIdealOf] at hb'
    obtain ⟨h0, -, hinv⟩ := (hRationalF _ _ hx).2.mpr hbo
    have hGammaDeltaNeZero : γ (δ b) ≠ 0 := by rw [← hγ]; simpa using h0
    refine ⟨γ b, hGammaMemRange b, by rw [hφ]; exact mul_ne_zero hGammaDeltaNeZero hThetaNeZero, ?_⟩
    have : θ / d (γ b) = (γ (δ b))⁻¹ := by rw [hφ]; field_simp
    rw [this, hWx, ← hγ]
    simpa using hinv

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
