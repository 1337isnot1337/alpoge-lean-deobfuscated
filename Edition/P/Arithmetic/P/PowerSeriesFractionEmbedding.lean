/- Reading edition
Shows quotients of elements from a generated power series subring land in a given
subfield, and that polynomials over power series evaluated at a transcendental constant do
not vanish.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework

namespace ArithmeticCore.ValuedFunctionFields.curve2.LabelSymmetryViaExponential

open PowerSeries

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

variable (Ω) in
noncomputable def generatedPowerSeriesSubring (φ : F →+* PowerSeries F) : Subring (PowerSeries F) :=
  Subring.closure (Set.range (PowerSeries.map (algebraMap Ω F)) ∪ Set.range φ)

theorem mem_subfield_of_fraction {K : Type} [Field K] {ι : PowerSeries F →+* K} (hι : Function.Injective ι)
    {E : Subfield K} {ψ : F →+* PowerSeries F}
    (hMapMem16 : ∀ p, ι (PowerSeries.map (algebraMap Ω F) p) ∈ E) (hψ : ∀ f, ι (ψ f) ∈ E) {g : PowerSeries F}
    (hg : ∃ u ∈ generatedPowerSeriesSubring Ω ψ, ∃ v ∈ generatedPowerSeriesSubring Ω ψ, v ≠ 0 ∧ g * v = u) : ι g ∈ E := by
  obtain ⟨u, hu, v, hv, hvSpec, huv⟩ := hg
  have hle : generatedPowerSeriesSubring Ω ψ ≤ E.toSubring.comap ι :=
    Subring.closure_le.mpr (Set.union_subset (Set.range_subset_iff.mpr hMapMem16)
      (Set.range_subset_iff.mpr hψ))
  have hMapNeZero : ι v ≠ 0 := (map_ne_zero_iff ι hι).mpr hvSpec
  have : ι g = ι u / ι v := by rw [eq_div_iff hMapNeZero, ← map_mul, huv]
  rw [this]
  exact E.div_mem (hle hu) (hle hv)

theorem eval_ne_zero_of_transcendental {x : F} (hx : Transcendental Ω x) {p : Polynomial (PowerSeries Ω)}
    (hp : p ≠ 0) : p.eval₂ (PowerSeries.map (algebraMap Ω F)) (PowerSeries.C x) ≠ 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, p.coeff k ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (Polynomial.ext fun k => by simp [h k])
  obtain ⟨n, hn⟩ : ∃ n, PowerSeries.coeff n (p.coeff k) ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (PowerSeries.ext fun n => by simp [h n])
  let q : Polynomial Ω := ∑ i ∈ p.support, Polynomial.monomial i (PowerSeries.coeff n (p.coeff i))
  have hq : q ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.coeff · k) h0
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at this
    exact hn (by simpa [hk] using this)
  intro h
  apply hx
  refine ⟨q, hq, ?_⟩
  have := congrArg (PowerSeries.coeff n) h
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum] at this
  simp only [q, map_sum, Polynomial.aeval_monomial]
  simpa [← map_pow, PowerSeries.coeff_mul_C, PowerSeries.coeff_map] using this

theorem fraction_embedding_of_transcendental [Algebra ℂ Ω] (omegaEmbed : Ω →+* PowerSeries Ω) (fieldEmbed : F →+* PowerSeries F)
    (hd : ∀ c, fieldEmbed (algebraMap Ω F c) = PowerSeries.map (algebraMap Ω F) (omegaEmbed c))
    (hC : ∀ z : ℂ, omegaEmbed (algebraMap ℂ Ω z) = PowerSeries.C (algebraMap ℂ Ω z))
    (x : F) (hx : Transcendental Ω x)
    (h1 : ∀ f, ∃ u ∈ generatedPowerSeriesSubring Ω (PowerSeries.C (R := F)), ∃ v ∈ generatedPowerSeriesSubring Ω (PowerSeries.C (R := F)),
      v ≠ 0 ∧ fieldEmbed f * v = u)
    (h2 : ∀ f, ∃ u ∈ generatedPowerSeriesSubring Ω fieldEmbed, ∃ v ∈ generatedPowerSeriesSubring Ω fieldEmbed, v ≠ 0 ∧ PowerSeries.C f * v = u) :
    ∀ μ ∈ fieldOfModuli Ω F, omegaEmbed μ = PowerSeries.C μ := by
  classical
  intro μ hμ
  let L := FractionRing (PowerSeries Ω)
  let K := AlgebraicClosure (FractionRing (PowerSeries F))
  let ι : PowerSeries F →+* K :=
    (algebraMap (FractionRing (PowerSeries F)) K).comp (algebraMap (PowerSeries F) _)
  have hι : Function.Injective ι := (algebraMap (FractionRing (PowerSeries F)) K).injective.comp
    (IsFractionRing.injective (PowerSeries F) (FractionRing (PowerSeries F)))
  let φ : PowerSeries Ω →+* PowerSeries F := PowerSeries.map (algebraMap Ω F)
  have hφ : Function.Injective φ := PowerSeries.map_injective _ (algebraMap Ω F).injective
  let _ : Algebra L K := (IsFractionRing.lift (A := PowerSeries Ω) (K := L) (g := ι.comp φ)
    (hι.comp hφ)).toAlgebra
  have hLK : ∀ p, algebraMap L K (algebraMap (PowerSeries Ω) L p) = ι (φ p) := fun p =>
    IsFractionRing.lift_algebraMap _ p
  let Ω'' := algebraicClosure L K
  have _ : IsAlgClosed Ω'' := IsAlgClosure.isAlgClosed L
  let ρ : PowerSeries Ω →+* Ω'' := (algebraMap L Ω'').comp (algebraMap _ L)
  have hρ : Function.Injective ρ := (algebraMap L Ω'').injective.comp
    (IsFractionRing.injective (PowerSeries Ω) L)
  have hRhoEq : ∀ p, (ρ p : K) = ι (φ p) := hLK
  let _ : Algebra ℂ Ω'' := (ρ.comp ((PowerSeries.C (R := Ω)).comp (algebraMap ℂ Ω))).toAlgebra
  let i : Ω →ₐ[ℂ] Ω'' := { ρ.comp PowerSeries.C with commutes' := fun _ => rfl }
  let e : Ω →ₐ[ℂ] Ω'' := { ρ.comp omegaEmbed with
    commutes' := fun z => by
      change ρ (omegaEmbed (algebraMap ℂ Ω z)) = ρ (PowerSeries.C (algebraMap ℂ Ω z))
      rw [hC] }
  have key : ∀ (ψ : F →+* PowerSeries F) (g : PowerSeries F),
      (∃ u ∈ generatedPowerSeriesSubring Ω ψ, ∃ v ∈ generatedPowerSeriesSubring Ω ψ, v ≠ 0 ∧ g * v = u) →
      ι g ∈ IntermediateField.adjoin Ω'' (Set.range (ι.comp ψ)) := fun ψ g hg =>
    mem_subfield_of_fraction (E := (IntermediateField.adjoin Ω'' (Set.range (ι.comp ψ))).toSubfield) hι
      (fun p => by rw [← hRhoEq]; exact IntermediateField.algebraMap_mem _ (ρ p))
      (fun f => IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩) hg
  let constantField4 := IntermediateField.adjoin Ω'' (Set.range (ι.comp (PowerSeries.C (R := F))))
  let j : F →+* constantField4 := (ι.comp PowerSeries.C).codRestrict constantField4
    fun f => IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩
  let j' : F →+* constantField4 := (ι.comp fieldEmbed).codRestrict constantField4 fun f => key PowerSeries.C (fieldEmbed f) (h1 f)
  have hTranscendental : Transcendental Ω'' (j x) := by
    have t1 : Transcendental L (ι (PowerSeries.C x)) := by
      rintro ⟨p, hp, hpx⟩
      have hq := IsLocalization.integerNormalization_eval₂_eq_zero (nonZeroDivisors (PowerSeries Ω))
        (algebraMap L K) p hpx
      have hcomp : (algebraMap L K).comp (algebraMap (PowerSeries Ω) L) = ι.comp φ :=
        RingHom.ext hLK
      rw [hcomp, ← Polynomial.hom_eval₂] at hq
      exact eval_ne_zero_of_transcendental hx (mt IsFractionRing.integerNormalization_eq_zero_iff.mp hp)
        (hι (hq.trans (map_zero ι).symm))
    have t2 : Transcendental Ω'' (ι (PowerSeries.C x)) :=
      (Algebra.IsAlgebraic.transcendental_iff L Ω'').mp t1
    exact (transcendental_algebraMap_iff (A := K) (algebraMap constantField4 K).injective).mp t2
  have hj : IsFunctionFieldBaseChange i.toRingHom j := by
    refine ⟨fun a => ?_, ?_, ⟨x, hTranscendental⟩⟩
    · apply Subtype.ext
      change ι (PowerSeries.C (algebraMap Ω F a)) = (ρ (PowerSeries.C a) : K)
      rw [hRhoEq, PowerSeries.map_C]
    · apply IntermediateField.lift_injective constantField4
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
  have hAdjoinTop : IntermediateField.adjoin Ω'' (Set.range j') = ⊤ := by
    apply IntermediateField.lift_injective constantField4
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    apply le_antisymm
    · exact IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun f => (j' f).2)
    · refine IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr fun f => ?_)
      exact key fieldEmbed _ (h2 f)
  have hj' : IsFunctionFieldBaseChange e.toRingHom j' := by
    refine ⟨fun a => ?_, hAdjoinTop, ?_⟩
    · apply Subtype.ext
      change ι (fieldEmbed (algebraMap Ω F a)) = (ρ (omegaEmbed a) : K)
      rw [hRhoEq, hd]
    · by_contra hNonzero
      push Not at hNonzero
      have _ : Algebra.IsAlgebraic Ω'' (IntermediateField.adjoin Ω'' (Set.range j')) :=
        IntermediateField.isAlgebraic_adjoin fun _ ⟨f, hf⟩ => hf ▸
          (not_not.mp (hNonzero f)).isIntegral
      have hmem : j x ∈ IntermediateField.adjoin Ω'' (Set.range j') := hAdjoinTop ▸ trivial
      exact hTranscendental (IntermediateField.isAlgebraic_iff.mp
        (Algebra.IsAlgebraic.isAlgebraic (⟨j x, hmem⟩ : IntermediateField.adjoin Ω'' (Set.range j'))))
  have := hμ Ω'' constantField4 i e j j' hj hj'
  exact (hρ this).symm

end ArithmeticCore.ValuedFunctionFields.curve2.LabelSymmetryViaExponential
