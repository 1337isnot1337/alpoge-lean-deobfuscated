/- Reading edition
Identifies global sections with an explicit lattice, relates wedge index to lattice index,
scales unimodular minima, and combines these to compare frame degrees and their behaviour
under finite base change.
-/

import P.SurfaceInequalities.C.CMFieldPluriformCharacterization

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurveData
open Scheme (IsRegular3)
open scoped ENNReal NNReal TensorProduct

structure SchemeEstimates : Prop extends GaloisBasis where
  baseData16 : HeightBoundIffMatrixBound
  periodData : MatrixBoundDescends
  scaleData2 : MatrixBoundAttained
  latticeData : SectionsEqLattice
  lattice : SectionLatticeExistence
  index : LatticeIndexDeterminantFormula
  wedge : WedgeIndexEqQuotientCard
  gauge : CoefficientNormProperties
  pointData5 : UnimodularMinimumProperties
  points : EmbeddingMassScaling
  sectionData2 : PluricanonicalDimension
  section_identities : SectionIdentities2

namespace FrameDegreeComparison
section
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] {C : SmoothCurveData E}
  {C' : SmoothCurveData L} {p : C'.X ⟶ C.X} {d : Derivation E C.field C.field} {t : C.field}

theorem exists_normalized_derivation_base_change (k : GaloisBasis) (hp : IsBaseChange2 p) (ht : Transcendental E t) (hd : ∀ u, D E _ u = d u • D E _ t) :
    ∃ (_ : Algebra C.field C'.field) (_ : Algebra E C'.field) (_ : IsScalarTower E C.field C'.field)
      (_ : IsScalarTower E L C'.field) (d' : Derivation L C'.field C'.field),
      IntermediateField.adjoin L (Set.range (algebraMap C.field C'.field)) = ⊤ ∧
      (∀ a, d' (algebraMap C.field C'.field a) = algebraMap C.field C'.field (d a)) ∧
      (∀ u, D L _ u = d' u • D L _ (algebraMap C.field C'.field t)) ∧ d' (algebraMap C.field C'.field t) = 1 ∧
        Transcendental L (algebraMap C.field C'.field t) := by
  obtain ⟨i, hi1, hiSecond, -⟩ := k.baseChange7 E L C C' p hp
  let a1 : Algebra C.field C'.field := i.toAlgebra
  let a2 : Algebra E C'.field := ((algebraMap L C'.field).comp (algebraMap E L)).toAlgebra
  have a3 : IsScalarTower E C.field C'.field := IsScalarTower.of_algebraMap_eq fun a => (hi1 a).symm
  have hTower : IsScalarTower E L C'.field := IsScalarTower.of_algebraMap_eq fun a => rfl
  have h := ((k.familyData E C.field L C'.field (k.curveFieldComparison E C).1 inferInstance hiSecond).2.2 t ht).1
  obtain ⟨d', h1, h2, -⟩ := Scheme.transcendental_pluriform_reduction_proof k.toSchemeInputs L C' _ h
  refine ⟨a1, a2, a3, hTower, d', hiSecond, fun a => ?_, h2, h1, h⟩
  let δ : Derivation E C.field C'.field := (d'.restrictScalars E).compAlgebraMap C.field
  have key : δ a = d a • δ t := by
    rw [← Derivation.liftKaehlerDifferential_comp_D, hd a, LinearMap.map_smul,
      Derivation.liftKaehlerDifferential_comp_D]
  exact key.trans (by rw [show δ t = 1 from h1, Algebra.smul_def, mul_one])

theorem descentMultiplicity (k : SchemeEstimates) (hp : IsBaseChange2 p) {m : ℕ} (hm : 0 < m) {h : ℝ} (hV : DeterminantHeightBound C' m (finrank E L * h)) :
    DeterminantHeightBound C m h := by
  obtain ⟨t, ht, -⟩ := (k.curveFieldComparison E C).1.1
  obtain ⟨d, d1, d2, -⟩ := Scheme.transcendental_pluriform_reduction_proof k.toSchemeInputs E C t ht
  obtain ⟨_, _, _, _, d', e1, e2, hGradedEq2, hBoundLe17, hExtension30⟩ := exists_normalized_derivation_base_change k.toGaloisBasis hp ht d2
  exact (k.baseData16 E C d t m h ht d1 d2 hm).2 (k.periodData E _ (k.curveFieldComparison E C).1 d t m ht d1 d2 hm L _ d' e1 e2 hGradedEq2 h
    ((k.baseData16 L C' d' _ m _ hExtension30 hBoundLe17 hGradedEq2 hm).1 hV))

end

section
variable {F E L : Type} [Field F] [Field E] [Field L] [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
  {C : SmoothCurveData F} {C' : SmoothCurveData E} {C'' : SmoothCurveData L}

theorem spec_algebra_map_comp : spec (algebraMap E L) ≫ spec (algebraMap F E) = spec (algebraMap F L) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

theorem comp {p : C'.X ⟶ C.X} {q : C''.X ⟶ C'.X} (hp : IsBaseChange2 p) (hq : IsBaseChange2 q) :
    IsBaseChange2 (q ≫ p) := by
  have h := IsPullback.paste_horiz hq hp
  rwa [spec_algebra_map_comp] at h

theorem exists_base_change_between_base_changes {p : C'.X ⟶ C.X} {r : C''.X ⟶ C.X} (hp : IsBaseChange2 p) (hr : IsBaseChange2 r) :
    ∃ q : C''.X ⟶ C'.X, IsBaseChange2 q :=
  ⟨_, IsPullback.of_right' (h₂₁ := spec (algebraMap E L)) (by rwa [spec_algebra_map_comp]) hp⟩

end

theorem exists_common_number_field_extension (F E L : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra F E] [Algebra F L] : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra E M) (_ : Algebra L M)
      (_ : Algebra F M), IsScalarTower F E M ∧ IsScalarTower F L M := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (E ⊗[F] L)
  let _ := Ideal.Quotient.field I
  let a : Algebra L (E ⊗[F] L ⧸ I) :=
    ((Ideal.Quotient.mkₐ F I).comp Algebra.TensorProduct.includeRight).toRingHom.toAlgebra
  have : Module.Finite E (E ⊗[F] L ⧸ I) :=
    .of_surjective (Ideal.Quotient.mkₐ E I).toLinearMap (Ideal.Quotient.mkₐ_surjective E I)
  exact ⟨E ⊗[F] L ⧸ I, inferInstance, NumberField.of_module_finite E _, inferInstance, a, inferInstance, inferInstance,
    .of_algebraMap_eq fun x => (((Ideal.Quotient.mkₐ F I).comp Algebra.TensorProduct.includeRight).commutes x).symm⟩

theorem exists_number_field_extension_sqrt_neg_one (E : Type) [Field E] [NumberField E] : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L)
    (i : L), i ^ 2 = -1 := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure E) two_pos
  have : FiniteDimensional E (IntermediateField.adjoin E {i}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral i)
  exact ⟨IntermediateField.adjoin E {i}, inferInstance, NumberField.of_module_finite E _, inferInstance,
    IntermediateField.AdjoinSimple.gen E i, Subtype.ext hi⟩

theorem degree_eq_lattice_degree_div_finrank (k : SchemeEstimates) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {C : SmoothCurveData F} {C' : SmoothCurveData E} {p : C'.X ⟶ C.X} (hp : IsBaseChange2 p)
    {d : Derivation E C'.field C'.field} {t : C'.field} {m n : ℕ} {M : Submodule (𝓞 E) C'.field} {s : Fin n → C'.field}
    (ht : Transcendental E t) (d1 : d t = 1) (d2 : ∀ u, D E _ u = d u • D E _ t) (hm : 0 < m) (hA : HasChartCover d)
    (hM : (M : Set C'.field) = integralLogForms d m) (hs : IsSectionBasis d m s) (hs' : ∀ j, s j ∈ M) :
    degree3 C m = latticeLogVolume M m s t / finrank F E := by
  have pos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 finrank_pos
  refine IsLeast.csInf_eq ⟨fun L _ _ _ hLProp hLAux hL => ?_, fun h hh => ?_⟩
  · obtain ⟨N, _, _, _, _, _, _, _⟩ := exists_common_number_field_extension F E L
    obtain ⟨⟨C'', q, hq⟩, -⟩ := k.curve_base_change_properties E N C'
    obtain ⟨r, hr⟩ := exists_base_change_between_base_changes hL (comp hp hq)
    obtain ⟨_, _, _, _, d', e1, e2, hGradedEq2, hBoundLe17, hExtension30⟩ := exists_normalized_derivation_base_change k.toGaloisBasis hq ht d2
    refine descentMultiplicity k hr hm ((k.baseData16 N C'' d' _ m _ hExtension30 hBoundLe17 hGradedEq2 hm).2 ?_)
    convert (k.scaleData2 E _ (k.curveFieldComparison E C').1 d t m ht d1 d2 hm N _ d' e1 e2 hGradedEq2 hA M n s hM hs hs').1 using 1
    have h1 : (finrank F L : ℝ) * finrank L N = finrank F E * finrank E N := by
      exact_mod_cast (finrank_mul_finrank F L N).trans (finrank_mul_finrank F E N).symm
    rw [← mul_assoc, mul_comm (finrank L N : ℝ), h1]
    field_simp
  · obtain ⟨N, _, _, _, hi⟩ := exists_number_field_extension_sqrt_neg_one E
    let _ : Algebra F N := ((algebraMap E N).comp (algebraMap F E)).toAlgebra
    have : IsScalarTower F E N := .of_algebraMap_eq fun _ => rfl
    obtain ⟨⟨C'', q, hq⟩, -⟩ := k.curve_base_change_properties E N C'
    obtain ⟨_, _, _, _, d', e1, e2, hGradedEq2, hBoundLe17, hExtension30⟩ := exists_normalized_derivation_base_change k.toGaloisBasis hq ht d2
    have h1 := (k.scaleData2 E _ (k.curveFieldComparison E C').1 d t m ht d1 d2 hm N _ d' e1 e2 hGradedEq2 hA M n s hM hs hs').2 hi _
      ((k.baseData16 N C'' d' _ m _ hExtension30 hBoundLe17 hGradedEq2 hm).1 (hh N C'' _ (comp hp hq)))
    rw [← finrank_mul_finrank F E N, Nat.cast_mul, mul_comm (finrank F E : ℝ), mul_assoc] at h1
    exact (div_le_iff₀' pos).2 (le_of_mul_le_mul_left h1 (Nat.cast_pos.2 finrank_pos))

variable {E : Type} [Field E] [NumberField E] {C : SmoothCurveData E} {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
  {i : C.X ⟶ 𝒳} {m : ℕ}

theorem exists_lattice_iso_sections (k : SchemeEstimates) (hf : IsAdaptedModel C f i) (hm : 0 < m) {t : C.field} (ht : Transcendental E t) :
    ∃ (d : Derivation E C.field C.field) (M : Submodule (𝓞 E) C.field) (e : M ≃ₗ[𝓞 E] integralDifferentialLattice C f i m), d t = 1 ∧
      (∀ u, D E _ u = d u • D E _ t) ∧ HasChartCover d ∧ (M : Set C.field) = integralLogForms d m ∧ M.FG ∧
      (∀ φ, IsRegular3 d m φ ↔ φ ∈ Submodule.span E (M : Set C.field)) ∧ ∀ φ, (e φ).1 = φ.1 • power2 E m (D E _ t) := by
  obtain ⟨d, d1, d2, -⟩ := Scheme.transcendental_pluriform_reduction_proof k.toSchemeInputs E C t ht
  obtain ⟨hA, hH⟩ := k.latticeData E C 𝒳 f i m hf hm d t ht d1 d2
  obtain ⟨M, m1, hLatticeBasis, hLatticeBound3⟩ := k.lattice E _ (k.curveFieldComparison E C).1 d t m ht d1 d2 hm hA
  let g : C.field ≃ₗ[𝓞 E] ⨂[C.field]^m Ω[C.field⁄E] := (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton C.field _ (power2 E m (D E _ t))) (height_equivalence_input_holds.bijective_smul_power_differential C k.toGaloisBasis ht m)).restrictScalars _
  refine ⟨d, M, g.ofSubmodules M _ ?_, d1, d2, hA, m1, hLatticeBasis, hLatticeBound3, fun _ => rfl⟩
  ext ω
  obtain ⟨φ, rfl⟩ := g.surjective ω
  rw [Submodule.mem_map_equiv, g.symm_apply_apply, ← SetLike.mem_coe, m1]
  exact (hH φ).symm

theorem index_eq_card_quotient_of_linear_equiv {R V N : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N]
    {M : Submodule R V} (e : M ≃ₗ[R] N) {n : ℕ} (s : Fin n → M) :
    index M (fun j => (s j).1) = Nat.card (N ⧸ Submodule.span R (.range fun j => e (s j))) := by
  have h : (Submodule.span R (.range fun j => (s j).1)).submoduleOf M = Submodule.span R (.range s) := by
    rw [Submodule.submoduleOf, show (fun j => (s j).1) = M.subtype ∘ s from rfl, Set.range_comp, ← Submodule.map_span,
      Submodule.comap_map_eq_of_injective M.injective_subtype]
  refine Eq.trans (b := Nat.card (M ⧸ (Submodule.span R (.range fun j => (s j).1)).submoduleOf M)) rfl ?_
  rw [h]
  exact Nat.card_congr (Submodule.Quotient.equiv _ _ e (by
    rw [Submodule.map_span, ← Set.range_comp]; rfl)).toEquiv

theorem exists_derivation_lattice_of_frame (k : SchemeEstimates) (hf : IsAdaptedModel C f i) (hm : 0 < m) {n : ℕ} {ξ : Fin n → integralDifferentialLattice C f i m} {s : Fin n → C.field}
    {t : C.field} (h : IsFrame2 C f i m ξ s t) : ∃ (d : Derivation E C.field C.field) (M : Submodule (𝓞 E) C.field),
      d t = 1 ∧ (∀ u, D E _ u = d u • D E _ t) ∧ HasChartCover d ∧ (M : Set C.field) = integralLogForms d m ∧ IsSectionBasis d m s ∧
      (∀ j, s j ∈ M) ∧ index M s ≠ 0 ∧ wedgeIndex2 (𝓞 E) ξ = index M s ∧
        index M s = Nat.card (integralDifferentialLattice C f i m ⧸ Submodule.span (𝓞 E) (.range ξ)) := by
  obtain ⟨d, M, e, d1, d2, hA, m1, hLatticeBasis, hLatticeBound3, he⟩ := exists_lattice_iso_sections k hf hm h.coordinate
  obtain ⟨r, rfl⟩ : ∃ r : Fin n → M, ξ = fun j => e (r j) := ⟨fun j => e.symm (ξ j), by simp⟩
  obtain rfl : s = fun j => (r j).1 := funext fun j =>
    (height_equivalence_input_holds.bijective_smul_power_differential C k.toGaloisBasis h.coordinate m).1 ((h.eq j).symm.trans (he _))
  have : Module.Finite (𝓞 E) M := Module.Finite.iff_fg.2 hLatticeBasis
  have : Module.Finite (𝓞 E) (integralDifferentialLattice C f i m) := .equiv e
  have : IsTorsionFree (𝓞 E) (integralDifferentialLattice C f i m) := e.symm.injective.moduleIsTorsionFree _ (map_smul e.symm)
  have r1 : LinearIndependent (𝓞 E) r := LinearIndependent.of_comp e.toLinearMap h.independent
  have r2 : LinearIndependent E fun j => (r j).1 :=
    (LinearIndependent.iff_fractionRing (𝓞 E) E).1 (r1.map' M.subtype M.ker_subtype)
  have hSubSpan : (M : Set C.field) ⊆ Submodule.span E (.range fun j => (r j).1) := fun φ hφ => by_contra fun hn => by
    have h1 := (LinearIndependent.iff_fractionRing (𝓞 E) E).2 (linearIndependent_finCons.2 ⟨r2, hn⟩)
    have h2 : LinearIndependent (𝓞 E) (Fin.cons ⟨φ, hφ⟩ r : Fin (n + 1) → M) :=
      .of_comp M.subtype (by rwa [Fin.comp_cons])
    simpa [e.finrank_eq, h.rank] using h2.fintype_card_le_finrank
  refine ⟨d, M, d1, d2, hA, m1, ⟨r2, fun φ => (hLatticeBound3 φ).trans ⟨fun hφ => Submodule.span_le.2 hSubSpan hφ,
    fun hφ => Submodule.span_mono ?_ hφ⟩⟩, fun j => (r j).2, (k.index E _ M n _ hLatticeBasis r2 (fun j => (r j).2) hSubSpan).1,
    (k.wedge E _ n _ h.rank h.independent).trans (index_eq_card_quotient_of_linear_equiv e r).symm, index_eq_card_quotient_of_linear_equiv e r⟩
  rintro _ ⟨j, rfl⟩
  exact (r j).2

theorem wedge_norm_eq_rpow_mul_mass_factor (k : SchemeEstimates) (hm : 0 < m) {n : ℕ} {s : Fin n → C.field} {t : C.field} (ht : Transcendental E t)
    (σ : E →+* ℂ) (hg : IsHomogeneousGauge m (embeddingNormIntegral σ m s t)) {a : ℝ≥0} (ha : 0 < a) :
    wedgeNorm2 C a σ m s t = a ^ (n * m / 2 : ℝ) * unimodularMinimum m (embeddingNormIntegral σ m s t) := by
  rw [← (k.pointData5 m n _ hm hg).2.2.1 a ha]
  simp only [wedgeNorm2, unimodularMinimum, k.points E C a σ m n s t _ ht]

end FrameDegreeComparison
open FrameDegreeComparison

theorem FrameDegreeComparison (k : SchemeEstimates) : DegreeFormula := by
  intro F E _ _ _ _ _ C C' p 𝒳 f i hp hf m n ξ s t a hm h ha
  obtain ⟨d, M, d1, d2, hA, hM, hs, hs', -, hw, -⟩ := exists_derivation_lattice_of_frame k hf hm h
  have hg := fun σ => (k.gauge E _ (k.curveFieldComparison E C').1 d t m h.coordinate d1 d2 hm σ n s).2.2 hs
  have h1 : ∀ σ, Real.log (wedgeNorm2 C' a σ m s t).toReal =
      n * m / 2 * Real.log a + Real.log (unimodularMinimum m (embeddingNormIntegral σ m s t)).toReal := fun σ => by
    have h2 := k.pointData5 m n _ hm (hg σ)
    have h3 : (0 : ℝ) < a := ha
    rw [wedge_norm_eq_rpow_mul_mass_factor k hm h.coordinate σ (hg σ) ha, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
      Real.log_mul (Real.rpow_pos_of_pos h3 _).ne' (ENNReal.toReal_pos h2.1.ne' h2.2.1.ne).ne', Real.log_rpow h3]
  have pos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 finrank_pos
  rw [degree_eq_lattice_degree_div_finrank k hp h.coordinate d1 d2 hm hA hM hs hs', detDegree2, latticeLogVolume, hw]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]
  rw [← finrank_mul_finrank ℚ F E, Nat.cast_mul]
  field_simp
  ring

theorem frame_degree_properties (k : SchemeEstimates) : FrameDegreeProperties := by
  intro E _ _ C 𝒳 f i m hf hm
  refine ⟨fun t ht => ?_, fun n ξ s t a h ha => ?_⟩
  · obtain ⟨d, M, e, -, -, -, -, hLatticeBasis, -, he⟩ := exists_lattice_iso_sections k hf hm ht
    have : Module.Finite (𝓞 E) M := Module.Finite.iff_fg.2 hLatticeBasis
    obtain ⟨r, hr⟩ := exists_linearIndependent_of_le_finrank (R := 𝓞 E) (M := M) le_rfl
    exact ⟨_, fun j => e (r j), fun j => r j, e.finrank_eq.symm, hr.map' e.toLinearMap e.ker, ht, fun j => he _⟩
  obtain ⟨d, M, d1, d2, hA, hM, hs, hs', h0, hw, hc⟩ := exists_derivation_lattice_of_frame k hf hm h
  have hg := fun σ => k.gauge E _ (k.curveFieldComparison E C).1 d t m h.coordinate d1 d2 hm σ n s
  have a0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha.ne'
  refine ⟨hw ▸ h0, hw.trans hc, fun σ => ?_, fun σ c => ?_, fun tau s' t' h' => ?_⟩
  · have h1 := (hg σ).2.2 hs
    have h2 := k.pointData5 m n _ hm h1
    rw [wedge_norm_eq_rpow_mul_mass_factor k hm h.coordinate σ h1 ha]
    refine ⟨ENNReal.mul_pos (ENNReal.rpow_pos (pos_iff_ne_zero.2 a0) ENNReal.coe_ne_top).ne' h2.1.ne',
      ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top) h2.2.1, fun c hc => ?_⟩
    rw [k.points E C a σ m n s t _ h.coordinate]
    exact ⟨ENNReal.mul_pos a0 (h1.pos c hc).ne', ENNReal.mul_lt_top ENNReal.coe_lt_top (h1.finite c)⟩
  · rw [k.points E C a σ m n s t _ h.coordinate, (hg σ).1, k.basicInput]
  · have hp : IsBaseChange2 (𝟙 C.X) := by
      simpa [SmoothCurveData.IsBaseChange2] using IsPullback.id_horiz C.hom
    simpa using (FrameDegreeComparison k E E C C _ 𝒳 f i hp hf m n tau s' t' 1 hm h' one_pos).symm.trans
      (FrameDegreeComparison k E E C C _ 𝒳 f i hp hf m n ξ s t a hm h ha)

theorem frame_degree_base_change (k : SchemeEstimates) : RankEq2 := by
  intro F E _ _ _ _ _ C C' p 𝒳 f i hp hf hg
  rw [← ((k.curve_base_change_properties F E C).2 C' p hp).1] at hg ⊢
  have h : ∀ m, 0 < m → finrank (𝓞 E) (integralDifferentialLattice C' f i m) = finrank E (C'.pluriforms2 ∅ m) := fun m hm => by
    obtain ⟨t, ht, -⟩ := (k.curveFieldComparison E C').1.1
    obtain ⟨n, ξ, s, h⟩ := (frame_degree_properties k E C' 𝒳 f i m hf hm).1 t ht
    obtain ⟨d, M, d1, -, -, -, hs, -⟩ := exists_derivation_lattice_of_frame k hf hm h
    rw [h.rank, ← (height_equivalence_input_holds.span_eq_pluriforms_iff_coefficients C' k.toGaloisBasis ht d1 m s).2 hs.2, finrank_span_eq_card, Fintype.card_fin]
    exact hs.1.map' ((LinearMap.toSpanSingleton C'.field _ (power2 E m (D E _ t))).restrictScalars E)
      (LinearMap.ker_eq_bot.2 (height_equivalence_input_holds.bijective_smul_power_differential C' k.toGaloisBasis ht m).1)
  exact ⟨(h 1 one_pos).trans (k.sectionData2 E C' hg).1, fun m hm => (h m (by omega)).trans ((k.sectionData2 E C' hg).2 m hm)⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
