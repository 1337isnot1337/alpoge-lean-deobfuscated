/- Reading edition
Constructs the blowup as Proj of the Rees algebra and proves that each standard affine
chart makes the extended ideal principal with a nonzerodivisor generator.
-/

import Mathlib
import R.AdditionalResults.R.ReesAlgebraGradingAndGenerators

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

universe u

variable {R : Type u} [CommRing R]

private theorem rees_generator_coe_eq_C_mul_X (I : Ideal R) (a : ↥I) :
    ((reesGenerator I a : ↥(reesAlgebra I)) : Polynomial R) =
      Polynomial.C (a : R) * Polynomial.X := by
  rw [coe_rees_generator, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one]

private theorem localization_mk_eq_zero_iff {A : Type u} [CommRing A] {M : Submonoid A} (x : A)
    (s : ↥M) : Localization.mk x s = (0 : Localization M) ↔ ∃ c : ↥M, (c : A) * x = 0 := by
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_eq_zero_iff x s

noncomputable def blowup (I : Ideal R) : Scheme.{u} :=
  AlgebraicGeometry.Proj (reesComponent I)

theorem blowup_eq_proj (I : Ideal R) :
    blowup I = AlgebraicGeometry.Proj (reesComponent I) := rfl

namespace ReesBlowup

noncomputable def structureMap3 (I : Ideal R) :
    blowup I ⟶ AlgebraicGeometry.Spec (CommRingCat.of R) :=
  AlgebraicGeometry.Proj.toSpecZero (reesComponent I) ≫
    AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom
        ((reesDegreeZeroEquiv I : R ≃+* ↥(reesComponent I 0)) : R →+* ↥(reesComponent I 0)))

theorem structure_map_def (I : Ideal R) :
    structureMap3 I =
      AlgebraicGeometry.Proj.toSpecZero (reesComponent I) ≫
        AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom
            ((reesDegreeZeroEquiv I : R ≃+* ↥(reesComponent I 0)) : R →+* ↥(reesComponent I 0))) := rfl

end ReesBlowup

noncomputable def chartInclusion (I : Ideal R) (a : ↥I) :
    AlgebraicGeometry.Spec
        (CommRingCat.of (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a))) ⟶
      blowup I :=
  AlgebraicGeometry.Proj.awayι (reesComponent I) (reesGenerator I a) (rees_generator_mem_component_one I a)
    Nat.one_pos

theorem chart_inclusion_def (I : Ideal R) (a : ↥I) :
    chartInclusion I a =
      AlgebraicGeometry.Proj.awayι (reesComponent I) (reesGenerator I a) (rees_generator_mem_component_one I a)
        Nat.one_pos := rfl

instance instOpenImmersionChartInclusion (I : Ideal R) (a : ↥I) :
    AlgebraicGeometry.IsOpenImmersion (chartInclusion I a) :=
  inferInstanceAs (AlgebraicGeometry.IsOpenImmersion
    (AlgebraicGeometry.Proj.awayι (reesComponent I) (reesGenerator I a) (rees_generator_mem_component_one I a)
      Nat.one_pos))

theorem chart_inclusion_opens_range (I : Ideal R) (a : ↥I) :
    (chartInclusion I a).opensRange =
      AlgebraicGeometry.Proj.basicOpen (reesComponent I) (reesGenerator I a) :=
  AlgebraicGeometry.Proj.opensRange_awayι ..

theorem iSup_generator_basic_opens_eq_top (I : Ideal R) :
    (⨆ a : ↥I, AlgebraicGeometry.Proj.basicOpen (reesComponent I) (reesGenerator I a)) = ⊤ := by
  apply AlgebraicGeometry.Proj.iSup_basicOpen_eq_top
  exact rees_irrelevant_le_generator_span I

private theorem exists_chart_containing_point (I : Ideal R) (x : ↥(blowup I)) :
    ∃ a : ↥I, x ∈ Set.range (chartInclusion I a).base := by
  have h2 : (⋃ a : ↥I,
      ((AlgebraicGeometry.Proj.basicOpen (reesComponent I) (reesGenerator I a) :
          (AlgebraicGeometry.Proj (reesComponent I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (reesComponent I)))) = Set.univ := by
    rw [← TopologicalSpace.Opens.coe_iSup, iSup_generator_basic_opens_eq_top]
    simp
  have hx : x ∈ (⋃ a : ↥I,
      ((AlgebraicGeometry.Proj.basicOpen (reesComponent I) (reesGenerator I a) :
          (AlgebraicGeometry.Proj (reesComponent I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (reesComponent I)))) := by
    rw [h2]
    exact Set.mem_univ _
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
  refine ⟨a, ?_⟩
  have hs : Set.range (chartInclusion I a).base =
      ((AlgebraicGeometry.Proj.basicOpen (reesComponent I) (reesGenerator I a) :
          (AlgebraicGeometry.Proj (reesComponent I)).Opens) :
        Set ↥(AlgebraicGeometry.Proj (reesComponent I))) :=
    congrArg (fun U : (blowup I).Opens => (U : Set ↥(blowup I)))
      (chart_inclusion_opens_range I a)
  rw [hs]
  exact ha

noncomputable def affineChartCover (I : Ideal R) : (blowup I).AffineOpenCover where
  I₀ := ↥I
  X a := CommRingCat.of (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a))
  f a := chartInclusion I a
  idx x := (exists_chart_containing_point I x).choose
  covers x := (exists_chart_containing_point I x).choose_spec
  map_prop a := instOpenImmersionChartInclusion I a

noncomputable def polynomialMap (I : Ideal R) (a : ↥I) :
    R →+* HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a) :=
  (HomogeneousLocalization.fromZeroRingHom (reesComponent I)
      (Submonoid.powers (reesGenerator I a))).comp
    ((reesDegreeZeroEquiv I : R ≃+* ↥(reesComponent I 0)) : R →+* ↥(reesComponent I 0))

theorem chart_ring_map_apply (I : Ideal R) (a : ↥I) (r : R) :
    polynomialMap I a r =
      HomogeneousLocalization.fromZeroRingHom (reesComponent I) (Submonoid.powers (reesGenerator I a))
        (reesDegreeZeroEquiv I r) := rfl

private theorem chart_ring_map_val (I : Ideal R) (a : ↥I) (r : R) :
    HomogeneousLocalization.val (polynomialMap I a r) =
      Localization.mk ((reesDegreeZeroEquiv I r : ↥(reesAlgebra I)))
        (1 : ↥(Submonoid.powers (reesGenerator I a))) := rfl

noncomputable instance ReesBlowup.instChartAlgebra2 (I : Ideal R) (a : ↥I) :
    Algebra R (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) :=
  RingHom.toAlgebra (polynomialMap I a)

theorem algebra_map_eq_chart_ring_map (I : Ideal R) (a : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) _ _
        (ReesBlowup.instChartAlgebra2 I a) =
      polynomialMap I a := rfl

theorem chart_algebra_map_apply (I : Ideal R) (a : ↥I) (r : R) :
    @algebraMap R (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) _ _
        (ReesBlowup.instChartAlgebra2 I a) r =
      polynomialMap I a r := rfl

theorem chart_inclusion_comp_structure_map (I : Ideal R) (a : ↥I) :
    chartInclusion I a ≫ ReesBlowup.structureMap3 I =
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (@algebraMap R (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) _ _
            (ReesBlowup.instChartAlgebra2 I a))) := by
  show AlgebraicGeometry.Proj.awayι (reesComponent I) (reesGenerator I a) (rees_generator_mem_component_one I a)
        Nat.one_pos ≫
      (AlgebraicGeometry.Proj.toSpecZero (reesComponent I) ≫
        AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom
            ((reesDegreeZeroEquiv I : R ≃+* ↥(reesComponent I 0)) : R →+* ↥(reesComponent I 0)))) =
      AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom
          (@algebraMap R (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) _ _
            (ReesBlowup.instChartAlgebra2 I a)))
  rw [← Category.assoc, AlgebraicGeometry.Proj.awayι_toSpecZero,
    ← AlgebraicGeometry.Spec.map_comp]
  rfl

private theorem generator_pow_one_mem_degree_one (I : Ideal R) (a : ↥I) :
    reesGenerator I a ^ 1 ∈ reesComponent I 1 := by
  rw [pow_one]
  exact rees_generator_mem_component_one I a

private theorem generator_pow_one_mem_powers (I : Ideal R) (a : ↥I) :
    reesGenerator I a ^ 1 ∈ Submonoid.powers (reesGenerator I a) :=
  Submonoid.pow_mem _ (Submonoid.mem_powers _) 1

noncomputable def chartRatio2 (I : Ideal R) (a b : ↥I) :
    HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a) :=
  HomogeneousLocalization.mk
    { deg := 1
      num := ⟨reesGenerator I b, rees_generator_mem_component_one I b⟩
      den := ⟨reesGenerator I a ^ 1, generator_pow_one_mem_degree_one I a⟩
      den_mem := generator_pow_one_mem_powers I a }

theorem chart_ratio_def (I : Ideal R) (a b : ↥I) :
    chartRatio2 I a b =
      HomogeneousLocalization.mk
        { deg := 1
          num := ⟨reesGenerator I b, rees_generator_mem_component_one I b⟩
          den := ⟨reesGenerator I a ^ 1, generator_pow_one_mem_degree_one I a⟩
          den_mem := generator_pow_one_mem_powers I a } := rfl

theorem chart_ring_map_eq_ratio_mul (I : Ideal R) (a b : ↥I) :
    polynomialMap I a (b : R) = chartRatio2 I a b * polynomialMap I a (a : R) := by
  rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_mul,
    chart_ring_map_val, chart_ring_map_val, chart_ratio_def, HomogeneousLocalization.val_mk,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  apply Subtype.ext
  push_cast [rees_generator_coe_eq_C_mul_X, coe_rees_degree_zero_equiv]
  ring

theorem chart_algebra_map_eq_ratio_mul (I : Ideal R) (a b : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) _ _
        (ReesBlowup.instChartAlgebra2 I a) (b : R) =
      chartRatio2 I a b *
        @algebraMap R (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) _ _
          (ReesBlowup.instChartAlgebra2 I a) (a : R) :=
  chart_ring_map_eq_ratio_mul I a b

theorem map_chart_ring_map_eq_span (I : Ideal R) (a : ↥I) :
    Ideal.map (polynomialMap I a) I = Ideal.span {polynomialMap I a (a : R)} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    exact ⟨chartRatio2 I a ⟨x, hx⟩, (chart_ring_map_eq_ratio_mul I a ⟨x, hx⟩).symm⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ a.2

theorem map_chart_algebra_map_eq_span (I : Ideal R) (a : ↥I) :
    Ideal.map
        (@algebraMap R (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) _ _
          (ReesBlowup.instChartAlgebra2 I a)) I =
      Ideal.span
        {@algebraMap R (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) _ _
          (ReesBlowup.instChartAlgebra2 I a) (a : R)} :=
  map_chart_ring_map_eq_span I a

theorem chart_generator_mem_nonZeroDivisors (I : Ideal R) (a : ↥I) :
    polynomialMap I a (a : R) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) := by
  have key : ∀ z : HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a),
      polynomialMap I a (a : R) * z = 0 → z = 0 := by
    intro z hz
    have hz' : HomogeneousLocalization.val (polynomialMap I a (a : R) * z) = 0 := by
      rw [hz, HomogeneousLocalization.val_zero]
    rw [HomogeneousLocalization.val_mul, chart_ring_map_val,
      HomogeneousLocalization.eq_num_div_den z, Localization.mk_mul,
      localization_mk_eq_zero_iff] at hz'
    obtain ⟨c, hc⟩ := hz'
    obtain ⟨m, hm⟩ : ∃ m : ℕ, reesGenerator I a ^ m = (c : ↥(reesAlgebra I)) := c.2
    rw [← hm] at hc
    have hP : reesGenerator I a ^ (m + 1) * HomogeneousLocalization.num z = 0 := by
      apply Subtype.ext
      have h1 := congrArg (fun p : ↥(reesAlgebra I) => (p : Polynomial R)) hc
      push_cast [rees_generator_coe_eq_C_mul_X, coe_rees_degree_zero_equiv] at h1
      push_cast [rees_generator_coe_eq_C_mul_X]
      linear_combination (Polynomial.X : Polynomial R) * h1
    rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.val_zero,
      HomogeneousLocalization.eq_num_div_den z, localization_mk_eq_zero_iff]
    exact ⟨⟨reesGenerator I a ^ (m + 1), Submonoid.pow_mem _ (Submonoid.mem_powers _) (m + 1)⟩, hP⟩
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun z hz => key z ((mul_comm (polynomialMap I a (a : R)) z).trans hz)⟩

theorem algebra_map_generator_nonzerodivisor (I : Ideal R) (a : ↥I) :
    @algebraMap R (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) _ _
        (ReesBlowup.instChartAlgebra2 I a) (a : R) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) :=
  chart_generator_mem_nonZeroDivisors I a

end SchemeGeometry
