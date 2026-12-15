/- Reading edition
Proves that coordinate charts cover the blowup of a coordinate ideal and identifies each
chart ring with a polynomial ring through an explicit variable substitution.
-/

import Mathlib
import R.AdditionalResults.R.ReesBlowupAffineCharts
import R.AdditionalResults.A.AffineLiftToReesBlowupChart
import R.AdditionalResults.R.ReesBlowupMorphismUniqueness
import R.AdditionalResults.R.ReesAlgebraGradingAndGenerators

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

universe u v

def coordinateIdeal (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) : Ideal (MvPolynomial σ R) :=
  Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ))

theorem coordinate_ideal_eq_span (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) :
    coordinateIdeal R S = Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ)) := rfl

theorem X_mem_coordinate_ideal (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) {i : σ}
    (hi : i ∈ S) : (MvPolynomial.X i : MvPolynomial σ R) ∈ coordinateIdeal R S :=
  Ideal.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩

def coordinateGenerator (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) (i : σ) (hi : i ∈ S) :
    ↥(coordinateIdeal R S) :=
  ⟨MvPolynomial.X i, X_mem_coordinate_ideal R S hi⟩

@[simp] theorem coe_coordinate_generator (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) (i : σ)
    (hi : i ∈ S) :
    ((coordinateGenerator R S i hi : ↥(coordinateIdeal R S)) : MvPolynomial σ R) = MvPolynomial.X i := rfl

private theorem rees_mem_of_generators_mem {A : Type u} [CommRing A] (s : Set A)
    (P : Ideal ↥(reesAlgebra (Ideal.span s)))
    (hP : ∀ y ∈ s, ∀ hy : y ∈ Ideal.span s, reesGenerator (Ideal.span s) ⟨y, hy⟩ ∈ P)
    (a : ↥(Ideal.span s)) : reesGenerator (Ideal.span s) a ∈ P := by
  obtain ⟨r, hr⟩ := a
  induction hr using Submodule.span_induction with
  | mem x hx => exact hP x hx _
  | zero =>
      have e : reesGenerator (Ideal.span s) (0 : ↥(Ideal.span s)) = 0 := by
        apply Subtype.ext
        simp [coe_rees_generator]
      show reesGenerator (Ideal.span s) (0 : ↥(Ideal.span s)) ∈ P
      rw [e]
      exact P.zero_mem
  | add x y hx hy ihx ihy =>
      have e : reesGenerator (Ideal.span s) ((⟨x, hx⟩ : ↥(Ideal.span s)) + ⟨y, hy⟩)
          = reesGenerator (Ideal.span s) ⟨x, hx⟩ + reesGenerator (Ideal.span s) ⟨y, hy⟩ := by
        apply Subtype.ext
        simp [coe_rees_generator]
      show reesGenerator (Ideal.span s) ((⟨x, hx⟩ : ↥(Ideal.span s)) + ⟨y, hy⟩) ∈ P
      rw [e]
      exact P.add_mem ihx ihy
  | smul c x hx ih =>
      have e : reesGenerator (Ideal.span s) (c • (⟨x, hx⟩ : ↥(Ideal.span s)))
          = c • reesGenerator (Ideal.span s) ⟨x, hx⟩ := by
        apply Subtype.ext
        simp [coe_rees_generator, Polynomial.smul_monomial, smul_eq_mul]
      show reesGenerator (Ideal.span s) (c • (⟨x, hx⟩ : ↥(Ideal.span s))) ∈ P
      rw [e, Algebra.smul_def]
      exact Ideal.mul_mem_left P _ ih

private theorem rees_homogeneous_mem_of_generators {A : Type u} [CommRing A] (s : Set A)
    (P : HomogeneousIdeal (reesComponent (Ideal.span s)))
    (hP : ∀ y ∈ s, ∀ hy : y ∈ Ideal.span s, reesGenerator (Ideal.span s) ⟨y, hy⟩ ∈ P)
    (a : ↥(Ideal.span s)) : reesGenerator (Ideal.span s) a ∈ P :=
  rees_mem_of_generators_mem s P.toIdeal (fun y hy hy2 => hP y hy hy2) a

theorem coordinate_chart_ranges_cover (R : Type u) [CommRing R] {σ : Type v}
    (S : Finset σ) :
    (⨆ i : ↥S, Scheme.Hom.opensRange
        (chartInclusion (coordinateIdeal R S) (coordinateGenerator R S i.1 i.2)))
      = (⊤ : (blowup (coordinateIdeal R S)).Opens) := by
  refine le_antisymm le_top ?_
  rw [SetLike.le_def]
  intro x _
  have hxMemSup : x ∈ (⨆ a : ↥(coordinateIdeal R S),
      Proj.basicOpen (reesComponent (coordinateIdeal R S)) (reesGenerator (coordinateIdeal R S) a)) := by
    rw [iSup_generator_basic_opens_eq_top]
    trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hxMemSup
  by_contra hxn
  refine (Proj.mem_basicOpen ..).mp ha ?_
  refine rees_homogeneous_mem_of_generators
    ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ)) _ ?_ a
  intro y hy hy2
  obtain ⟨i, hiS, rfl⟩ := hy
  by_contra hcon
  refine hxn (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, Finset.mem_coe.mp hiS⟩, ?_⟩)
  rw [chart_inclusion_opens_range]
  exact (Proj.mem_basicOpen ..).mpr hcon

theorem X_mem_non_zero_divisors (R : Type u) [CommRing R] {σ : Type v} (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R) ∈ nonZeroDivisors (MvPolynomial σ R) := by
  have key : ∀ x : MvPolynomial σ R, x * MvPolynomial.X i = 0 → x = 0 := by
    intro x hx
    ext m
    have h := MvPolynomial.coeff_mul_X m i x
    rw [hx, MvPolynomial.coeff_zero] at h
    simp [← h]
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩

def coordinateBlowupSubstitution (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ) (s : σ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval fun i =>
    if i ∈ S ∧ i ≠ s then (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s
    else MvPolynomial.X i

theorem chart_substitution_X (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ)
    (s : σ) (i : σ) :
    coordinateBlowupSubstitution R S s (MvPolynomial.X i) =
      if i ∈ S ∧ i ≠ s then (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s
      else MvPolynomial.X i :=
  MvPolynomial.aeval_X _ i

@[simp] theorem chart_substitution_X_of_mem_ne (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) {i : σ} (hi : i ∈ S) (hNonzero : i ≠ s) :
    coordinateBlowupSubstitution R S s (MvPolynomial.X i) =
      (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s := by
  rw [chart_substitution_X, if_pos ⟨hi, hNonzero⟩]

@[simp] theorem chart_substitution_X_self (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) :
    coordinateBlowupSubstitution R S s (MvPolynomial.X s) = (MvPolynomial.X s : MvPolynomial σ R) := by
  rw [chart_substitution_X, if_neg]
  rintro ⟨-, h⟩
  exact h rfl

@[simp] theorem chart_substitution_X_of_unchanged (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) {i : σ} (h : ¬ (i ∈ S ∧ i ≠ s)) :
    coordinateBlowupSubstitution R S s (MvPolynomial.X i) = (MvPolynomial.X i : MvPolynomial σ R) := by
  rw [chart_substitution_X, if_neg h]

theorem chart_substitution_C (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (r : R) :
    coordinateBlowupSubstitution R S s (MvPolynomial.C r) = (MvPolynomial.C r : MvPolynomial σ R) := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (coordinateBlowupSubstitution R S s).commutes r

theorem map_coordinate_ideal_eq_span_X (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    Ideal.map (coordinateBlowupSubstitution R S s).toRingHom (coordinateIdeal R S)
      = Ideal.span {(MvPolynomial.X s : MvPolynomial σ R)} := by
  apply le_antisymm
  · rw [coordinate_ideal_eq_span, Ideal.map_span, Ideal.span_le]
    rintro y ⟨x, ⟨i, hi, rfl⟩, rfl⟩
    show (coordinateBlowupSubstitution R S s).toRingHom (MvPolynomial.X i) ∈
      Ideal.span {(MvPolynomial.X s : MvPolynomial σ R)}
    by_cases h : i ∈ S ∧ i ≠ s
    · rw [show (coordinateBlowupSubstitution R S s).toRingHom (MvPolynomial.X i)
          = (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s from
        chart_substitution_X_of_mem_ne R S s h.1 h.2]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · have hiEqS : i = s := by
        by_contra hNonzero
        exact h ⟨Finset.mem_coe.mp hi, hNonzero⟩
      rw [show (coordinateBlowupSubstitution R S s).toRingHom (MvPolynomial.X i)
          = (MvPolynomial.X i : MvPolynomial σ R) from chart_substitution_X_of_unchanged R S s h, hiEqS]
      exact Ideal.mem_span_singleton_self _
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have h1 : (MvPolynomial.X s : MvPolynomial σ R) ∈ coordinateIdeal R S := X_mem_coordinate_ideal R S hs
    have h2 := Ideal.mem_map_of_mem ((coordinateBlowupSubstitution R S s).toRingHom) h1
    rw [show (coordinateBlowupSubstitution R S s).toRingHom (MvPolynomial.X s)
        = (MvPolynomial.X s : MvPolynomial σ R) from chart_substitution_X_self R S s] at h2
    exact h2

private theorem coe_rees_degree_zero_eq_algebra_map {A : Type u} [CommRing A] (I : Ideal A) (r : A) :
    ((reesDegreeZeroEquiv I r : ↥(reesComponent I 0)) : ↥(reesAlgebra I))
      = algebraMap A ↥(reesAlgebra I) r := by
  apply Subtype.ext
  rw [coe_rees_degree_zero_equiv]
  simp [Polynomial.C_eq_algebraMap]

private def reesToPolynomial (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ↥(reesAlgebra (coordinateIdeal R S)) →+* MvPolynomial σ R :=
  reesEvalHom (coordinateIdeal R S) (coordinateBlowupSubstitution R S s).toRingHom (MvPolynomial.X s)
    (map_coordinate_ideal_eq_span_X R S s hs) (X_mem_non_zero_divisors R s)

private theorem rees_to_polynomial_algebra_map (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : MvPolynomial σ R) :
    reesToPolynomial R S s hs (algebraMap (MvPolynomial σ R) ↥(reesAlgebra (coordinateIdeal R S)) r)
      = coordinateBlowupSubstitution R S s r :=
  rees_eval_hom_algebra_map (coordinateIdeal R S) (coordinateBlowupSubstitution R S s).toRingHom (MvPolynomial.X s)
    (map_coordinate_ideal_eq_span_X R S s hs) (X_mem_non_zero_divisors R s) r

private theorem rees_to_polynomial_generator_self (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    reesToPolynomial R S s hs (reesGenerator (coordinateIdeal R S) (coordinateGenerator R S s hs)) = 1 :=
  rees_eval_generator_eq_one (coordinateIdeal R S) (coordinateBlowupSubstitution R S s).toRingHom (MvPolynomial.X s)
    (map_coordinate_ideal_eq_span_X R S s hs) (X_mem_non_zero_divisors R s)
    (coordinateGenerator R S s hs) (by rw [coe_coordinate_generator]; exact chart_substitution_X_self R S s)

private theorem rees_to_polynomial_powers_is_unit (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ∀ y : ↥(Submonoid.powers (reesGenerator (coordinateIdeal R S) (coordinateGenerator R S s hs))),
      IsUnit (reesToPolynomial R S s hs (y : ↥(reesAlgebra (coordinateIdeal R S)))) := by
  rintro ⟨y, n, rfl⟩
  show IsUnit (reesToPolynomial R S s hs
    ((reesGenerator (coordinateIdeal R S) (coordinateGenerator R S s hs)) ^ n))
  rw [map_pow, rees_to_polynomial_generator_self, one_pow]
  exact isUnit_one

private def chartToLocalization {A : Type u} [CommRing A] (I : Ideal A) (a : ↥I) :
    HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a) →+*
      Localization (Submonoid.powers (reesGenerator I a)) :=
  algebraMap (HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a))
    (Localization (Submonoid.powers (reesGenerator I a)))

private theorem chart_to_localization_apply {A : Type u} [CommRing A] (I : Ideal A) (a : ↥I)
    (z : HomogeneousLocalization.Away (reesComponent I) (reesGenerator I a)) :
    chartToLocalization I a z = HomogeneousLocalization.val z :=
  HomogeneousLocalization.algebraMap_apply ..

private def coordinateChartToPolynomial (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    HomogeneousLocalization.Away (reesComponent (coordinateIdeal R S))
        (reesGenerator (coordinateIdeal R S) (coordinateGenerator R S s hs)) →+* MvPolynomial σ R :=
  (IsLocalization.lift (rees_to_polynomial_powers_is_unit R S s hs)).comp
    (chartToLocalization (coordinateIdeal R S) (coordinateGenerator R S s hs))

private theorem chart_to_polynomial_apply (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S)
    (z : HomogeneousLocalization.Away (reesComponent (coordinateIdeal R S))
      (reesGenerator (coordinateIdeal R S) (coordinateGenerator R S s hs))) :
    coordinateChartToPolynomial R S s hs z =
      IsLocalization.lift (rees_to_polynomial_powers_is_unit R S s hs) (HomogeneousLocalization.val z) := by
  show IsLocalization.lift (rees_to_polynomial_powers_is_unit R S s hs)
      (chartToLocalization (coordinateIdeal R S) (coordinateGenerator R S s hs) z) = _
  rw [chart_to_localization_apply]

private theorem chart_to_polynomial_base_map (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : MvPolynomial σ R) :
    coordinateChartToPolynomial R S s hs (polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs) r)
      = coordinateBlowupSubstitution R S s r := by
  have hValEq : HomogeneousLocalization.val (polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs) r)
      = Localization.mk
          ((reesDegreeZeroEquiv (coordinateIdeal R S) r : ↥(reesAlgebra (coordinateIdeal R S)))) 1 := rfl
  rw [chart_to_polynomial_apply, hValEq, Localization.mk_eq_mk', IsLocalization.mk'_one,
    IsLocalization.lift_eq, coe_rees_degree_zero_eq_algebra_map, rees_to_polynomial_algebra_map]

private def polynomialToChart (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    MvPolynomial σ R →+* HomogeneousLocalization.Away (reesComponent (coordinateIdeal R S))
      (reesGenerator (coordinateIdeal R S) (coordinateGenerator R S s hs)) :=
  MvPolynomial.eval₂Hom
    ((polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs)).comp
      (MvPolynomial.C : R →+* MvPolynomial σ R))
    (fun i => if h : i ∈ S ∧ i ≠ s then
        chartRatio2 (coordinateIdeal R S) (coordinateGenerator R S s hs) (coordinateGenerator R S i h.1)
      else polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs) (MvPolynomial.X i))

private theorem polynomial_to_chart_C (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : R) :
    polynomialToChart R S s hs (MvPolynomial.C r)
      = polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs) (MvPolynomial.C r) :=
  MvPolynomial.eval₂Hom_C _ _ r

private theorem polynomial_to_chart_X (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (i : σ) :
    polynomialToChart R S s hs (MvPolynomial.X i)
      = if h : i ∈ S ∧ i ≠ s then
          chartRatio2 (coordinateIdeal R S) (coordinateGenerator R S s hs) (coordinateGenerator R S i h.1)
        else polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs) (MvPolynomial.X i) :=
  MvPolynomial.eval₂Hom_X' _ _ i

private theorem polynomial_to_chart_X_self (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    polynomialToChart R S s hs (MvPolynomial.X s)
      = polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs) (MvPolynomial.X s) := by
  rw [polynomial_to_chart_X, dif_neg]
  rintro ⟨-, h⟩
  exact h rfl

private theorem polynomial_to_chart_substitution (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    polynomialToChart R S s hs (coordinateBlowupSubstitution R S s f)
      = polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs) f := by
  have key : (polynomialToChart R S s hs).comp ((coordinateBlowupSubstitution R S s).toRingHom)
      = polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      show polynomialToChart R S s hs (coordinateBlowupSubstitution R S s (MvPolynomial.C r)) = _
      rw [chart_substitution_C, polynomial_to_chart_C]
    · intro i
      show polynomialToChart R S s hs (coordinateBlowupSubstitution R S s (MvPolynomial.X i)) = _
      by_cases h : i ∈ S ∧ i ≠ s
      · rw [chart_substitution_X_of_mem_ne R S s h.1 h.2, map_mul, polynomial_to_chart_X, dif_pos h, polynomial_to_chart_X_self]
        have hb := chart_ring_map_eq_ratio_mul (coordinateIdeal R S) (coordinateGenerator R S s hs)
          (coordinateGenerator R S i h.1)
        rw [coe_coordinate_generator, coe_coordinate_generator] at hb
        exact hb.symm
      · rw [chart_substitution_X_of_unchanged R S s h, polynomial_to_chart_X, dif_neg h]
  exact DFunLike.congr_fun key f

private theorem chart_to_polynomial_left_inverse (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    coordinateChartToPolynomial R S s hs (polynomialToChart R S s hs f) = f := by
  have key : (coordinateChartToPolynomial R S s hs).comp (polynomialToChart R S s hs) = RingHom.id (MvPolynomial σ R) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      show coordinateChartToPolynomial R S s hs (polynomialToChart R S s hs (MvPolynomial.C r)) = MvPolynomial.C r
      rw [polynomial_to_chart_C, chart_to_polynomial_base_map, chart_substitution_C]
    · intro i
      show coordinateChartToPolynomial R S s hs (polynomialToChart R S s hs (MvPolynomial.X i)) = MvPolynomial.X i
      by_cases h : i ∈ S ∧ i ≠ s
      · rw [polynomial_to_chart_X, dif_pos h]
        have hb := chart_ring_map_eq_ratio_mul (coordinateIdeal R S) (coordinateGenerator R S s hs)
          (coordinateGenerator R S i h.1)
        rw [coe_coordinate_generator, coe_coordinate_generator] at hb
        have h2 := congrArg (coordinateChartToPolynomial R S s hs) hb
        rw [chart_to_polynomial_base_map, map_mul, chart_to_polynomial_base_map,
          chart_substitution_X_of_mem_ne R S s h.1 h.2, chart_substitution_X_self] at h2
        have hnzd := X_mem_non_zero_divisors R s
        exact (mul_cancel_right_mem_nonZeroDivisors hnzd).mp h2.symm
      · rw [polynomial_to_chart_X, dif_neg h, chart_to_polynomial_base_map, chart_substitution_X_of_unchanged R S s h]
  exact DFunLike.congr_fun key f

private theorem polynomial_to_chart_surjective (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) : Function.Surjective (polynomialToChart R S s hs) := by
  intro z
  obtain ⟨n, r, hr⟩ := exists_pow_mul_eq_rees_chart (coordinateIdeal R S) (coordinateGenerator R S s hs) z
  have hLc : coordinateChartToPolynomial R S s hs
      (polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs)
        ((coordinateGenerator R S s hs : ↥(coordinateIdeal R S)) : MvPolynomial σ R))
      = (MvPolynomial.X s : MvPolynomial σ R) := by
    rw [chart_to_polynomial_base_map, coe_coordinate_generator, chart_substitution_X_self]
  have hpL : coordinateChartToPolynomial R S s hs
      (polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs)
        ((coordinateGenerator R S s hs : ↥(coordinateIdeal R S)) : MvPolynomial σ R) ^ n)
      = coordinateChartToPolynomial R S s hs
        (polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs)
          ((coordinateGenerator R S s hs : ↥(coordinateIdeal R S)) : MvPolynomial σ R)) ^ n :=
    map_pow (coordinateChartToPolynomial R S s hs)
      (polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs)
        ((coordinateGenerator R S s hs : ↥(coordinateIdeal R S)) : MvPolynomial σ R)) n
  have h2 : coordinateChartToPolynomial R S s hs z * (MvPolynomial.X s : MvPolynomial σ R) ^ n
      = coordinateBlowupSubstitution R S s r := by
    have hcg := congrArg (coordinateChartToPolynomial R S s hs) hr
    rw [map_mul, hpL, hLc, chart_to_polynomial_base_map] at hcg
    exact hcg
  have hPowEq : polynomialToChart R S s hs ((MvPolynomial.X s : MvPolynomial σ R) ^ n)
      = polynomialToChart R S s hs (MvPolynomial.X s) ^ n :=
    map_pow (polynomialToChart R S s hs) (MvPolynomial.X s) n
  have h3 : polynomialToChart R S s hs (coordinateChartToPolynomial R S s hs z) *
      polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs) (MvPolynomial.X s) ^ n
      = polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs) r := by
    have hcg := congrArg (polynomialToChart R S s hs) h2
    rw [map_mul, hPowEq, polynomial_to_chart_X_self, polynomial_to_chart_substitution] at hcg
    exact hcg
  have hVariableMem : polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs) (MvPolynomial.X s) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (reesComponent (coordinateIdeal R S))
        (reesGenerator (coordinateIdeal R S) (coordinateGenerator R S s hs))) :=
    chart_generator_mem_nonZeroDivisors (coordinateIdeal R S) (coordinateGenerator R S s hs)
  have hnzd : polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs) (MvPolynomial.X s) ^ n ∈
      nonZeroDivisors (HomogeneousLocalization.Away (reesComponent (coordinateIdeal R S))
        (reesGenerator (coordinateIdeal R S) (coordinateGenerator R S s hs))) :=
    pow_mem hVariableMem n
  refine ⟨coordinateChartToPolynomial R S s hs z, ?_⟩
  have h : polynomialToChart R S s hs (coordinateChartToPolynomial R S s hs z) *
      polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs) (MvPolynomial.X s) ^ n
      = z * polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs) (MvPolynomial.X s) ^ n := by
    rw [h3]
    exact hr.symm
  exact (mul_cancel_right_mem_nonZeroDivisors hnzd).mp h

private theorem exists_chart_equiv_compatible (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ∃ e : HomogeneousLocalization.Away (reesComponent (coordinateIdeal R S))
        (reesGenerator (coordinateIdeal R S) (coordinateGenerator R S s hs)) ≃+* MvPolynomial σ R,
      e.symm.toRingHom.comp (coordinateBlowupSubstitution R S s).toRingHom
        = polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs) := by
  have hL : Function.LeftInverse (coordinateChartToPolynomial R S s hs) (polynomialToChart R S s hs) :=
    fun f => chart_to_polynomial_left_inverse R S s hs f
  refine ⟨(RingEquiv.ofBijective (polynomialToChart R S s hs)
      ⟨hL.injective, polynomial_to_chart_surjective R S s hs⟩).symm, ?_⟩
  rw [RingEquiv.symm_symm]
  refine RingHom.ext fun f => ?_
  exact polynomial_to_chart_substitution R S s hs f

def coordinateBlowupChartEquiv (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ) (s : σ)
    (hs : s ∈ S) :
    HomogeneousLocalization.Away (reesComponent (coordinateIdeal R S))
        (reesGenerator (coordinateIdeal R S) (coordinateGenerator R S s hs)) ≃+* MvPolynomial σ R :=
  (exists_chart_equiv_compatible R S s hs).choose

theorem chart_equiv_symm_comp_substitution (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    (coordinateBlowupChartEquiv R S s hs).symm.toRingHom.comp (coordinateBlowupSubstitution R S s).toRingHom
      = polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs) :=
  (exists_chart_equiv_compatible R S s hs).choose_spec

theorem chart_equiv_base_map (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    coordinateBlowupChartEquiv R S s hs (polynomialMap (coordinateIdeal R S) (coordinateGenerator R S s hs) f)
      = coordinateBlowupSubstitution R S s f := by
  have h := congrArg (fun g : MvPolynomial σ R →+*
      HomogeneousLocalization.Away (reesComponent (coordinateIdeal R S))
        (reesGenerator (coordinateIdeal R S) (coordinateGenerator R S s hs)) => g f)
    (chart_equiv_symm_comp_substitution R S s hs)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.toRingHom_eq_coe] at h
  rw [← h]
  exact (coordinateBlowupChartEquiv R S s hs).apply_symm_apply _

end SchemeGeometry
