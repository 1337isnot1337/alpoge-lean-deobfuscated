/- Reading edition
Characterizes boundary monomials by local submonoid membership and derives support, order,
uniqueness and base change properties of monomial and residual factors under the stated
hypotheses.
-/

import Mathlib
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.C.CoordinateBlowupChartIdealTransforms
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.CommutingDerivationsAndIdealOrders
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.R.ResolutionBlowupHypotheses
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.B.BoundaryMonomialFactorization
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

variable {X : Scheme.{u}}

private theorem mem_closure_image_iff_prod_pow {α : Type*} {N : Type*} [CommMonoid N]
    (E : List α) (f : α → N) (y : N) :
    y ∈ Submonoid.closure (f '' {D | D ∈ E}) ↔
      ∃ a : Fin E.length → ℕ, y = ∏ i, f (E.get i) ^ a i := by
  constructor
  · intro hy
    induction hy using Submonoid.closure_induction with
    | mem z hz =>
        obtain ⟨D, hD, rfl⟩ := hz
        have hD' : D ∈ E := hD
        obtain ⟨i, hi⟩ := List.get_of_mem hD'
        refine ⟨fun j => if j = i then 1 else 0, ?_⟩
        have h1 : (∏ j, f (E.get j) ^ (if j = i then 1 else 0))
            = f (E.get i) ^ (if i = i then 1 else 0) :=
          Finset.prod_eq_single i (fun j _ hj => by simp [hj])
            (fun h => absurd (Finset.mem_univ i) h)
        rw [h1, hi]
        simp
    | one => exact ⟨fun _ => 0, by simp⟩
    | mul z w hz hw ihz ihw =>
        obtain ⟨a, rfl⟩ := ihz
        obtain ⟨b, rfl⟩ := ihw
        refine ⟨a + b, ?_⟩
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]
  · rintro ⟨a, rfl⟩
    apply Submonoid.prod_mem
    intro i _
    exact pow_mem (Submonoid.subset_closure (Set.mem_image_of_mem f (by simp))) _

theorem boundary_monomial_iff_local_closure (E : List X.IdealSheafData)
    (M : X.IdealSheafData) :
    isLocallyMonomial E M ↔ ∀ x : ↥X, ∃ U : X.Opens, x ∈ U ∧
      M.comap U.ι ∈
        Submonoid.closure ((fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  unfold isLocallyMonomial
  refine forall_congr' fun x => exists_congr fun U => and_congr_right fun _ => ?_
  exact (mem_closure_image_iff_prod_pow E (fun D : X.IdealSheafData => D.comap U.ι)
    (M.comap U.ι)).symm

theorem monomial_of_nonunit_subset {E E' : List X.IdealSheafData}
    (h : ∀ D ∈ E, D ≠ ⊤ → D ∈ E') {M : X.IdealSheafData} (hM : isLocallyMonomial E M) :
    isLocallyMonomial E' M := by
  rw [boundary_monomial_iff_local_closure] at hM ⊢
  intro x
  obtain ⟨U, hxU, hMU⟩ := hM x
  refine ⟨U, hxU, Submonoid.mem_closure.mp hMU _ ?_⟩
  rintro y ⟨D, hD, rfl⟩
  by_cases hDNeTop : D = ⊤
  · have h1 : D.comap U.ι = 1 := by
      rw [hDNeTop]
      simp
    show D.comap U.ι ∈ _
    rw [h1]
    exact Submonoid.one_mem _
  · exact Submonoid.subset_closure ⟨D, h D hD hDNeTop, rfl⟩

theorem monomial_of_nonunit_set_eq {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {M : X.IdealSheafData} (hM : isLocallyMonomial E M) :
    isLocallyMonomial E' M := by
  refine monomial_of_nonunit_subset (fun D hD hDNeTop => ?_) hM
  have hmem : D ∈ {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} := ⟨hD, hDNeTop⟩
  rw [h] at hmem
  obtain ⟨hDMem4, -⟩ := hmem
  exact hDMem4

theorem factorization_of_nonunit_set_eq {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {I M N : X.IdealSheafData} (hs : BoundaryFactorization E I M N) :
    BoundaryFactorization E' I M N := by
  refine ⟨hs.eq_mul, ?_, monomial_of_nonunit_set_eq h hs.monomial, ?_⟩
  · intro x hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (hs.supportSubset hx)
    have hDNeTop : D ≠ ⊤ := by
      intro hDTop2
      have hempty : (↑D.support : Set ↥X) = ∅ :=
        (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty D).1 hDTop2
      rw [hempty] at hxD
      simp at hxD
    have hmem : D ∈ {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} := ⟨hD, hDNeTop⟩
    rw [h] at hmem
    obtain ⟨hDMem4, -⟩ := hmem
    exact Set.mem_iUnion₂.2 ⟨D, hDMem4, hxD⟩
  · intro D hD C hC hCD hNeC
    by_cases hDNeTop : D = ⊤
    · exfalso
      have hempty : (↑D.support : Set ↥X) = ∅ :=
        (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty D).1 hDNeTop
      obtain ⟨y, hy⟩ := hC.nonempty
      have hy' := hCD hy
      rw [hempty] at hy'
      simp at hy'
    · have hmem : D ∈ {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤} := ⟨hD, hDNeTop⟩
      rw [← h] at hmem
      obtain ⟨hDMem4, -⟩ := hmem
      exact hs.minor2 D hDMem4 C hC hCD hNeC

private theorem mem_remove_unit_ideals_iff (E : List X.IdealSheafData)
    (D : X.IdealSheafData) :
    D ∈ ResolutionProblem.removeUnitIdeals E ↔ D ∈ E ∧ D ≠ ⊤ := by
  classical
  simp [ResolutionProblem.removeUnitIdeals, List.mem_filter]

theorem ResolutionProblem.BoundaryEquiv.nonunit_set_eq {E E' : List X.IdealSheafData}
    (h : ResolutionProblem.BoundaryEquiv E E') :
    {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤} := by
  have hE : ResolutionProblem.removeUnitIdeals E = ResolutionProblem.removeUnitIdeals E' :=
    (ResolutionProblem.boundary_equiv_iff E E').1 h
  ext D
  constructor
  · intro hD
    have hD' := (mem_remove_unit_ideals_iff E D).2 hD
    rw [hE] at hD'
    exact (mem_remove_unit_ideals_iff E' D).1 hD'
  · intro hD
    have hD' := (mem_remove_unit_ideals_iff E' D).2 hD
    rw [← hE] at hD'
    exact (mem_remove_unit_ideals_iff E D).1 hD'

theorem monomial_iff_of_boundary_equiv {E E' : List X.IdealSheafData}
    (h : ResolutionProblem.BoundaryEquiv E E') (M : X.IdealSheafData) :
    isLocallyMonomial E M ↔ isLocallyMonomial E' M :=
  ⟨fun hM => monomial_of_nonunit_set_eq h.nonunit_set_eq hM,
    fun hM => monomial_of_nonunit_set_eq h.symm.nonunit_set_eq hM⟩

theorem factorization_iff_of_boundary_equiv {E E' : List X.IdealSheafData}
    (h : ResolutionProblem.BoundaryEquiv E E') (I M N : X.IdealSheafData) :
    BoundaryFactorization E I M N ↔ BoundaryFactorization E' I M N :=
  ⟨fun hs => factorization_of_nonunit_set_eq h.nonunit_set_eq hs,
    fun hs => factorization_of_nonunit_set_eq h.symm.nonunit_set_eq hs⟩

private theorem support_top_eq_empty2 {X : Scheme.{u}} :
    ((⊤ : X.IdealSheafData).support : Set ↥X) = ∅ :=
  (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty
    (⊤ : X.IdealSheafData)).1 rfl

theorem empty_boundary_factorization (I : X.IdealSheafData) :
    BoundaryFactorization ([] : List X.IdealSheafData) I ⊤ I := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Scheme.IdealSheafData.one_eq_top, one_mul]
  · rw [support_top_eq_empty2]
    exact Set.empty_subset _
  · intro x
    refine ⟨⊤, by simp, fun _ => 0, ?_⟩
    rw [Scheme.IdealSheafData.comap_top, ← Scheme.IdealSheafData.one_eq_top]
    exact (Fin.prod_univ_zero _).symm
  · intro D hD
    exact absurd hD (by simp)

namespace BoundaryFactorization

variable {E : List X.IdealSheafData} {I M N : X.IdealSheafData}

theorem ideal_le_residual (h : BoundaryFactorization E I M N) : I ≤ N := by
  rw [h.eq_mul, Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_right

theorem ideal_le_monomial (h : BoundaryFactorization E I M N) : I ≤ M := by
  rw [h.eq_mul, Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_left

theorem residual_support_subset (h : BoundaryFactorization E I M N) :
    (↑N.support : Set ↥X) ⊆ (↑I.support : Set ↥X) := by
  intro x hx
  have hxN2 : x ∈ N.support := hx
  have hIN : I ≤ N := h.ideal_le_residual
  have h1 : stalkIdeal N x ≠ ⊤ := (mem_support_iff_stalk_ne_top N x).1 hxN2
  have h2 : stalkIdeal I x ≠ ⊤ := by
    intro hI
    apply h1
    have hle := stalk_ideal_mono hIN x
    rw [hI] at hle
    exact top_le_iff.1 hle
  exact (mem_support_iff_stalk_ne_top I x).2 h2

theorem monomial_support_subset (h : BoundaryFactorization E I M N) :
    (↑M.support : Set ↥X) ⊆ (↑I.support : Set ↥X) := by
  intro x hx
  have hxM : x ∈ M.support := hx
  have hIM : I ≤ M := h.ideal_le_monomial
  have h1 : stalkIdeal M x ≠ ⊤ := (mem_support_iff_stalk_ne_top M x).1 hxM
  have h2 : stalkIdeal I x ≠ ⊤ := by
    intro hI
    apply h1
    have hle := stalk_ideal_mono hIM x
    rw [hI] at hle
    exact top_le_iff.1 hle
  exact (mem_support_iff_stalk_ne_top I x).2 h2

theorem residual_contains_no_component (h : BoundaryFactorization E I M N)
    (hI : SupportContainsNoComponent I) : SupportContainsNoComponent N := by
  rw [support_contains_no_component_iff] at hI ⊢
  intro T hT hTLe
  exact hI T hT (hTLe.trans h.residual_support_subset)

theorem monomial_contains_no_component (h : BoundaryFactorization E I M N)
    (hI : SupportContainsNoComponent I) : SupportContainsNoComponent M := by
  rw [support_contains_no_component_iff] at hI ⊢
  intro T hT hsub
  refine hI T hT (fun x hx => ?_)
  have hxM : x ∈ M.support := hsub hx
  have hIM : I ≤ M := h.ideal_le_monomial
  have h1 : stalkIdeal M x ≠ ⊤ := (mem_support_iff_stalk_ne_top M x).1 hxM
  have h2 : stalkIdeal I x ≠ ⊤ := by
    intro hContra
    apply h1
    have hle := stalk_ideal_mono hIM x
    rw [hContra] at hle
    exact top_le_iff.1 hle
  exact (mem_support_iff_stalk_ne_top I x).2 h2

theorem residual_order_locus_subset (h : BoundaryFactorization E I M N) (c : ℕ) :
    orderLocus N c ⊆ orderLocus I c :=
  order_locus_antitone_ideal h.ideal_le_residual c

theorem monomial_order_locus_subset (h : BoundaryFactorization E I M N) (c : ℕ) :
    orderLocus M c ⊆ orderLocus I c :=
  order_locus_antitone_ideal h.ideal_le_monomial c

theorem order_at_eq_add {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    {E : List Y.IdealSheafData} {I M N : Y.IdealSheafData}
    (h : BoundaryFactorization E I M N) (x : ↥Y) :
    orderAt I x = orderAt M x + orderAt N x := by
  rw [h.eq_mul]
  exact order_at_mul k p M N x

private theorem comap_prod {Z W : Scheme.{u}} (f : W ⟶ Z) {κ : Type*}
    (s : Finset κ) (J : κ → Z.IdealSheafData) :
    (∏ i ∈ s, J i).comap f = ∏ i ∈ s, (J i).comap f := by
  induction s using Finset.cons_induction
  · rw [Finset.prod_empty, Finset.prod_empty, Scheme.IdealSheafData.one_eq_top,
      Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.one_eq_top]
  · rename_i b t hb ih
    rw [Finset.prod_cons, Finset.prod_cons, Scheme.IdealSheafData.comap_mul, ih]

theorem local_monomial_of_residual_order_zero (h : BoundaryFactorization E I M N) {x : ↥X}
    (hx : orderAt N x = 0) :
    ∃ (U : X.Opens) (e : Fin E.length → ℕ), x ∈ U ∧
      I.comap U.ι = ∏ i : Fin E.length, ((E.get i).comap U.ι) ^ e i := by
  have hLocalCoeffs : ∀ y : ↥X, ∃ V : X.Opens, y ∈ V ∧ ∃ c : Fin E.length → ℕ,
      M.comap V.ι = ∏ i : Fin E.length, ((E.get i).comap V.ι) ^ c i := h.monomial
  obtain ⟨U, hxU, a, haM⟩ := hLocalCoeffs x
  have hxN2 : x ∉ N.support := (order_at_eq_zero_iff N x).1 hx
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : X.Opens, (U₀ : Set ↥X) = ((N.support : Set ↥X))ᶜ :=
    ⟨⟨((N.support : Set ↥X))ᶜ, N.support.2.isOpen_compl⟩, rfl⟩
  have hx0 : x ∈ (U₀ : Set ↥X) := by
    rw [hU₀]
    exact hxN2
  have hxV : x ∈ U ⊓ U₀ := by
    have hmem : x ∈ ((U ⊓ U₀ : X.Opens) : Set ↥X) := by
      rw [TopologicalSpace.Opens.coe_inf]
      exact ⟨hxU, hx0⟩
    exact hmem
  have hle : U ⊓ U₀ ≤ U := inf_le_left
  have hcomp : X.homOfLE hle ≫ U.ι = (U ⊓ U₀).ι := by simp
  have restr : ∀ J : X.IdealSheafData,
      (J.comap U.ι).comap (X.homOfLE hle) = J.comap (U ⊓ U₀).ι := by
    intro J
    rw [← hcomp, Scheme.IdealSheafData.comap_comp]
  have hComapTop : N.comap (U ⊓ U₀).ι = ⊤ := by
    refine comap_eq_top_of_avoids_support _ N ?_
    intro y hy
    have hy1 : ((U ⊓ U₀).ι y) ∈ ((U ⊓ U₀ : X.Opens) : Set ↥X) := y.2
    rw [TopologicalSpace.Opens.coe_inf, hU₀] at hy1
    exact hy1.2 hy
  have hM : M.comap (U ⊓ U₀).ι
      = ∏ i : Fin E.length, ((E.get i).comap (U ⊓ U₀).ι) ^ a i := by
    rw [← restr M, haM, comap_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Scheme.IdealSheafData.comap_pow, restr]
  refine ⟨U ⊓ U₀, a, hxV, ?_⟩
  rw [h.eq_mul, Scheme.IdealSheafData.comap_mul, hComapTop,
    ← Scheme.IdealSheafData.one_eq_top, mul_one, hM]

end BoundaryFactorization

namespace ResolutionBlowupHypotheses

theorem canonical_boundary_factorization (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u}) (hT : T.Valid3) :
    BoundaryFactorization T.boundary T.ideal (boundaryMonomialPart T.boundary T.ideal)
      (residualPart T.boundary T.ideal) := by
  obtain ⟨M, N, h⟩ := hG.factorizationExists T hT
  exact boundary_factorization_of_exists T.boundary T.ideal ⟨(M, N), h⟩

theorem monomial_part_eq_of_unique (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (M N : T.scheme.IdealSheafData) (h : BoundaryFactorization T.boundary T.ideal M N) :
    boundaryMonomialPart T.boundary T.ideal = M :=
  (hG.factorizationUnique T hT _ _ M N (hG.canonical_boundary_factorization T hT) h).1

theorem residual_part_eq_of_boundary_factorization (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (M N : T.scheme.IdealSheafData) (h : BoundaryFactorization T.boundary T.ideal M N) :
    residualPart T.boundary T.ideal = N :=
  (hG.factorizationUnique T hT _ _ M N (hG.canonical_boundary_factorization T hT) h).2

theorem ideal_eq_monomial_mul_residual (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u})
    (hT : T.Valid3) :
    T.ideal = boundaryMonomialPart T.boundary T.ideal * residualPart T.boundary T.ideal :=
  (hG.canonical_boundary_factorization T hT).eq_mul

theorem residual_part_of_empty_boundary (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u})
    (hT : T.Valid3) (hE : T.boundary = []) :
    residualPart T.boundary T.ideal = T.ideal := by
  have h : BoundaryFactorization T.boundary T.ideal ⊤ T.ideal := by
    rw [hE]
    exact empty_boundary_factorization T.ideal
  exact residual_part_eq_of_boundary_factorization hG T hT ⊤ T.ideal h

theorem monomial_part_of_empty_boundary (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u})
    (hT : T.Valid3) (hE : T.boundary = []) :
    boundaryMonomialPart T.boundary T.ideal = ⊤ := by
  have h : BoundaryFactorization T.boundary T.ideal ⊤ T.ideal := by
    rw [hE]
    exact empty_boundary_factorization T.ideal
  exact hG.monomial_part_eq_of_unique T hT ⊤ T.ideal h

theorem residual_part_of_boundary_equiv (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (E' : List T.scheme.IdealSheafData) (hE : ResolutionProblem.BoundaryEquiv T.boundary E')
    (hT' : (T.withBoundary E').Valid3) :
    residualPart E' T.ideal = residualPart T.boundary T.ideal := by
  have h0 : BoundaryFactorization E' T.ideal (boundaryMonomialPart E' T.ideal)
      (residualPart E' T.ideal) :=
    hG.canonical_boundary_factorization (T.withBoundary E') hT'
  have h1 : BoundaryFactorization T.boundary T.ideal (boundaryMonomialPart E' T.ideal)
      (residualPart E' T.ideal) :=
    (factorization_iff_of_boundary_equiv hE T.ideal (boundaryMonomialPart E' T.ideal)
      (residualPart E' T.ideal)).mpr h0
  exact (residual_part_eq_of_boundary_factorization hG T hT _ _ h1).symm

theorem monomial_part_of_boundary_equiv (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (E' : List T.scheme.IdealSheafData) (hE : ResolutionProblem.BoundaryEquiv T.boundary E')
    (hT' : (T.withBoundary E').Valid3) :
    boundaryMonomialPart E' T.ideal = boundaryMonomialPart T.boundary T.ideal := by
  have h := hG.canonical_boundary_factorization T hT
  have h' : BoundaryFactorization E' T.ideal (boundaryMonomialPart T.boundary T.ideal)
      (residualPart T.boundary T.ideal) :=
    (factorization_iff_of_boundary_equiv hE T.ideal (boundaryMonomialPart T.boundary T.ideal)
      (residualPart T.boundary T.ideal)).1 h
  exact hG.monomial_part_eq_of_unique (T.withBoundary E') hT'
    (boundaryMonomialPart T.boundary T.ideal) (residualPart T.boundary T.ideal) h'

theorem residual_part_smooth_pullback (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structureMap2 = q)
    (hT' : (T.pullbackAlong Y q h).Valid3) :
    residualPart (T.pullbackAlong Y q h).boundary (T.pullbackAlong Y q h).ideal =
      (residualPart T.boundary T.ideal).comap h := by
  have hsplit : BoundaryFactorization T.boundary T.ideal (boundaryMonomialPart T.boundary T.ideal)
      (residualPart T.boundary T.ideal) := hG.canonical_boundary_factorization T hT
  have hPullbackSnc : BoundaryFactorization (T.pullbackAlong Y q h).boundary (T.pullbackAlong Y q h).ideal
      ((boundaryMonomialPart T.boundary T.ideal).comap h)
      ((residualPart T.boundary T.ideal).comap h) :=
    hG.pullbackFactorization T hT Y q h hq hT' (boundaryMonomialPart T.boundary T.ideal)
      (residualPart T.boundary T.ideal) hsplit
  exact residual_part_eq_of_boundary_factorization hG (T.pullbackAlong Y q h) hT'
    ((boundaryMonomialPart T.boundary T.ideal).comap h)
    ((residualPart T.boundary T.ideal).comap h) hPullbackSnc

theorem monomial_part_smooth_pullback (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structureMap2 = q)
    (hT' : (T.pullbackAlong Y q h).Valid3) :
    boundaryMonomialPart (T.pullbackAlong Y q h).boundary (T.pullbackAlong Y q h).ideal =
      (boundaryMonomialPart T.boundary T.ideal).comap h := by
  have h0 : BoundaryFactorization T.boundary T.ideal (boundaryMonomialPart T.boundary T.ideal)
      (residualPart T.boundary T.ideal) :=
    hG.canonical_boundary_factorization T hT
  have h1 : BoundaryFactorization (T.pullbackAlong Y q h).boundary (T.pullbackAlong Y q h).ideal
      ((boundaryMonomialPart T.boundary T.ideal).comap h)
      ((residualPart T.boundary T.ideal).comap h) :=
    hG.pullbackFactorization T hT Y q h hq hT'
      (boundaryMonomialPart T.boundary T.ideal) (residualPart T.boundary T.ideal) h0
  exact hG.monomial_part_eq_of_unique (T.pullbackAlong Y q h) hT'
    ((boundaryMonomialPart T.boundary T.ideal).comap h)
    ((residualPart T.boundary T.ideal).comap h) h1

theorem residual_part_smooth_pullback_equiv (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u})
    (hT : T.Valid3) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structureMap2 = q)
    (hT' : (T.pullbackAlong Y q h).Valid3) (E' : List Y.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
    (hT'' : ((T.pullbackAlong Y q h).withBoundary E').Valid3) :
    residualPart E' (T.ideal.comap h) = (residualPart T.boundary T.ideal).comap h := by
  have h0 : BoundaryFactorization T.boundary T.ideal (boundaryMonomialPart T.boundary T.ideal)
      (residualPart T.boundary T.ideal) :=
    hG.canonical_boundary_factorization T hT
  have h1 : BoundaryFactorization (T.pullbackAlong Y q h).boundary (T.pullbackAlong Y q h).ideal
      ((boundaryMonomialPart T.boundary T.ideal).comap h)
      ((residualPart T.boundary T.ideal).comap h) :=
    hG.pullbackFactorization T hT Y q h hq hT'
      (boundaryMonomialPart T.boundary T.ideal) (residualPart T.boundary T.ideal) h0
  have h2 : residualPart (T.pullbackAlong Y q h).boundary (T.pullbackAlong Y q h).ideal
      = (residualPart T.boundary T.ideal).comap h :=
    residual_part_eq_of_boundary_factorization hG (T.pullbackAlong Y q h) hT'
      ((boundaryMonomialPart T.boundary T.ideal).comap h)
      ((residualPart T.boundary T.ideal).comap h) h1
  have h3 : residualPart E' (T.ideal.comap h)
      = residualPart (T.pullbackAlong Y q h).boundary (T.pullbackAlong Y q h).ideal :=
    residual_part_of_boundary_equiv hG (T.pullbackAlong Y q h) hT' E' hE hT''
  exact h3.trans h2

theorem monomial_part_smooth_pullback_equiv (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u})
    (hT : T.Valid3) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structureMap2 = q)
    (hT' : (T.pullbackAlong Y q h).Valid3) (E' : List Y.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
    (hT'' : ((T.pullbackAlong Y q h).withBoundary E').Valid3) :
    boundaryMonomialPart E' (T.ideal.comap h) = (boundaryMonomialPart T.boundary T.ideal).comap h := by
  have h1 := hG.monomial_part_of_boundary_equiv (T.pullbackAlong Y q h) hT' E' hE hT''
  have h2 := hG.monomial_part_smooth_pullback T hT Y q h hq hT'
  exact h1.trans h2

theorem residual_part_base_change (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.baseChange2 L f).Valid3) :
    residualPart (T.baseChange2 L f).boundary (T.baseChange2 L f).ideal =
      (residualPart T.boundary T.ideal).comap
        (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) := by
  have hsplit : BoundaryFactorization T.boundary T.ideal (boundaryMonomialPart T.boundary T.ideal)
      (residualPart T.boundary T.ideal) := hG.canonical_boundary_factorization T hT
  have hbc := hG.baseChangeFactorization T hT L f hT' (boundaryMonomialPart T.boundary T.ideal)
    (residualPart T.boundary T.ideal) hsplit
  exact residual_part_eq_of_boundary_factorization hG (T.baseChange2 L f) hT' _ _ hbc

theorem monomial_part_base_change (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.baseChange2 L f).Valid3) :
    boundaryMonomialPart (T.baseChange2 L f).boundary (T.baseChange2 L f).ideal =
      (boundaryMonomialPart T.boundary T.ideal).comap
        (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) := by
  have h0 : BoundaryFactorization T.boundary T.ideal (boundaryMonomialPart T.boundary T.ideal)
      (residualPart T.boundary T.ideal) :=
    hG.canonical_boundary_factorization T hT
  have h1 : BoundaryFactorization (T.baseChange2 L f).boundary (T.baseChange2 L f).ideal
      ((boundaryMonomialPart T.boundary T.ideal).comap
        (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)))
      ((residualPart T.boundary T.ideal).comap
        (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))) :=
    hG.baseChangeFactorization T hT L f hT' (boundaryMonomialPart T.boundary T.ideal)
      (residualPart T.boundary T.ideal) h0
  exact hG.monomial_part_eq_of_unique (T.baseChange2 L f) hT'
    ((boundaryMonomialPart T.boundary T.ideal).comap
      (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)))
    ((residualPart T.boundary T.ideal).comap
      (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))) h1

theorem residual_part_base_change_equiv (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u})
    (hT : T.Valid3) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.baseChange2 L f).Valid3)
    (E' : List (T.baseChange2 L f).scheme.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv (T.baseChange2 L f).boundary E')
    (hT'' : ((T.baseChange2 L f).withBoundary E').Valid3) :
    residualPart E'
        (T.ideal.comap (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))) =
      (residualPart T.boundary T.ideal).comap
        (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) := by
  have h1 := hG.residual_part_of_boundary_equiv (T.baseChange2 L f) hT' E' hE hT''
  have h2 := hG.residual_part_base_change T hT L f hT'
  exact h1.trans h2

theorem monomial_part_base_change_equiv (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u})
    (hT : T.Valid3) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    (hT' : (T.baseChange2 L f).Valid3)
    (E' : List (T.baseChange2 L f).scheme.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv (T.baseChange2 L f).boundary E')
    (hT'' : ((T.baseChange2 L f).withBoundary E').Valid3) :
    boundaryMonomialPart E'
        (T.ideal.comap (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))) =
      (boundaryMonomialPart T.boundary T.ideal).comap
        (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) := by
  have h1 := hG.monomial_part_of_boundary_equiv (T.baseChange2 L f) hT' E' hE hT''
  have h2 := hG.monomial_part_base_change T hT L f hT'
  exact h1.trans h2

end ResolutionBlowupHypotheses

end SchemeGeometry

end
