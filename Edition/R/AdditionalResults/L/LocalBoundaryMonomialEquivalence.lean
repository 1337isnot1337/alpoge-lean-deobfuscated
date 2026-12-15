/- Reading edition
Characterizes local boundary monomials by membership in a generated submonoid and proves
preservation under boundary enlargement, equivalent boundary lists and pullback.
-/

import Mathlib
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryFactorizationAndBaseChange
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.M.MonomialityAlongTheOrderLocus
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace MonomialInvariant

variable {X : Scheme.{u}}

private theorem foldr_of_fn_mul_eq_prod {Z : Scheme.{u}} {n : ℕ} (f : Fin n → Z.IdealSheafData) :
    (List.ofFn f).foldr (· * ·) ⊤ = ∏ i, f i := by
  rw [← Scheme.IdealSheafData.one_eq_top]
  exact List.prod_ofFn

private theorem comap_mem_closure_of_mem_closure {Y Z : Scheme.{u}} (φ : Y ⟶ Z)
    (s : Set Z.IdealSheafData) (t : Set Y.IdealSheafData)
    (hst : ∀ A ∈ s, A.comap φ ∈ t) {w : Z.IdealSheafData}
    (hw : w ∈ Submonoid.closure s) : w.comap φ ∈ Submonoid.closure t := by
  induction hw using Submonoid.closure_induction with
  | mem A hA => exact Submonoid.subset_closure (hst A hA)
  | one =>
      have hCardPos10 : (1 : Z.IdealSheafData).comap φ = 1 := by
        simp [Scheme.IdealSheafData.one_eq_top]
      rw [hCardPos10]
      exact one_mem _
  | mul a b _ _ iha ihb =>
      rw [Scheme.IdealSheafData.comap_mul]
      exact mul_mem iha ihb

private theorem image_comap_eq_range_get_comap (E : List X.IdealSheafData) (U : X.Opens) :
    (fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E} =
      Set.range (fun i : Fin E.length => (E.get i).comap U.ι) := by
  ext w
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨i, hi, hGetEq⟩ := List.mem_iff_getElem.mp hD
    exact ⟨⟨i, hi⟩, by simp [hGetEq]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨E.get i, by simp, rfl⟩

private theorem local_monomial_iff_exists_powers (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) :
    IsBoundaryMonomialAt E M x ↔ ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
      M.comap U.ι =
        (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤ :=
  Iff.rfl

theorem local_monomial_iff_mem_closure (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) :
    IsBoundaryMonomialAt E M x ↔ ∃ U : X.Opens, x ∈ U ∧
      M.comap U.ι ∈
        Submonoid.closure ((fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  rw [local_monomial_iff_exists_powers]
  constructor
  · rintro ⟨U, hxU, a, ha⟩
    refine ⟨U, hxU, ?_⟩
    rw [image_comap_eq_range_get_comap, ha, foldr_of_fn_mul_eq_prod, Submonoid.mem_closure_range_iff_of_fintype]
    exact ⟨a, rfl⟩
  · rintro ⟨U, hxU, hmem⟩
    rw [image_comap_eq_range_get_comap, Submonoid.mem_closure_range_iff_of_fintype] at hmem
    obtain ⟨a, ha⟩ := hmem
    refine ⟨U, hxU, a, ?_⟩
    rw [foldr_of_fn_mul_eq_prod, ha]

theorem IsBoundaryMonomialAt.mono {E E' : List X.IdealSheafData}
    (h : ∀ D ∈ E, D ≠ ⊤ → D ∈ E') {M : X.IdealSheafData} {x : ↥X}
    (hM : IsBoundaryMonomialAt E M x) :
    IsBoundaryMonomialAt E' M x := by
  obtain ⟨U, hxU, hmem⟩ := (local_monomial_iff_mem_closure E M x).mp hM
  refine (local_monomial_iff_mem_closure E' M x).mpr ⟨U, hxU, ?_⟩
  refine Submonoid.closure_le.mpr ?_ hmem
  rintro w hw
  obtain ⟨D, hD, hDComap⟩ := hw
  have hEqAux : D.comap U.ι = w := hDComap
  subst hEqAux
  by_cases hDNeTop : D = ⊤
  · have hCardPos10 : D.comap U.ι = 1 := by
      simp [hDNeTop, Scheme.IdealSheafData.one_eq_top]
    rw [hCardPos10]
    exact SetLike.mem_coe.mpr (one_mem _)
  · exact Submonoid.subset_closure ⟨D, h D hD hDNeTop, rfl⟩

theorem IsBoundaryMonomialAt.of_non_top_set_eq {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {M : X.IdealSheafData} {x : ↥X} (hM : IsBoundaryMonomialAt E M x) :
    IsBoundaryMonomialAt E' M x :=
  hM.mono fun D hD hDProp => (((Set.ext_iff.mp h) D).mp ⟨hD, hDProp⟩).1

theorem IsBoundaryMonomialAt.of_boundary_equiv {E E' : List X.IdealSheafData}
    (h : ResolutionProblem.BoundaryEquiv E E') {M : X.IdealSheafData} {x : ↥X}
    (hM : IsBoundaryMonomialAt E M x) :
    IsBoundaryMonomialAt E' M x :=
  hM.of_non_top_set_eq h.nonunit_set_eq

theorem local_monomial_iff_of_boundary_equiv {E E' : List X.IdealSheafData}
    (h : ResolutionProblem.BoundaryEquiv E E') (M : X.IdealSheafData) (x : ↥X) :
    IsBoundaryMonomialAt E M x ↔ IsBoundaryMonomialAt E' M x :=
  ⟨fun hM => hM.of_boundary_equiv h, fun hM => hM.of_boundary_equiv h.symm⟩

theorem replace_boundary_of_equiv (hG : BoundaryIntersectionHypotheses.{u})
    (T : ResolutionProblem.{u}) (hT : IsMonomialOnOrderLocus T)
    (E' : List T.scheme.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv T.boundary E') :
    IsMonomialOnOrderLocus (T.withBoundary E') :=
  { valid := hG.boundaryChange T hT.valid E' hE
    localBoundaryCondition := fun x hx => (hT.localBoundaryCondition x hx).of_boundary_equiv hE }

theorem IsBoundaryMonomialAt.comap2 {Y : Scheme.{u}} (g : Y ⟶ X) (E : List X.IdealSheafData)
    (I : X.IdealSheafData) (y : ↥Y)
    (h : IsBoundaryMonomialAt E I (g y)) :
    IsBoundaryMonomialAt (E.map fun D => D.comap g) (I.comap g) y := by
  obtain ⟨U, hxU, hmem⟩ := (local_monomial_iff_mem_closure E I (g y)).mp h
  refine (local_monomial_iff_mem_closure (E.map fun D => D.comap g) (I.comap g) y).mpr
    ⟨g ⁻¹ᵁ U, hxU, ?_⟩
  have hcomp : ∀ (Z W : Scheme.{u}) (a : Z ⟶ W) (b : W ⟶ X) (A : X.IdealSheafData),
      (A.comap b).comap a = A.comap (a ≫ b) := by
    intro Z W a b A
    simp [Scheme.IdealSheafData.comap_comp]
  have key : ∀ A : X.IdealSheafData,
      (A.comap g).comap (g ⁻¹ᵁ U).ι = (A.comap U.ι).comap (morphismRestrict g U) := by
    intro A
    simp only [hcomp]
    simp [morphismRestrict_ι]
  rw [key]
  refine comap_mem_closure_of_mem_closure (morphismRestrict g U) _ _ ?_ hmem
  rintro A ⟨D, hD, rfl⟩
  exact ⟨D.comap g, List.mem_map.mpr ⟨D, hD, rfl⟩, key D⟩

end MonomialInvariant

end SchemeGeometry

end
