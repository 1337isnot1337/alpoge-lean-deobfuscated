/- Reading edition
Realizes the blowup of affine space along a coordinate subspace as a Rees blowup, builds
its standard affine charts as open immersions isomorphic to affine space, and shows the
charts cover the blowup.
-/

import Mathlib
import R.AdditionalResults.R.ReesBlowupAffineCharts
import R.AdditionalResults.R.ReesBlowupUniversalProperty
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.R.ReesBlowupIdealOnAffineCharts
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.R.ReesAlgebraGradingAndGenerators
import R.AdditionalResults.C.CoordinateBlowupChartIdealTransforms
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

universe u

def liftedIndexSet (m : ℕ) (S : Finset (Fin m)) : Finset (ULift.{u} (Fin m)) :=
  S.map ⟨fun j => (ULift.up j : ULift.{u} (Fin m)), fun _ _ h => congrArg ULift.down h⟩

@[simp] theorem mem_liftedIndexSet {m : ℕ} (S : Finset (Fin m)) (x : ULift.{u} (Fin m)) :
    x ∈ liftedIndexSet.{u} m S ↔ x.down ∈ S := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
    exact ha
  · intro h
    exact Finset.mem_map.mpr ⟨x.down, h, rfl⟩

theorem up_mem_liftedIndexSet_iff {m : ℕ} (S : Finset (Fin m)) (j : Fin m) :
    (ULift.up j : ULift.{u} (Fin m)) ∈ liftedIndexSet.{u} m S ↔ j ∈ S :=
  mem_liftedIndexSet S _

theorem up_mem_liftedIndexSet {m : ℕ} {S : Finset (Fin m)} {j : Fin m} (hj : j ∈ S) :
    (ULift.up j : ULift.{u} (Fin m)) ∈ liftedIndexSet.{u} m S :=
  (mem_liftedIndexSet S _).mpr hj

theorem down_mem_of_mem_liftedIndexSet {m : ℕ} {S : Finset (Fin m)} {x : ULift.{u} (Fin m)}
    (hx : x ∈ liftedIndexSet.{u} m S) : x.down ∈ S :=
  (mem_liftedIndexSet S x).mp hx

abbrev coordinatePolyIdeal (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    Ideal (MvPolynomial (ULift.{u} (Fin m)) k) :=
  coordinateIdeal k (liftedIndexSet.{u} m S)

def affineSpaceSpecIso (k : Type u) [Field k] (m : ℕ) :
    affineCoordinateSpace k m ≅ Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k)) :=
  AffineSpace.SpecIso (ULift.{u} (Fin m)) (CommRingCat.of k)

private theorem appTop_comp_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : Γ(Z, ⊤)) : (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := rfl

private theorem specMap_appTop_gammaSpecInv {R S : CommRingCat.{u}} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop.hom ((Scheme.ΓSpecIso R).inv.hom x)
      = (Scheme.ΓSpecIso S).inv.hom (f.hom x) := by
  have h : (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop = f ≫ (Scheme.ΓSpecIso S).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso S).hom]
    simp [Scheme.ΓSpecIso_naturality]
  have h2 : ((Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop).hom x
      = (f ≫ (Scheme.ΓSpecIso S).inv).hom x := by rw [h]
  exact h2

private theorem specIso_inv_appTop_coord (k : Type u) [Field k] (m : ℕ)
    (j : ULift.{u} (Fin m)) :
    (affineSpaceSpecIso k m).inv.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) j)
      = (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X j) := by
  apply AlgebraicGeometry.AffineSpace.SpecIso_inv_appTop_coord

private theorem specIso_hom_appTop_X (k : Type u) [Field k] (m : ℕ)
    (j : ULift.{u} (Fin m)) :
    (affineSpaceSpecIso k m).hom.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X j))
      = AffineSpace.coord (Spec (CommRingCat.of k)) j := by
  rw [← specIso_inv_appTop_coord k m j, ← appTop_comp_apply, Iso.hom_inv_id]
  simp

private theorem specIso_inv_comp_projection (k : Type u) [Field k] (m : ℕ) :
    (affineSpaceSpecIso k m).inv ≫ affineSpaceProjection2 k m
      = Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} (Fin m)) k)) := by
  simp [affineSpaceSpecIso, affineSpaceProjection2]

abbrev coordinateBlowup (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) : Scheme.{u} :=
  blowup (coordinatePolyIdeal k m S)

def coordinateBlowupMap (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    coordinateBlowup k m S ⟶ affineCoordinateSpace k m :=
  ReesBlowup.structureMap3 (coordinatePolyIdeal k m S) ≫ (affineSpaceSpecIso k m).inv

private theorem specIdealSheaf_comap_specIso (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (specIdealSheaf (coordinatePolyIdeal k m S)).comap (affineSpaceSpecIso k m).hom
      = coordinateSubspaceIdeal k m S := by
  have : IsAffine (affineCoordinateSpace k m) := inferInstance
  have hImageEq : ((affineSpaceSpecIso k m).hom.appTop.hom) ''
      (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom) ''
        ((MvPolynomial.X : ULift.{u} (Fin m) → MvPolynomial (ULift.{u} (Fin m)) k) ''
          (↑(liftedIndexSet.{u} m S) : Set (ULift.{u} (Fin m)))))
      = (fun i => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
          (↑S : Set (Fin m)) := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
      exact ⟨j.down, Finset.mem_coe.mpr (down_mem_of_mem_liftedIndexSet (Finset.mem_coe.mp hj)),
        (specIso_hom_appTop_X k m j).symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k))).inv.hom
          (MvPolynomial.X (ULift.up i)),
        ⟨MvPolynomial.X (ULift.up i),
          ⟨ULift.up i, Finset.mem_coe.mpr (up_mem_liftedIndexSet (Finset.mem_coe.mp hi)), rfl⟩, rfl⟩,
        ?_⟩
      exact specIso_hom_appTop_X k m (ULift.up i)
  have hI : (coordinatePolyIdeal k m S : Ideal (MvPolynomial (ULift.{u} (Fin m)) k))
      = Ideal.span ((MvPolynomial.X : ULift.{u} (Fin m) → MvPolynomial (ULift.{u} (Fin m)) k) ''
          (↑(liftedIndexSet.{u} m S) : Set (ULift.{u} (Fin m)))) :=
    coordinate_ideal_eq_span k (liftedIndexSet.{u} m S)
  rw [spec_ideal_sheaf_def, Scheme.IdealSheafData.comap_of_ideal_top, coordinate_subspace_ideal_eq, hI,
    Ideal.map_span, Ideal.map_span, hImageEq]

theorem coordinateBlowup_isBlowup (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    isBlowup (coordinateBlowupMap k m S) (coordinateSubspaceIdeal k m S) := by
  rw [← specIdealSheaf_comap_specIso k m S]
  exact (rees_blowup_is_blowup (coordinatePolyIdeal k m S)).comp_iso2
    (affineSpaceSpecIso k m).symm

abbrev chartGenerator2 (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    ↥(coordinatePolyIdeal k m S) :=
  coordinateGenerator k (liftedIndexSet.{u} m S) (ULift.up s) (up_mem_liftedIndexSet hs)

abbrev CoordinateBlowupChartRing (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :=
  HomogeneousLocalization.Away (reesComponent (coordinatePolyIdeal k m S))
    (reesGenerator (coordinatePolyIdeal k m S) (chartGenerator2 k m S s hs))

def chartRingEquiv (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    CoordinateBlowupChartRing k m S s hs ≃+* MvPolynomial (ULift.{u} (Fin m)) k :=
  @coordinateBlowupChartEquiv k _ (ULift.{u} (Fin m)) (Classical.decEq _) (liftedIndexSet.{u} m S) (ULift.up s)
    (up_mem_liftedIndexSet hs)

def chartRingIso (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    CommRingCat.of (CoordinateBlowupChartRing k m S s hs) ≅
      CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k) :=
  (chartRingEquiv k m S s hs).toCommRingCatIso

def chartSpecIso (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    Spec (CommRingCat.of (CoordinateBlowupChartRing k m S s hs)) ≅
      Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin m)) k)) where
  hom := Spec.map (chartRingIso k m S s hs).inv
  inv := Spec.map (chartRingIso k m S s hs).hom
  hom_inv_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]

def coordinateBlowupChartIso (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    Spec (CommRingCat.of (CoordinateBlowupChartRing k m S s hs)) ≅ affineCoordinateSpace k m :=
  chartSpecIso k m S s hs ≪≫ (affineSpaceSpecIso k m).symm

def chartInclusionMap (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (hs : s ∈ S) :
    Spec (CommRingCat.of (CoordinateBlowupChartRing k m S s hs)) ⟶ coordinateBlowup k m S :=
  chartInclusion (coordinatePolyIdeal k m S) (chartGenerator2 k m S s hs)

instance chartInclusion_isOpenImmersion (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (hs : s ∈ S) : IsOpenImmersion (chartInclusionMap k m S s hs) :=
  instOpenImmersionChartInclusion (coordinatePolyIdeal k m S) (chartGenerator2 k m S s hs)

private def chartSubstitutionAlgHom (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] MvPolynomial (ULift.{u} (Fin m)) k :=
  @coordinateBlowupSubstitution k _ (ULift.{u} (Fin m)) (Classical.decEq _) (liftedIndexSet.{u} m S) (ULift.up s)

private theorem substitution_specIso_comm (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) :
    Spec.map (CommRingCat.ofHom (chartSubstitutionAlgHom k m S s).toRingHom)
        ≫ (affineSpaceSpecIso k m).inv
      = (affineSpaceSpecIso k m).inv ≫ coordinateBlowupChartMap k m S s := by
  refine AffineSpace.hom_ext ?_ ?_
  · show (Spec.map (CommRingCat.ofHom (chartSubstitutionAlgHom k m S s).toRingHom)
          ≫ (affineSpaceSpecIso k m).inv) ≫ affineSpaceProjection2 k m
      = ((affineSpaceSpecIso k m).inv ≫ coordinateBlowupChartMap k m S s) ≫ affineSpaceProjection2 k m
    rw [Category.assoc, Category.assoc, blowup_chart_map_comp_projection, specIso_inv_comp_projection,
      ← Spec.map_comp]
    congr 1
    ext r
    simp [chartSubstitutionAlgHom]
  · intro i
    show (Spec.map (CommRingCat.ofHom (chartSubstitutionAlgHom k m S s).toRingHom)
          ≫ (affineSpaceSpecIso k m).inv).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
      = ((affineSpaceSpecIso k m).inv ≫ coordinateBlowupChartMap k m S s).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
    rw [appTop_comp_apply, appTop_comp_apply, specIso_inv_appTop_coord,
      specMap_appTop_gammaSpecInv, blowup_chart_map_coord]
    by_cases hc : i.down ∈ S ∧ i.down ≠ s
    · rw [if_pos hc, map_mul, specIso_inv_appTop_coord, specIso_inv_appTop_coord]
      simp [chartSubstitutionAlgHom, ULift.ext_iff, hc.1, hc.2]
    · rw [if_neg hc, specIso_inv_appTop_coord]
      simp [chartSubstitutionAlgHom, ULift.ext_iff, hc]

theorem chart_comp_blowupMap (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    chartInclusionMap k m S s hs ≫ coordinateBlowupMap k m S =
      (coordinateBlowupChartIso k m S s hs).hom ≫ coordinateBlowupChartMap k m S s := by
  have hcomp : (chartRingEquiv k m S s hs).symm.toRingHom.comp
      (chartSubstitutionAlgHom k m S s).toRingHom
      = polynomialMap (coordinatePolyIdeal k m S) (chartGenerator2 k m S s hs) :=
    @chart_equiv_symm_comp_substitution k _ (ULift.{u} (Fin m)) (Classical.decEq _)
      (liftedIndexSet.{u} m S) (ULift.up s) (up_mem_liftedIndexSet hs)
  have hHomEq : CommRingCat.ofHom (polynomialMap (coordinatePolyIdeal k m S) (chartGenerator2 k m S s hs))
      = CommRingCat.ofHom (chartSubstitutionAlgHom k m S s).toRingHom ≫
        CommRingCat.ofHom (chartRingEquiv k m S s hs).symm.toRingHom := by
    rw [← hcomp]
    rfl
  show chartInclusion (coordinatePolyIdeal k m S) (chartGenerator2 k m S s hs) ≫
      (ReesBlowup.structureMap3 (coordinatePolyIdeal k m S) ≫ (affineSpaceSpecIso k m).inv)
    = (coordinateBlowupChartIso k m S s hs).hom ≫ coordinateBlowupChartMap k m S s
  rw [← Category.assoc, chart_inclusion_comp_structure_map, algebra_map_eq_chart_ring_map, hHomEq,
    Spec.map_comp, Category.assoc, substitution_specIso_comm k m S s, ← Category.assoc]
  rfl

theorem iSup_chart_ranges_eq_top (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    (⨆ i : ↥S, Scheme.Hom.opensRange (chartInclusionMap k m S i.1 i.2))
      = (⊤ : (coordinateBlowup k m S).Opens) := by
  refine le_antisymm le_top ?_
  rw [← coordinate_chart_ranges_cover k (liftedIndexSet.{u} m S)]
  refine iSup_le fun j => ?_
  refine le_iSup_of_le ⟨j.1.down, down_mem_of_mem_liftedIndexSet j.2⟩ ?_
  exact le_rfl

end SchemeGeometry

end
