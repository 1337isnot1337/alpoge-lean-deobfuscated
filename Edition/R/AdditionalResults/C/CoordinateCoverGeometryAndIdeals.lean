/- Reading edition
Establishes geometric properties of coordinate covers, recovers local ideals from their
glued ideal, transports Jacobian charts, and bounds the cover dimension.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.A.AffineEtaleCoversByOpenCoproducts
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace CoordinateCoverResolution

namespace CoordinateCoverData

variable {T : ResolutionProblem.{u}}

abbrev chartScheme (D : CoordinateCoverData T) (i : D.idx) : Scheme.{u} := (D.opens i).toScheme

abbrev componentInclusion (D : CoordinateCoverData T) (i : D.idx) : D.chartScheme i ⟶ D.coverScheme :=
  Sigma.ι (fun j : D.idx => (D.opens j).toScheme) i

theorem is_open_immersion_component_inclusion (D : CoordinateCoverData T) (i : D.idx) :
    IsOpenImmersion (D.componentInclusion i) := by
  show IsOpenImmersion (Sigma.ι (fun j : D.idx => (D.opens j).toScheme) i)
  infer_instance

instance instOpenImmersionComponentInclusion (D : CoordinateCoverData T) (i : D.idx) :
    IsOpenImmersion (D.componentInclusion i) :=
  is_open_immersion_component_inclusion D i

theorem is_closed_immersion_component_inclusion (D : CoordinateCoverData T) (i : D.idx) :
    IsClosedImmersion (D.componentInclusion i) := by
  show IsClosedImmersion (Sigma.ι (fun j : D.idx => (D.opens j).toScheme) i)
  infer_instance

instance instClosedImmersionComponentInclusion (D : CoordinateCoverData T) (i : D.idx) :
    IsClosedImmersion (D.componentInclusion i) :=
  is_closed_immersion_component_inclusion D i

theorem quasi_compact_component_inclusion (D : CoordinateCoverData T) (i : D.idx) :
    QuasiCompact (D.componentInclusion i) := by
  show QuasiCompact (Sigma.ι (fun j : D.idx => (D.opens j).toScheme) i)
  infer_instance

instance instQuasiCompactComponentInclusion (D : CoordinateCoverData T) (i : D.idx) :
    QuasiCompact (D.componentInclusion i) :=
  quasi_compact_component_inclusion D i

theorem component_inclusion_comp_projection (D : CoordinateCoverData T) (i : D.idx) :
    D.componentInclusion i ≫ D.coverProjection = (D.opens i).ι := by
  exact sigma_iota_coproduct T.scheme D.opens i

theorem component_inclusion_comp_projection_assoc2 (D : CoordinateCoverData T) (i : D.idx) {Z : Scheme.{u}}
    (h : T.scheme ⟶ Z) :
    D.componentInclusion i ≫ D.coverProjection ≫ h = (D.opens i).ι ≫ h := by
  exact sigma_iota_coproduct_assoc2 T.scheme D.opens i h

theorem projection_component_mem_open (D : CoordinateCoverData T) (i : D.idx) (y : D.chartScheme i) :
    D.coverProjection.base ((D.componentInclusion i).base y) ∈ D.opens i := by
  have hmem : D.coverProjection.base ((D.componentInclusion i).base y) ∈ Set.range (D.opens i).ι.base := by
    rw [← component_inclusion_comp_projection D i]
    exact ⟨y, rfl⟩
  rw [Scheme.Opens.range_ι] at hmem
  exact hmem

private theorem comap_pushforward_component_ideal (D : CoordinateCoverData T) (i : D.idx) :
    (pushforwardIdeal (D.componentInclusion i) (D.ideals3 i)).comap (D.componentInclusion i) = D.ideals3 i :=
  SchemeGeometry.comap_ker_subscheme_open_immersion (D.ideals3 i) (D.componentInclusion i)

private theorem pushforward_ideal_eq_ker {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    (I : X.IdealSheafData) : pushforwardIdeal f I = Scheme.Hom.ker (I.subschemeι ≫ f) := rfl

private theorem sections_bot_subsingleton (Z : Scheme.{u}) :
    Subsingleton ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens))) := by
  have ht : CategoryTheory.Limits.IsTerminal (Z.presheaf.obj (Opposite.op (⊥ : Z.Opens))) :=
    TopCat.Sheaf.isTerminalOfEmpty Z.sheaf
  refine ⟨fun a b => ?_⟩
  have h := ht.hom_ext
    (CommRingCat.ofHom (RingHom.fst ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))
      ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))))
    (CommRingCat.ofHom (RingHom.snd ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))
      ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))))
  exact congrArg (fun m => (CommRingCat.Hom.hom m) (a, b)) h

private theorem ker_ideal_eq_top_of_disjoint_range {Y Z : Scheme.{u}} (g : Z ⟶ Y) [QuasiCompact g]
    (U : Y.affineOpens) (hdisj : ∀ z : ↥Z, g.base z ∉ (U.1 : Set ↥Y)) :
    (Scheme.Hom.ker g).ideal U = ⊤ := by
  have hempty : g ⁻¹ᵁ U.1 = ⊥ := by
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_bot]
    refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    exact hdisj z hz
  have hsub : Subsingleton ↥(Z.presheaf.obj (Opposite.op (g ⁻¹ᵁ U.1))) := by
    rw [hempty]
    exact sections_bot_subsingleton Z
  rw [Scheme.Hom.ker_apply]
  refine (Ideal.eq_top_iff_one _).mpr ?_
  rw [RingHom.mem_ker, map_one]
  exact Subsingleton.elim _ _

private theorem other_component_pushforward_eq_top (D : CoordinateCoverData T) {i j : D.idx} (hij : j ≠ i)
    (W : D.coverScheme.Opens) (hW : IsAffineOpen W)
    (hsub : ∀ y ∈ (W : Set ↥D.coverScheme), y ∈ Set.range (D.componentInclusion i).base) :
    (pushforwardIdeal (D.componentInclusion j) (D.ideals3 j)).ideal ⟨W, hW⟩ = ⊤ := by
  rw [pushforward_ideal_eq_ker]
  refine ker_ideal_eq_top_of_disjoint_range ((D.ideals3 j).subschemeι ≫ D.componentInclusion j) ⟨W, hW⟩ ?_
  intro z hz
  obtain ⟨v, hWitness⟩ := hsub _ hz
  have hcomp : ((D.ideals3 j).subschemeι ≫ D.componentInclusion j).base z
      = (D.componentInclusion j).base ((D.ideals3 j).subschemeι.base z) := rfl
  exact sigma_injections_ne_of_ne (fun t : D.idx => (D.opens t).toScheme) hij
    ((D.ideals3 j).subschemeι.base z) v (hcomp.symm.trans hWitness.symm)

theorem comap_cover_coordinate_ideal (D : CoordinateCoverData T) (i : D.idx) :
    D.coverCoordinateIdeal.comap (D.componentInclusion i) = D.ideals3 i := by
  have hDefEq : D.coverCoordinateIdeal
      = ⨅ j : D.idx, pushforwardIdeal (D.componentInclusion j) (D.ideals3 j) := rfl
  refine le_antisymm ?_ ?_
  · rw [hDefEq]
    exact le_trans (Scheme.IdealSheafData.comap_mono (D.componentInclusion i) (iInf_le _ i))
      (le_of_eq (comap_pushforward_component_ideal D i))
  · rw [Scheme.IdealSheafData.le_def]
    intro V
    have hW : IsAffineOpen ((D.componentInclusion i) ''ᵁ V.1) :=
      V.2.image_of_isOpenImmersion (D.componentInclusion i)
    have hle : V.1 ≤ (D.componentInclusion i) ⁻¹ᵁ ((D.componentInclusion i) ''ᵁ V.1) := fun x hx => ⟨x, hx, rfl⟩
    have hsub : ∀ y ∈ ((((D.componentInclusion i) ''ᵁ V.1) : D.coverScheme.Opens) : Set ↥D.coverScheme),
        y ∈ Set.range (D.componentInclusion i).base := by
      rintro y ⟨v, hWitness, rfl⟩
      exact ⟨v, rfl⟩
    have h1 := Scheme.IdealSheafData.comap_ideal_eq_map D.coverCoordinateIdeal (D.componentInclusion i)
      ⟨_, hW⟩ V hle
    have h2 := Scheme.IdealSheafData.comap_ideal_eq_map
      (pushforwardIdeal (D.componentInclusion i) (D.ideals3 i)) (D.componentInclusion i) ⟨_, hW⟩ V hle
    have h3 : D.coverCoordinateIdeal.ideal ⟨_, hW⟩
        = (pushforwardIdeal (D.componentInclusion i) (D.ideals3 i)).ideal ⟨_, hW⟩ := by
      rw [hDefEq]
      simp only [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
      refine le_antisymm (iInf_le _ i) (le_iInf fun j => ?_)
      by_cases hj : j = i
      · rw [hj]
      · rw [other_component_pushforward_eq_top D hj _ hW hsub]
        exact le_top
    have h4 : (D.coverCoordinateIdeal.comap (D.componentInclusion i)).ideal V = (D.ideals3 i).ideal V := by
      rw [h1, h3, ← h2, comap_pushforward_component_ideal D i]
    exact le_of_eq h4.symm

abbrev componentOpen (D : CoordinateCoverData T) (i : D.idx) : D.coverScheme.Opens :=
  (D.componentInclusion i).opensRange

theorem component_inclusion_range_eq (D : CoordinateCoverData T) (i : D.idx) :
    Set.range (D.componentInclusion i).base = Set.range (D.componentOpen i).ι.base :=
  (Scheme.Opens.range_ι (D.componentOpen i)).symm

abbrev componentOpenIso (D : CoordinateCoverData T) (i : D.idx) :
    D.chartScheme i ≅ (D.componentOpen i).toScheme :=
  IsOpenImmersion.isoOfRangeEq (D.componentInclusion i) (D.componentOpen i).ι (component_inclusion_range_eq D i)

theorem component_open_iso_hom_comp_inclusion (D : CoordinateCoverData T) (i : D.idx) :
    (D.componentOpenIso i).hom ≫ (D.componentOpen i).ι = D.componentInclusion i := by
  show (IsOpenImmersion.isoOfRangeEq (D.componentInclusion i) (D.componentOpen i).ι
      (component_inclusion_range_eq D i)).hom ≫ (D.componentOpen i).ι = D.componentInclusion i
  simp

theorem component_open_inclusion_comp_projection (D : CoordinateCoverData T) (i : D.idx) :
    (D.componentOpen i).ι ≫ D.coverProjection = (D.componentOpenIso i).inv ≫ (D.opens i).ι := by
  have h : (D.componentOpenIso i).inv ≫ D.componentInclusion i = (D.componentOpen i).ι := by
    simp [CoordinateCoverData.componentOpenIso]
  rw [← h, Category.assoc, component_inclusion_comp_projection]

theorem exists_component_preimage (D : CoordinateCoverData T) (x : ↥D.coverScheme) :
    ∃ (i : D.idx) (y : D.chartScheme i), (D.componentInclusion i).base y = x := by
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk fun j : D.idx => (D.opens j).toScheme).surjective x
  refine ⟨i, y, ?_⟩
  show (Sigma.ι (fun j : D.idx => (D.opens j).toScheme) i).base y = x
  simpa using hx

theorem exists_component_open_mem (D : CoordinateCoverData T) (x : ↥D.coverScheme) :
    ∃ i : D.idx, x ∈ D.componentOpen i := by
  have hsurj : Function.Surjective ⇑(sigmaMk fun j : D.idx => (D.opens j).toScheme) :=
    (sigmaMk fun j : D.idx => (D.opens j).toScheme).surjective
  obtain ⟨⟨i, y⟩, hx⟩ := hsurj x
  have hx' : (Sigma.ι (fun j : D.idx => (D.opens j).toScheme) i).base y = x := by
    simpa using hx
  refine ⟨i, ?_⟩
  have hmem : x ∈ Set.range (D.componentInclusion i).base := ⟨y, hx'⟩
  exact hmem

theorem is_affine_open_component (D : CoordinateCoverData T) (i : D.idx) (h : IsAffineOpen (D.opens i)) :
    IsAffineOpen (D.componentOpen i) := by
  have hA : IsAffine ((D.opens i).toScheme) := h
  have hO : IsOpenImmersion (D.componentInclusion i) := is_open_immersion_component_inclusion D i
  exact isAffineOpen_opensRange (D.componentInclusion i)

theorem restrict_ideal_component_open (D : CoordinateCoverData T) (i : D.idx) (J : D.coverScheme.IdealSheafData) :
    restrictIdeal2 J (D.componentOpen i) = (J.comap (D.componentInclusion i)).comap (D.componentOpenIso i).inv := by
  have h : (D.componentOpenIso i).inv ≫ D.componentInclusion i = (D.componentOpen i).ι := by
    simp [CoordinateCoverData.componentOpenIso]
  rw [restrict_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp, h]

theorem restrict_cover_coordinate_ideal (D : CoordinateCoverData T) (i : D.idx) :
    restrictIdeal2 D.coverCoordinateIdeal (D.componentOpen i) =
      (D.ideals3 i).comap (D.componentOpenIso i).inv := by
  rw [restrict_ideal_component_open D i D.coverCoordinateIdeal, comap_cover_coordinate_ideal D i]

theorem cover_coordinate_ideal_eq_iInf (D : CoordinateCoverData T) :
    D.coverCoordinateIdeal = ⨅ i : D.idx, pushforwardIdeal (D.componentInclusion i) (D.ideals3 i) :=
  rfl

theorem cover_coordinate_ideal_le_pushforward (D : CoordinateCoverData T) (i : D.idx) :
    D.coverCoordinateIdeal ≤ pushforwardIdeal (D.componentInclusion i) (D.ideals3 i) := by
  rw [cover_coordinate_ideal_eq_iInf]
  exact iInf_le _ i

theorem cover_projection_locally_open_immersion (D : CoordinateCoverData T) :
    CoordinateCoverStage.IsLocallyOpenImmersion D.coverProjection := by
  intro x
  obtain ⟨i, hi⟩ := D.exists_component_open_mem x
  refine ⟨D.componentOpen i, hi, ?_⟩
  rw [component_open_inclusion_comp_projection D i]
  infer_instance

theorem restrict_projection_comap (D : CoordinateCoverData T) (i : D.idx)
    (J : T.scheme.IdealSheafData) :
    restrictIdeal2 (J.comap D.coverProjection) (D.componentOpen i) =
      (restrictIdeal2 J (D.opens i)).comap (D.componentOpenIso i).inv := by
  rw [restrict_ideal_eq_comap, restrict_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, component_open_inclusion_comp_projection]

private theorem component_chart_map_comp_projection (D : CoordinateCoverData T) (i : D.idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structureMap2 (D.opens i) n) :
    ((D.componentOpenIso i).inv ≫ c.map) ≫ affineSpaceProjection2 T.base n =
      (D.componentOpen i).ι ≫ (D.coverProjection ≫ T.structureMap2) := by
  rw [Category.assoc, c.map_comp2, ← Category.assoc, ← component_open_inclusion_comp_projection,
    Category.assoc]

private theorem etale_component_chart_map (D : CoordinateCoverData T) (i : D.idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structureMap2 (D.opens i) n) :
    Etale ((D.componentOpenIso i).inv ≫ c.map) := by
  have h1 : Etale c.map := c.etale2
  have h2 : IsIso ((D.componentOpenIso i).inv) := inferInstance
  have h3 : IsOpenImmersion ((D.componentOpenIso i).inv) := inferInstance
  have h4 : Etale ((D.componentOpenIso i).inv) := inferInstance
  infer_instance

def componentChart (D : CoordinateCoverData T) (i : D.idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structureMap2 (D.opens i) n) :
    EtaleCoordinateChart (D.coverProjection ≫ T.structureMap2) (D.componentOpen i) n where
  map := (D.componentOpenIso i).inv ≫ c.map
  map_comp2 := component_chart_map_comp_projection D i c
  etale2 := etale_component_chart_map D i c

theorem component_chart_map (D : CoordinateCoverData T) (i : D.idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structureMap2 (D.opens i) n) :
    (D.componentChart i c).map = (D.componentOpenIso i).inv ≫ c.map := rfl

theorem component_chart_coordinate_ideal (D : CoordinateCoverData T) (i : D.idx) {n : ℕ}
    (c : EtaleCoordinateChart T.structureMap2 (D.opens i) n) (S : Finset (Fin n)) :
    (D.componentChart i c).coordinateIdeal S = (c.coordinateIdeal S).comap (D.componentOpenIso i).inv := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap, component_chart_map,
    ← Scheme.IdealSheafData.comap_comp]

private theorem ideal_eq_of_map_eq_of_bijective {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    {I I' : Ideal A} (h : Ideal.map φ I = Ideal.map φ I') : I = I' := by
  ext x
  constructor
  · intro hx
    have hmem : φ x ∈ Ideal.map φ I' := by
      rw [← h]
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp hmem
    have haxAux : a = x := hinj hax
    rw [haxAux] at ha
    exact ha
  · intro hx
    have hmem : φ x ∈ Ideal.map φ I := by
      rw [h]
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp hmem
    have haxAux : a = x := hinj hax
    rw [haxAux] at ha
    exact ha

private theorem top_le_preimage_open_inclusion2 {X : Scheme.{u}} (V : X.Opens) :
    (⊤ : V.toScheme.Opens) ≤ (TopologicalSpace.Opens.map V.ι.base).obj V := by
  intro y _
  exact y.2

private theorem open_inclusion_appLE_eq_top_iso_inv {X : Scheme.{u}} (V : X.Opens) :
    V.ι.appLE V ⊤ (top_le_preimage_open_inclusion2 V) = V.topIso.inv := by
  simp
  rfl

private theorem ideal_eq_of_comap_eq_on_affine {X : Scheme.{u}} {I J : X.IdealSheafData}
    (V : X.Opens) (hV : IsAffineOpen V) (h : I.comap V.ι = J.comap V.ι) :
    I.ideal ⟨V, hV⟩ = J.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have hIComap := Scheme.IdealSheafData.comap_ideal_eq_map I V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_preimage_open_inclusion2 V)
  have hJComap := Scheme.IdealSheafData.comap_ideal_eq_map J V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_preimage_open_inclusion2 V)
  rw [h] at hIComap
  have hinj : Function.Injective
      (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_preimage_open_inclusion2 V))) := by
    rw [open_inclusion_appLE_eq_top_iso_inv V]
    exact V.topIso.symm.commRingCatIsoToRingEquiv.injective
  have hsurj : Function.Surjective
      (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (top_le_preimage_open_inclusion2 V))) := by
    rw [open_inclusion_appLE_eq_top_iso_inv V]
    exact V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  exact ideal_eq_of_map_eq_of_bijective _ hinj hsurj (hIComap.symm.trans hJComap)

private theorem ideal_sheaf_eq_of_open_cover {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (hU : iSup U = ⊤) {I J : X.IdealSheafData}
    (h : ∀ i : ι, I.comap (U i).ι = J.comap (U i).ι) : I = J := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := {W : X.affineOpens // ∃ i : ι, (W.1 : X.Opens) ≤ U i})
    (fun W => W.1) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ iSup U := by
      rw [hU]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨V, hV, hxV, hVU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hi
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, i, hVU⟩, hxV⟩
  · rintro ⟨⟨W, hW⟩, i, hWU⟩
    refine ideal_eq_of_comap_eq_on_affine W hW ?_
    have e1 : I.comap W.ι = (I.comap (U i).ι).comap (X.homOfLE hWU) := by
      rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    have e2 : J.comap W.ι = (J.comap (U i).ι).comap (X.homOfLE hWU) := by
      rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    rw [e1, e2, h i]

theorem ideal_eq_of_component_comap_eq (D : CoordinateCoverData T) {J J' : D.coverScheme.IdealSheafData}
    (h : ∀ i : D.idx, J.comap (D.componentInclusion i) = J'.comap (D.componentInclusion i)) : J = J' := by
  refine ideal_sheaf_eq_of_open_cover (fun i : D.idx => D.componentOpen i) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨i, hi⟩ := D.exists_component_open_mem x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  · intro i
    have h1 := restrict_ideal_component_open D i J
    have h2 := restrict_ideal_component_open D i J'
    rw [h i] at h1
    exact h1.trans h2.symm

private theorem ideal_le_of_map_le_of_bijective {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    {I I' : Ideal A} (h : Ideal.map φ I ≤ Ideal.map φ I') : I ≤ I' := by
  intro a ha
  have h1 : φ a ∈ Ideal.map φ I' := h (Ideal.mem_map_of_mem φ ha)
  obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp h1
  have hbaEq : b = a := hinj hba
  rwa [hbaEq] at hb

private theorem ideal_le_of_comap_le_on_affine {Y : Scheme.{u}} {J J' : Y.IdealSheafData}
    (V : Y.Opens) (hV : IsAffineOpen V) (h : J.comap V.ι ≤ J'.comap V.ι) :
    J.ideal ⟨V, hV⟩ ≤ J'.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have hJComap2 := Scheme.IdealSheafData.comap_ideal_eq_map J V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_preimage_open_inclusion2 V)
  have hJPrimeComap := Scheme.IdealSheafData.comap_ideal_eq_map J' V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (top_le_preimage_open_inclusion2 V)
  have hle := Scheme.IdealSheafData.le_def.mp h ⟨⊤, isAffineOpen_top V.toScheme⟩
  rw [hJComap2, hJPrimeComap, open_inclusion_appLE_eq_top_iso_inv V] at hle
  have hinj : Function.Injective (CommRingCat.Hom.hom V.topIso.inv) :=
    V.topIso.symm.commRingCatIsoToRingEquiv.injective
  have hsurj : Function.Surjective (CommRingCat.Hom.hom V.topIso.inv) :=
    V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  exact ideal_le_of_map_le_of_bijective _ hinj hsurj hle

private theorem ideal_sheaf_le_of_local_affine_le {Y : Scheme.{u}} {J J' : Y.IdealSheafData}
    (V : ↥Y → Y.Opens) (hmem : ∀ y : ↥Y, y ∈ V y)
    (hloc : ∀ (y : ↥Y) (W : Y.Opens) (hW : IsAffineOpen W), W ≤ V y →
      J.ideal ⟨W, hW⟩ ≤ J'.ideal ⟨W, hW⟩) :
    J ≤ J' := by
  have key : J ⊓ J' = J := by
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (ι := {W : Y.affineOpens // ∃ y : ↥Y, (W.1 : Y.Opens) ≤ V y})
      (fun W => W.1) ?_ ?_
    · rw [eq_top_iff]
      intro x _
      obtain ⟨W, hW, hxW, hWV⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (hmem x)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, x, hWV⟩, hxW⟩
    · rintro ⟨⟨W, hW⟩, y, hWV⟩
      show (J ⊓ J').ideal ⟨W, hW⟩ = J.ideal ⟨W, hW⟩
      simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply, inf_eq_left]
      exact hloc y W hW hWV
  exact inf_eq_left.mp key

theorem ideal_le_of_component_comap_le (D : CoordinateCoverData T) {J J' : D.coverScheme.IdealSheafData}
    (h : ∀ i : D.idx, J.comap (D.componentInclusion i) ≤ J'.comap (D.componentInclusion i)) : J ≤ J' := by
  classical
  choose chartIndex hCover17 using D.exists_component_open_mem
  refine ideal_sheaf_le_of_local_affine_le (fun y => D.componentOpen (chartIndex y)) hCover17 ?_
  intro y W hW hyMem
  refine ideal_le_of_comap_le_on_affine W hW ?_
  have hrange : Set.range W.ι.base ⊆ Set.range (D.componentInclusion (chartIndex y)).base := by
    rw [Scheme.Opens.range_ι, component_inclusion_range_eq D (chartIndex y), Scheme.Opens.range_ι]
    exact hyMem
  have hg : IsOpenImmersion.lift (D.componentInclusion (chartIndex y)) W.ι hrange ≫ D.componentInclusion (chartIndex y)
      = W.ι :=
    IsOpenImmersion.lift_fac (D.componentInclusion (chartIndex y)) W.ι hrange
  have e1 : J.comap W.ι
      = (J.comap (D.componentInclusion (chartIndex y))).comap
        (IsOpenImmersion.lift (D.componentInclusion (chartIndex y)) W.ι hrange) := by
    rw [← Scheme.IdealSheafData.comap_comp, hg]
  have e2 : J'.comap W.ι
      = (J'.comap (D.componentInclusion (chartIndex y))).comap
        (IsOpenImmersion.lift (D.componentInclusion (chartIndex y)) W.ι hrange) := by
    rw [← Scheme.IdealSheafData.comap_comp, hg]
  rw [e1, e2]
  exact Scheme.IdealSheafData.comap_mono _ (h (chartIndex y))

theorem etale_cover_projection (D : CoordinateCoverData T) : Etale D.coverProjection := by
  exact etale_open_coproduct_map T.scheme D.opens

instance instEtaleCoverProjection (D : CoordinateCoverData T) : Etale D.coverProjection :=
  etale_cover_projection D

theorem smooth_cover_projection (D : CoordinateCoverData T) : Smooth D.coverProjection := by
  have het : Etale D.coverProjection := etale_cover_projection D
  infer_instance

instance instSmoothCoverProjection (D : CoordinateCoverData T) : Smooth D.coverProjection :=
  smooth_cover_projection D

theorem flat_cover_projection (D : CoordinateCoverData T) : Flat D.coverProjection := by
  have he : Etale D.coverProjection := etale_cover_projection D
  have hs : Smooth D.coverProjection := inferInstance
  infer_instance

theorem locally_finite_type_cover_projection (D : CoordinateCoverData T) : LocallyOfFiniteType D.coverProjection := by
  exact locally_finite_type_open_coproduct_map T.scheme D.opens

instance instLocallyFiniteTypeCoverProjection (D : CoordinateCoverData T) : LocallyOfFiniteType D.coverProjection :=
  locally_finite_type_cover_projection D

theorem surjective_cover_projection (D : CoordinateCoverData T) (h : iSup D.opens = ⊤) :
    Surjective D.coverProjection := by
  exact surjective_open_coproduct_map T.scheme D.opens h

theorem is_affine_cover_of_affine_opens (D : CoordinateCoverData T) (h : ∀ i : D.idx, IsAffineOpen (D.opens i)) :
    IsAffine D.coverScheme := by
  exact is_affine_open_coproduct T.scheme D.opens h

private theorem subsingleton_spec_field2 (k : Type u) [Field k] :
    Subsingleton ↥(Spec (CommRingCat.of k)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum k))

theorem quasi_compact_cover_structure_map (D : CoordinateCoverData T)
    (h : ∀ i : D.idx, IsAffineOpen (D.opens i)) :
    QuasiCompact (D.coverProjection ≫ T.structureMap2) := by
  have hAffineLayout : IsAffine D.coverScheme := is_affine_cover_of_affine_opens D h
  have hcs : CompactSpace ↥D.coverScheme := inferInstance
  have hsub : Subsingleton ↥(Spec (CommRingCat.of T.base)) := subsingleton_spec_field2 T.base
  exact AlgebraicGeometry.quasi_compact_of_compact_subsingleton
    (D.coverProjection ≫ T.structureMap2)

theorem smooth_cartier_of_coordinate_charts (D : CoordinateCoverData T)
    (h : ∀ i : D.idx, ∃ (n : ℕ) (c : EtaleCoordinateChart T.structureMap2 (D.opens i) n),
      D.ideals3 i = ⊤ ∨ ∃ j : Fin n, D.ideals3 i = c.coordinateIdeal {j}) :
    IsSmoothEffectiveCartierDivisor (D.coverProjection ≫ T.structureMap2) D.coverCoordinateIdeal := by
  refine SchemeGeometry.smooth_cartier_of_local_coordinate D.coverCoordinateIdeal ?_
  intro x
  obtain ⟨i, hi⟩ := D.exists_component_open_mem x
  obtain ⟨n, c, hc⟩ := h i
  refine ⟨D.componentOpen i, hi, n, D.componentChart i c, ?_⟩
  rcases hc with htop | ⟨j, hj⟩
  · left
    rw [restrict_cover_coordinate_ideal D i, htop]
    simp
  · right
    refine ⟨j, ?_⟩
    rw [restrict_cover_coordinate_ideal D i, hj]
    exact (component_chart_coordinate_ideal D i c {j}).symm

theorem smooth_cartier_of_coordinate_dichotomy (D : CoordinateCoverData T)
    (halt : ∀ i : D.idx, D.ideals3 i = ⊤ ∨
      ∃ (n : ℕ) (c : EtaleCoordinateChart T.structureMap2 (D.opens i) n) (j : Fin n),
        D.ideals3 i = c.coordinateIdeal {j})
    (hChartExists4 : ∀ i : D.idx, ∃ n : ℕ, Nonempty (EtaleCoordinateChart T.structureMap2 (D.opens i) n)) :
    IsSmoothEffectiveCartierDivisor (D.coverProjection ≫ T.structureMap2) D.coverCoordinateIdeal := by
  refine smooth_cartier_of_coordinate_charts D ?_
  intro i
  rcases halt i with htop | ⟨n, c, j, hj⟩
  · obtain ⟨m, ⟨c⟩⟩ := hChartExists4 i
    exact ⟨m, c, Or.inl htop⟩
  · exact ⟨n, c, Or.inr ⟨j, hj⟩⟩

private theorem open_immersion_base_injective {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : Function.Injective ⇑f.base := H.base_open.injective

private theorem open_immersion_base_is_open_map {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : IsOpenMap ⇑f.base := H.base_open.isOpenMap

private theorem open_immersion_base_range_is_open {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : IsOpen (Set.range ⇑f.base) := H.base_open.isOpen_range

private theorem closure_image_inter_range_subset {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hinj : Function.Injective f) (hopen : IsOpenMap f)
    {A : Set α} (hA : IsClosed A) : closure (f '' A) ∩ Set.range f ⊆ f '' A := by
  rintro x ⟨hxc, y, rfl⟩
  by_contra hx
  have hyA : y ∈ Aᶜ := fun hy => hx ⟨y, hy, rfl⟩
  obtain ⟨w, ⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩ :=
    mem_closure_iff.mp hxc (f '' Aᶜ) (hopen _ hA.isOpen_compl) ⟨y, hyA, rfl⟩
  have hab : a = b := hinj (hfa.trans hfb.symm)
  rw [hab] at ha
  exact ha hb

private theorem image_subset_of_closure_image_subset {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hinj : Function.Injective f) (hopen : IsOpenMap f)
    {A B : Set α} (hB : IsClosed B) (h : closure (f '' A) ⊆ closure (f '' B)) :
    f '' A ⊆ f '' B := by
  rintro p ⟨a, ha, rfl⟩
  exact closure_image_inter_range_subset hinj hopen hB ⟨h (subset_closure ⟨a, ha, rfl⟩), a, rfl⟩

private theorem eq_of_image_closure_eq_on_clopen_piece {Y X P : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [TopologicalSpace P] {g : Y → X} {φ : P → Y} {ψ : P → X}
    (hcomp : ∀ x, g (φ x) = ψ x) (hRangeClosed : IsClosed (Set.range φ))
    (hRangeOpen : IsOpen (Set.range φ)) (hDiffContinuous : Continuous φ)
    (hPsiInjective : Function.Injective ψ) (hPhiInjective : IsOpenMap ψ)
    {Z Z' : Set Y} (hDataZ : IsClosed Z) (hZ' : IsClosed Z') (hirr : IsIrreducible Z')
    {z : Y} (hzMemZPrime : z ∈ Z') (hzRange2 : z ∈ Set.range φ)
    (hsub : Z ⊆ Z') (heq : closure (g '' Z) = closure (g '' Z')) : Z = Z' := by
  have hZPrimeRange : Z' ⊆ Set.range φ := by
    by_contra hcon
    obtain ⟨w, hwMemZPrime, hwP⟩ := Set.not_subset.mp hcon
    obtain ⟨q, -, hqRange, hqCompl⟩ := hirr.isPreirreducible (Set.range φ) (Set.range φ)ᶜ hRangeOpen
      hRangeClosed.isOpen_compl ⟨z, hzMemZPrime, hzRange2⟩ ⟨w, hwMemZPrime, hwP⟩
    exact hqCompl hqRange
  have hZRange : Z ⊆ Set.range φ := hsub.trans hZPrimeRange
  have hImagePreimageZ : φ '' (φ ⁻¹' Z) = Z := Set.image_preimage_eq_of_subset hZRange
  have hImagePreimageZPrime : φ '' (φ ⁻¹' Z') = Z' := Set.image_preimage_eq_of_subset hZPrimeRange
  have hImageComp : ∀ S : Set P, g '' (φ '' S) = ψ '' S := by
    intro S
    rw [← Set.image_comp]
    exact Set.image_congr fun a _ => hcomp a
  have h1 : closure (ψ '' (φ ⁻¹' Z)) = closure (ψ '' (φ ⁻¹' Z')) := by
    rw [← hImageComp (φ ⁻¹' Z), ← hImageComp (φ ⁻¹' Z'), hImagePreimageZ, hImagePreimageZPrime]
    exact heq
  have hImageEq : ψ '' (φ ⁻¹' Z) = ψ '' (φ ⁻¹' Z') :=
    Set.Subset.antisymm
      (image_subset_of_closure_image_subset hPsiInjective hPhiInjective (hZ'.preimage hDiffContinuous) h1.le)
      (image_subset_of_closure_image_subset hPsiInjective hPhiInjective (hDataZ.preimage hDiffContinuous) h1.ge)
  have hPreimageEq : φ ⁻¹' Z = φ ⁻¹' Z' := Set.image_injective.mpr hPsiInjective hImageEq
  rw [← hImagePreimageZ, ← hImagePreimageZPrime, hPreimageEq]

private theorem krull_dim_to_nat_mono_of_lt_top {a b : WithBot ℕ∞} (hab : a ≤ b) (hb : b < ⊤) :
    krullDimToNat a ≤ krullDimToNat b := by
  rcases eq_or_ne a ⊥ with ha | ha
  · rw [ha, krullDimToNat_bot]
    exact Nat.zero_le _
  · obtain ⟨n, rfl⟩ := WithBot.ne_bot_iff_exists.mp ha
    have hbNeBot : b ≠ ⊥ := by
      intro haEq
      rw [haEq, le_bot_iff] at hab
      exact ha hab
    obtain ⟨m, rfl⟩ := WithBot.ne_bot_iff_exists.mp hbNeBot
    have hmn : n ≤ m := WithBot.coe_le_coe.mp hab
    have hmNeTop : m ≠ ⊤ := by
      intro hm
      rw [hm] at hb
      simp at hb
    rw [krullDimToNat_coe, krullDimToNat_coe]
    exact Nat.add_le_add_right (ENat.toNat_le_toNat hmn hmNeTop) 1

theorem cover_dim_le_of_krull_dim_lt_top (D : CoordinateCoverData T) (h : topologicalKrullDim ↥T.scheme < ⊤) :
    schemeDimNat D.coverScheme ≤ schemeDimNat T.scheme := by
  have hDimLe : topologicalKrullDim ↥D.coverScheme ≤ topologicalKrullDim ↥T.scheme := by
    show Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥D.coverScheme) ≤
      Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥T.scheme)
    refine Order.krullDim_le_of_strictMono
      (fun Z => ⟨closure (⇑D.coverProjection.base '' (Z : Set ↥D.coverScheme)),
        IsIrreducible.closure
          (Z.2.image ⇑D.coverProjection.base
            (TopCat.Hom.hom D.coverProjection.base).continuous.continuousOn),
        isClosed_closure⟩) ?_
    intro Z Z' hlt
    have hsub : (Z : Set ↥D.coverScheme) ⊆ (Z' : Set ↥D.coverScheme) := SetLike.coe_subset_coe.mpr hlt.le
    have hImageSubset : ⇑D.coverProjection.base '' (Z : Set ↥D.coverScheme) ⊆
        ⇑D.coverProjection.base '' (Z' : Set ↥D.coverScheme) := by
      rintro p ⟨a, ha, rfl⟩
      exact ⟨a, hsub ha, rfl⟩
    refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp (closure_mono hImageSubset)) (fun hEqClosure => ?_)
    have hClosureImage : closure (⇑D.coverProjection.base '' (Z : Set ↥D.coverScheme))
        = closure (⇑D.coverProjection.base '' (Z' : Set ↥D.coverScheme)) :=
      congrArg (fun W : TopologicalSpace.IrreducibleCloseds ↥T.scheme =>
        (W : Set ↥T.scheme)) hEqClosure
    have hZPrimeIrreducible : IsIrreducible (Z' : Set ↥D.coverScheme) := Z'.2
    obtain ⟨z, hzMemZPrime⟩ := hZPrimeIrreducible.nonempty
    obtain ⟨i, y, hy⟩ := D.exists_component_preimage z
    have hclosed : IsClosed (Set.range ⇑(D.componentInclusion i).base) :=
      SchemeGeometry.is_closed_range_sigma_injection ..
    have hcomp : ∀ x : ↥(D.chartScheme i),
        ⇑D.coverProjection.base (⇑(D.componentInclusion i).base x) = ⇑(D.opens i).ι.base x := fun x =>
      congrArg (fun f : D.chartScheme i ⟶ T.scheme => ⇑f.base x) (component_inclusion_comp_projection D i)
    have hZEq : (Z : Set ↥D.coverScheme) = (Z' : Set ↥D.coverScheme) :=
      eq_of_image_closure_eq_on_clopen_piece (g := ⇑D.coverProjection.base) (φ := ⇑(D.componentInclusion i).base)
        (ψ := ⇑(D.opens i).ι.base) hcomp hclosed
        (open_immersion_base_range_is_open (D.componentInclusion i))
        (TopCat.Hom.hom (D.componentInclusion i).base).continuous
        (open_immersion_base_injective (D.opens i).ι)
        (open_immersion_base_is_open_map (D.opens i).ι)
        Z.3 Z'.3 hZPrimeIrreducible hzMemZPrime ⟨y, hy⟩ hsub hClosureImage
    exact hlt.ne (SetLike.coe_injective hZEq)
  rw [schemeDimNat_eq, schemeDimNat_eq]
  exact krull_dim_to_nat_mono_of_lt_top hDimLe h

end CoordinateCoverData

end CoordinateCoverResolution

end SchemeGeometry

end
