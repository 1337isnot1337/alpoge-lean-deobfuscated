/- Reading edition
Studies the fibre product of two étale Jacobian charts over an open set, proving its
projections are étale, coordinates agree, and induced stalk maps send an ideal to the same
image.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

abbrev affineCoord (k : Type u) [Field k] (m : ℕ) (j : Fin m) :=
  AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))

section Coord

variable {X : Scheme.{u}} {k : Type u} [Field k] {q : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

@[reducible] def EtaleCoordinateChart.chartCoord2 (c : EtaleCoordinateChart q U m) (j : Fin m) :
    U.toScheme.presheaf.obj (op ⊤) :=
  c.map.appTop.hom (affineCoord k m j)

end Coord

def toOpenPoint {P : Scheme.{u}} (V : P.Opens) (p : ↥P) (hp : p ∈ V) : ↥(V.toScheme) :=
  ⟨p, hp⟩

def residueSpecPoint {X : Scheme.{u}} (x : ↥X) : ↥(Spec (X.residueField x)) :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (X.residueField x))

section Pair

variable {P : Scheme.{u}} {k : Type u} [Field k] {q : P ⟶ Spec (CommRingCat.of k)}
  {V : P.Opens} {n : ℕ}

abbrev chartOverlap (c₁ c₂ : EtaleCoordinateChart q V n) : Scheme.{u} := pullback c₁.map c₂.map

abbrev overlapFst (c₁ c₂ : EtaleCoordinateChart q V n) : chartOverlap c₁ c₂ ⟶ P :=
  pullback.fst c₁.map c₂.map ≫ V.ι

abbrev overlapSnd (c₁ c₂ : EtaleCoordinateChart q V n) : chartOverlap c₁ c₂ ⟶ P :=
  pullback.snd c₁.map c₂.map ≫ V.ι

theorem etale_pullback_fst (c₁ c₂ : EtaleCoordinateChart q V n) :
    AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) := by
  have : AlgebraicGeometry.Etale c₂.map := c₂.etale2
  infer_instance

instance instEtalePullbackFst (c₁ c₂ : EtaleCoordinateChart q V n) :
    AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) :=
  etale_pullback_fst c₁ c₂

theorem etale_pullback_snd (c₁ c₂ : EtaleCoordinateChart q V n) :
    AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) := by
  have h1 : AlgebraicGeometry.Etale c₁.map := c₁.etale2
  have h2 : AlgebraicGeometry.Etale c₂.map := c₂.etale2
  exact inferInstance

instance instEtalePullbackSnd (c₁ c₂ : EtaleCoordinateChart q V n) :
    AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) :=
  etale_pullback_snd c₁ c₂

private theorem etale_comp3 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : AlgebraicGeometry.Etale f) (hg : AlgebraicGeometry.Etale g) :
    AlgebraicGeometry.Etale (f ≫ g) := by
  have := hf
  have := hg
  infer_instance

theorem etale_overlap_fst (c₁ c₂ : EtaleCoordinateChart q V n) :
    AlgebraicGeometry.Etale (overlapFst c₁ c₂) := by
  have h₁ : AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) :=
    etale_pullback_fst c₁ c₂
  have h₂ : AlgebraicGeometry.Etale V.ι := inferInstance
  show AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map ≫ V.ι)
  exact etale_comp3 _ _ h₁ h₂

instance instEtaleOverlapFst (c₁ c₂ : EtaleCoordinateChart q V n) :
    AlgebraicGeometry.Etale (overlapFst c₁ c₂) :=
  etale_overlap_fst c₁ c₂

theorem etale_overlap_snd (c₁ c₂ : EtaleCoordinateChart q V n) :
    AlgebraicGeometry.Etale (overlapSnd c₁ c₂) := by
  have h₁ : AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) :=
    etale_pullback_snd c₁ c₂
  have h₂ : AlgebraicGeometry.Etale V.ι := inferInstance
  show AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map ≫ V.ι)
  exact etale_comp3 _ _ h₁ h₂

instance instEtaleOverlapSnd (c₁ c₂ : EtaleCoordinateChart q V n) :
    AlgebraicGeometry.Etale (overlapSnd c₁ c₂) :=
  etale_overlap_snd c₁ c₂

theorem overlap_pullback_condition (c₁ c₂ : EtaleCoordinateChart q V n) :
    pullback.fst c₁.map c₂.map ≫ c₁.map = pullback.snd c₁.map c₂.map ≫ c₂.map :=
  pullback.condition

private theorem comp_app_top_hom_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : C.presheaf.obj (op ⊤)) :
    (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := rfl

theorem overlap_coords_agree (c₁ c₂ : EtaleCoordinateChart q V n) (j : Fin n) :
    (pullback.fst c₁.map c₂.map).appTop.hom (c₁.chartCoord2 j) =
      (pullback.snd c₁.map c₂.map).appTop.hom (c₂.chartCoord2 j) := by
  have h : (pullback.fst c₁.map c₂.map ≫ c₁.map).appTop.hom (affineCoord k n j)
      = (pullback.snd c₁.map c₂.map ≫ c₂.map).appTop.hom (affineCoord k n j) := by
    rw [pullback.condition]
  rw [comp_app_top_hom_apply, comp_app_top_hom_apply] at h
  exact h

theorem overlap_proj_compatible (c₁ c₂ : EtaleCoordinateChart q V n) :
    overlapFst c₁ c₂ ≫ q = overlapSnd c₁ c₂ ≫ q := by
  have h : (pullback.fst c₁.map c₂.map ≫ c₁.map) ≫ affineSpaceProjection2 k n
      = (pullback.snd c₁.map c₂.map ≫ c₂.map) ≫ affineSpaceProjection2 k n := by
    rw [pullback.condition]
  rw [Category.assoc, Category.assoc] at h
  rw [c₁.map_comp2, c₂.map_comp2] at h
  simpa only [Category.assoc] using h

theorem coordinate_ideal_comap_eq (c₁ c₂ : EtaleCoordinateChart q V n) (S : Finset (Fin n)) :
    (c₁.coordinateIdeal S).comap (pullback.fst c₁.map c₂.map) =
      (c₂.coordinateIdeal S).comap (pullback.snd c₁.map c₂.map) := by
  rw [c₁.coordinate_ideal_eq_comap S, c₂.coordinate_ideal_eq_comap S, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, pullback.condition]

abbrev ChartsAgreeAtResidue (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V) : Prop :=
  V.toScheme.fromSpecResidueField (toOpenPoint V p hp) ≫ c₁.map =
    V.toScheme.fromSpecResidueField (toOpenPoint V p hp) ≫ c₂.map

def residueToOverlap (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAtResidue c₁ c₂ p hp) :
    Spec (V.toScheme.residueField (toOpenPoint V p hp)) ⟶ chartOverlap c₁ c₂ :=
  pullback.lift (V.toScheme.fromSpecResidueField (toOpenPoint V p hp))
    (V.toScheme.fromSpecResidueField (toOpenPoint V p hp)) h

@[simp] theorem residue_to_overlap_fst (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAtResidue c₁ c₂ p hp) :
    residueToOverlap c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map =
      V.toScheme.fromSpecResidueField (toOpenPoint V p hp) :=
  pullback.lift_fst _ _ _

@[simp] theorem residue_to_overlap_snd (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAtResidue c₁ c₂ p hp) :
    residueToOverlap c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map =
      V.toScheme.fromSpecResidueField (toOpenPoint V p hp) :=
  pullback.lift_snd _ _ _

@[simp] theorem residue_to_overlap_fst_comp {W : Scheme.{u}} (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P)
    (hp : p ∈ V) (h : ChartsAgreeAtResidue c₁ c₂ p hp) (g : V.toScheme ⟶ W) :
    residueToOverlap c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map ≫ g =
      V.toScheme.fromSpecResidueField (toOpenPoint V p hp) ≫ g := by
  rw [← Category.assoc, residue_to_overlap_fst]

@[simp] theorem residue_to_overlap_snd_comp {W : Scheme.{u}} (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P)
    (hp : p ∈ V) (h : ChartsAgreeAtResidue c₁ c₂ p hp) (g : V.toScheme ⟶ W) :
    residueToOverlap c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map ≫ g =
      V.toScheme.fromSpecResidueField (toOpenPoint V p hp) ≫ g := by
  rw [← Category.assoc, residue_to_overlap_snd]

def overlapPointOver (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAtResidue c₁ c₂ p hp) : ↥(chartOverlap c₁ c₂) :=
  (residueToOverlap c₁ c₂ p hp h).base (residueSpecPoint (toOpenPoint V p hp))

theorem overlap_fst_point_eq (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAtResidue c₁ c₂ p hp) :
    (overlapFst c₁ c₂).base (overlapPointOver c₁ c₂ p hp h) = p := by
  have hResidueBase : (V.toScheme.fromSpecResidueField (toOpenPoint V p hp)).base
      (residueSpecPoint (toOpenPoint V p hp)) = toOpenPoint V p hp := by
    simp
  have e : (residueToOverlap c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map).base
      (residueSpecPoint (toOpenPoint V p hp)) = toOpenPoint V p hp := by
    rw [residue_to_overlap_fst]
    exact hResidueBase
  have key : (pullback.fst c₁.map c₂.map).base (overlapPointOver c₁ c₂ p hp h)
      = toOpenPoint V p hp := e
  have hImageEq : V.ι.base ((pullback.fst c₁.map c₂.map).base (overlapPointOver c₁ c₂ p hp h))
      = V.ι.base (toOpenPoint V p hp) := by rw [key]
  exact hImageEq

private theorem comp_base_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : ↥A) : (f ≫ g).base x = g.base (f.base x) := rfl

theorem overlap_snd_point_eq (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAtResidue c₁ c₂ p hp) :
    (overlapSnd c₁ c₂).base (overlapPointOver c₁ c₂ p hp h) = p := by
  have key := residue_to_overlap_snd_comp c₁ c₂ p hp h V.ι
  have e1 : (V.toScheme.fromSpecResidueField (toOpenPoint V p hp)).base
      (residueSpecPoint (toOpenPoint V p hp)) = toOpenPoint V p hp := by
    simp
  have e2 : V.ι.base (toOpenPoint V p hp) = p := rfl
  have hA := comp_base_apply (residueToOverlap c₁ c₂ p hp h)
      (pullback.snd c₁.map c₂.map ≫ V.ι) (residueSpecPoint (toOpenPoint V p hp))
  have hB := comp_base_apply
      (V.toScheme.fromSpecResidueField (toOpenPoint V p hp)) V.ι
      (residueSpecPoint (toOpenPoint V p hp))
  have h3 : (residueToOverlap c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map ≫ V.ι).base
        (residueSpecPoint (toOpenPoint V p hp))
      = (V.toScheme.fromSpecResidueField (toOpenPoint V p hp) ≫ V.ι).base
        (residueSpecPoint (toOpenPoint V p hp)) := by
    rw [key]
  exact hA.symm.trans (h3.trans (hB.trans ((congrArg (fun z => V.ι.base z) e1).trans e2)))

theorem exists_field_point_equalizing (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAtResidue c₁ c₂ p hp) :
    ∃ (K : CommRingCat.{u}), IsField K ∧
      ∃ (f : Spec K ⟶ chartOverlap c₁ c₂) (y : ↥(Spec K)),
        f.base y = overlapPointOver c₁ c₂ p hp h ∧
          f ≫ overlapFst c₁ c₂ = f ≫ overlapSnd c₁ c₂ := by
  refine ⟨V.toScheme.residueField (toOpenPoint V p hp), Field.toIsField _,
    residueToOverlap c₁ c₂ p hp h, residueSpecPoint (toOpenPoint V p hp), rfl, ?_⟩
  show residueToOverlap c₁ c₂ p hp h ≫ (pullback.fst c₁.map c₂.map ≫ V.ι) =
      residueToOverlap c₁ c₂ p hp h ≫ (pullback.snd c₁.map c₂.map ≫ V.ι)
  rw [residue_to_overlap_fst_comp, residue_to_overlap_snd_comp]

private theorem affine_hom_ext_of_coords {K : Type u} [Field K] {m : ℕ} {Z : Scheme.{u}}
    (f g : Z ⟶ affineCoordinateSpace K m)
    (h₁ : f ≫ affineSpaceProjection2 K m = g ≫ affineSpaceProjection2 K m)
    (h₂ : ∀ i : ULift.{u} (Fin m),
      f.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of K)) i) =
        g.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of K)) i)) :
    f = g := by
  apply AffineSpace.hom_ext
  · exact h₁
  · exact h₂

private theorem not_isUnit_of_mem_maximal {R : Type u} [CommRing R] [IsLocalRing R] {a : R}
    (ha : a ∈ IsLocalRing.maximalIdeal R) : ¬ IsUnit a :=
  (IsLocalRing.mem_maximalIdeal a).mp ha

private theorem eq_zero_of_not_isUnit_residue {X : Scheme.{u}} (x : ↥X)
    (t : Γ(Spec (X.residueField x), ⊤)) (ht : ¬ IsUnit t) : t = 0 := by
  have h2 : (Scheme.ΓSpecIso (X.residueField x)).inv.hom
      ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t) = t := by
    have e1 := congrArg CommRingCat.Hom.hom
      (Iso.hom_inv_id (Scheme.ΓSpecIso (X.residueField x)))
    rw [CommRingCat.hom_comp, CommRingCat.hom_id] at e1
    exact DFunLike.congr_fun e1 t
  by_contra hNonzero
  have htNeZero : (Scheme.ΓSpecIso (X.residueField x)).hom.hom t ≠ 0 := by
    intro h0
    apply hNonzero
    rw [← h2, h0]
    exact map_zero _
  have hu : IsUnit ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t) :=
    isUnit_iff_ne_zero.mpr htNeZero
  have hu2 : IsUnit ((Scheme.ΓSpecIso (X.residueField x)).inv.hom
      ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t)) :=
    hu.map (Scheme.ΓSpecIso (X.residueField x)).inv.hom
  rw [h2] at hu2
  exact ht hu2

private theorem from_residue_eq_zero_of_maximal {X : Scheme.{u}} (x : ↥X)
    (hx : x ∈ (⊤ : X.Opens)) (s : Γ(X, ⊤))
    (hs : (X.presheaf.germ ⊤ x hx).hom s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    (X.fromSpecResidueField x).appTop.hom s = 0 := by
  have hxb : x ∉ X.basicOpen s := fun hmem =>
    not_isUnit_of_mem_maximal hs ((X.mem_basicOpen_top s x).1 hmem)
  have hy : (X.fromSpecResidueField x).base (residueSpecPoint x) = x := by simp
  have hNotMemBasic : residueSpecPoint x ∉ (Spec (X.residueField x)).basicOpen
      ((X.fromSpecResidueField x).appTop.hom s) := by
    intro hmem
    have h1 : residueSpecPoint x ∈ (X.fromSpecResidueField x) ⁻¹ᵁ (X.basicOpen s) := by
      rw [Scheme.preimage_basicOpen]
      exact hmem
    have h2 : (X.fromSpecResidueField x).base (residueSpecPoint x) ∈ X.basicOpen s := h1
    rw [hy] at h2
    exact hxb h2
  have hNotUnit : ¬ IsUnit ((X.fromSpecResidueField x).appTop.hom s) := by
    intro hu
    apply hNotMemBasic
    rw [Scheme.mem_basicOpen_top]
    exact hu.map
      ((Spec (X.residueField x)).presheaf.germ ⊤ (residueSpecPoint x) (by trivial)).hom
  exact eq_zero_of_not_isUnit_residue x _ hNotUnit

theorem charts_agree_of_coord_diff_maximal (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P)
    (hp : p ∈ V)
    (h : ∀ j : Fin n,
      (V.toScheme.presheaf.germ ⊤ (toOpenPoint V p hp) (by trivial)).hom
          (c₁.chartCoord2 j - c₂.chartCoord2 j) ∈
        IsLocalRing.maximalIdeal (V.toScheme.presheaf.stalk (toOpenPoint V p hp))) :
    ChartsAgreeAtResidue c₁ c₂ p hp := by
  have hCompEq : (V.toScheme.fromSpecResidueField (toOpenPoint V p hp) ≫ c₁.map) ≫
        affineSpaceProjection2 k n =
      (V.toScheme.fromSpecResidueField (toOpenPoint V p hp) ≫ c₂.map) ≫
        affineSpaceProjection2 k n := by
    rw [Category.assoc, Category.assoc, c₁.map_comp2, c₂.map_comp2]
  refine affine_hom_ext_of_coords _ _ hCompEq ?_
  rintro ⟨j⟩
  have h0 := from_residue_eq_zero_of_maximal (toOpenPoint V p hp) (by trivial)
    (c₁.chartCoord2 j - c₂.chartCoord2 j) (h j)
  rw [map_sub, sub_eq_zero] at h0
  rw [comp_app_top_hom_apply, comp_app_top_hom_apply]
  exact h0

end Pair

theorem map_le_map_of_diff_mem {R S : Type*} [CommRing R] [CommRing S]
    (φ ψ : R →+* S) (J : Ideal R)
    (hsub : ∀ a ∈ J, φ a - ψ a ∈ Ideal.map ψ J) :
    Ideal.map φ J ≤ Ideal.map ψ J := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap]
  have h1 : φ a - ψ a ∈ Ideal.map ψ J := hsub a ha
  have h2 : ψ a ∈ Ideal.map ψ J := Ideal.mem_map_of_mem ψ ha
  have h3 : (φ a - ψ a) + ψ a ∈ Ideal.map ψ J := Ideal.add_mem _ h1 h2
  simpa using h3

theorem map_eq_map_of_diff_mem {R S : Type*} [CommRing R] [CommRing S]
    (φ ψ : R →+* S) (J : Ideal R)
    (h₁ : ∀ a ∈ J, φ a - ψ a ∈ Ideal.map ψ J)
    (h₂ : ∀ a ∈ J, ψ a - φ a ∈ Ideal.map φ J) :
    Ideal.map φ J = Ideal.map ψ J :=
  le_antisymm (map_le_map_of_diff_mem φ ψ J h₁) (map_le_map_of_diff_mem ψ φ J h₂)

section AffineEmbedding

variable {P : Scheme.{u}} {k : Type u} [Field k] {q : P ⟶ Spec (CommRingCat.of k)}
  {V : P.Opens} {n : ℕ}

def stalkMapFst (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAtResidue c₁ c₂ p hp) :
    P.presheaf.stalk p ⟶ (chartOverlap c₁ c₂).presheaf.stalk (overlapPointOver c₁ c₂ p hp h) :=
  eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
      (overlap_fst_point_eq c₁ c₂ p hp h).symm) ≫
    (overlapFst c₁ c₂).stalkMap (overlapPointOver c₁ c₂ p hp h)

def stalkMapSnd (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAtResidue c₁ c₂ p hp) :
    P.presheaf.stalk p ⟶ (chartOverlap c₁ c₂).presheaf.stalk (overlapPointOver c₁ c₂ p hp h) :=
  eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
      (overlap_snd_point_eq c₁ c₂ p hp h).symm) ≫
    (overlapSnd c₁ c₂).stalkMap (overlapPointOver c₁ c₂ p hp h)

theorem stalk_map_fst_def (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAtResidue c₁ c₂ p hp) :
    stalkMapFst c₁ c₂ p hp h =
      eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
          (overlap_fst_point_eq c₁ c₂ p hp h).symm) ≫
        (overlapFst c₁ c₂).stalkMap (overlapPointOver c₁ c₂ p hp h) := rfl

theorem stalk_map_snd_def (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAtResidue c₁ c₂ p hp) :
    stalkMapSnd c₁ c₂ p hp h =
      eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
          (overlap_snd_point_eq c₁ c₂ p hp h).symm) ≫
        (overlapSnd c₁ c₂).stalkMap (overlapPointOver c₁ c₂ p hp h) := rfl

theorem stalk_ideal_map_eq_of_diff (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P) (hp : p ∈ V)
    (h : ChartsAgreeAtResidue c₁ c₂ p hp) (J : Ideal ↥(P.presheaf.stalk p))
    (h₁ : ∀ a ∈ J, (stalkMapFst c₁ c₂ p hp h).hom a
        - (stalkMapSnd c₁ c₂ p hp h).hom a
        ∈ Ideal.map (stalkMapSnd c₁ c₂ p hp h).hom J)
    (h₂ : ∀ a ∈ J, (stalkMapSnd c₁ c₂ p hp h).hom a
        - (stalkMapFst c₁ c₂ p hp h).hom a
        ∈ Ideal.map (stalkMapFst c₁ c₂ p hp h).hom J) :
    Ideal.map (stalkMapFst c₁ c₂ p hp h).hom J
      = Ideal.map (stalkMapSnd c₁ c₂ p hp h).hom J :=
  map_eq_map_of_diff_mem _ _ J h₁ h₂

theorem stalk_ideal_map_eq_of_mem_le (c₁ c₂ : EtaleCoordinateChart q V n) (p : ↥P)
    (hp : p ∈ V) (h : ChartsAgreeAtResidue c₁ c₂ p hp) (J : Ideal ↥(P.presheaf.stalk p))
    (M : Ideal ↥((chartOverlap c₁ c₂).presheaf.stalk (overlapPointOver c₁ c₂ p hp h)))
    (hM : ∀ a : ↥(P.presheaf.stalk p), (stalkMapFst c₁ c₂ p hp h).hom a
        - (stalkMapSnd c₁ c₂ p hp h).hom a ∈ M)
    (hM₁ : M ≤ Ideal.map (stalkMapSnd c₁ c₂ p hp h).hom J)
    (hM₂ : M ≤ Ideal.map (stalkMapFst c₁ c₂ p hp h).hom J) :
    Ideal.map (stalkMapFst c₁ c₂ p hp h).hom J
      = Ideal.map (stalkMapSnd c₁ c₂ p hp h).hom J := by
  refine stalk_ideal_map_eq_of_diff c₁ c₂ p hp h J (fun a _ => hM₁ (hM a))
    (fun a _ => ?_)
  have hneg : -((stalkMapFst c₁ c₂ p hp h).hom a
      - (stalkMapSnd c₁ c₂ p hp h).hom a) ∈ M := Submodule.neg_mem M (hM a)
  rw [neg_sub] at hneg
  exact hM₂ hneg

end AffineEmbedding

end SchemeGeometry
