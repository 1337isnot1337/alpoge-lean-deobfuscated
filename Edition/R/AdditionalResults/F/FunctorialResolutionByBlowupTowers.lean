/- Reading edition
Defines blowups by their universal property and formulates resolution of singularities
with normal crossings and compatibility under smooth morphisms and field extensions.
-/

import Mathlib

section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def isEffectiveCartierIdeal {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
    x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}

def isBlowup {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) : Prop :=
  isEffectiveCartierIdeal (I.comap π) ∧
    ∀ (W : Scheme.{u}) (g : W ⟶ X), isEffectiveCartierIdeal (I.comap g) →
      ∃! h : W ⟶ X', h ≫ π = g

structure BlowupSequence2 (X : Scheme.{u}) : Type (u + 1) where
  length : ℕ
  expTower : ℕᵒᵖ ⥤ Scheme.{u}
  isoZero : expTower.obj (op 0) ≅ X
  center : ∀ i : ℕ, (expTower.obj (op i)).IdealSheafData
  stepSpec : ∀ i : ℕ, i < length →
    isBlowup (expTower.map (homOfLE (Nat.le_succ i)).op) (center i)

namespace BlowupSequence2

variable {X : Scheme.{u}}

abbrev modelOver (s : BlowupSequence2 X) (i : ℕ) : Scheme.{u} := s.expTower.obj (op i)

def dropUnit (s : BlowupSequence2 X) {i i' : ℕ} (h : i ≤ i') : s.modelOver i' ⟶ s.modelOver i :=
  s.expTower.map (homOfLE h).op

def stepMap2 (s : BlowupSequence2 X) (i : ℕ) : s.modelOver (i + 1) ⟶ s.modelOver i :=
  s.dropUnit (Nat.le_succ i)

def structureMap2 (s : BlowupSequence2 X) (i : ℕ) : s.modelOver i ⟶ X :=
  s.dropUnit (Nat.zero_le i) ≫ s.isoZero.hom

abbrev top (s : BlowupSequence2 X) : Scheme.{u} := s.modelOver s.length

def finalMap (s : BlowupSequence2 X) : s.top ⟶ X := s.structureMap2 s.length

theorem transition_comp_structure_map (s : BlowupSequence2 X) {i i' : ℕ} (h : i ≤ i') :
    s.dropUnit h ≫ s.structureMap2 i = s.structureMap2 i' :=
  Eq.trans (Category.assoc (s.dropUnit h) (s.dropUnit (Nat.zero_le i)) s.isoZero.hom).symm
    (congrArg (fun g => g ≫ s.isoZero.hom)
      (show s.dropUnit h ≫ s.dropUnit (Nat.zero_le i) = s.dropUnit (Nat.zero_le i') from
        (s.expTower.map_comp (homOfLE h).op (homOfLE (Nat.zero_le i)).op).symm))

def pullbackTransition (s : BlowupSequence2 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ} (h : i ≤ i') :
    pullback φ (s.structureMap2 i') ⟶ pullback φ (s.structureMap2 i) :=
  pullback.map φ (s.structureMap2 i') φ (s.structureMap2 i) (𝟙 X') (s.dropUnit h) (𝟙 X)
    ((Category.comp_id φ).trans (Category.id_comp φ).symm)
    ((Category.comp_id (s.structureMap2 i')).trans (s.transition_comp_structure_map h).symm)

def centersSupportedOver (s : BlowupSequence2 X) (S : Set X) : Prop :=
  ∀ i : ℕ, i < s.length → ∀ x ∈ (s.center i).support, (s.structureMap2 i).base x ∈ S

end BlowupSequence2

def nonSmoothLocus {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    TopologicalSpace.Closeds X :=
  ⟨(f.smoothLocus : Set X)ᶜ, isClosed_compl_iff.mpr f.smoothLocus.isOpen⟩

def preimageVanishingIdeal {X X' : Scheme.{u}} (f : X' ⟶ X) (S : TopologicalSpace.Closeds X) :
    X'.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨f.base ⁻¹' (S : Set X), IsClosed.preimage f.base.hom.continuous S.2⟩

def isRegularSystemOfParameters (R : Type v) [CommRing R] [IsLocalRing R] (n : ℕ)
    (x : Fin n → R) : Prop :=
  Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R

def hasSimpleNormalCrossings {Y : Scheme.{u}} (D : Y.IdealSheafData) : Prop :=
  ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J : Finset (Fin n)),
      isRegularSystemOfParameters (Y.presheaf.stalk y) n
          (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        D.ideal U = Ideal.span {∏ i ∈ J, f i}

def isPullbackAfterOmittingEmptyCenters {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : BlowupSequence2 X') (s : BlowupSequence2 X) :
    Prop :=
  ∃ (r : ℕ → ℕ)
    (e : ∀ i, i ≤ s'.length →
      @CategoryTheory.Iso Scheme.{u} _ (s'.modelOver i) (pullback φ (s.structureMap2 (r i)))),
    (∀ i, i < s'.length → r i < s.length) ∧
    (∀ i j, j ≤ s'.length → i < j → r i < r j) ∧
    r s'.length = s.length ∧
    (∀ i, i < s.length →
      ((∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.structureMap2 i))).support) ↔
        ∃ j, j < s'.length ∧ r j = i)) ∧
    (∀ i, ∀ hi : i ≤ s'.length,
      (e i hi).hom ≫ pullback.fst φ (s.structureMap2 (r i)) = s'.structureMap2 i) ∧
    (∀ i, ∀ hi : i < s'.length, ∀ hr : r i ≤ r (i + 1),
      s'.stepMap2 i ≫ (e i hi.le).hom = (e (i + 1) hi).hom ≫ s.pullbackTransition φ hr) ∧
    (∀ i, ∀ hi : i < s'.length,
      s'.center i
        = (s.center (r i)).comap ((e i hi.le).hom ≫ pullback.snd φ (s.structureMap2 (r i))))

abbrev fieldExtensionMap (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

abbrev baseChange2 {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : Scheme.{u} :=
  pullback p (fieldExtensionMap k K)

abbrev baseChangeProjection {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : baseChange2 p K ⟶ X :=
  pullback.fst p (fieldExtensionMap k K)

abbrev baseChangeStructureMap {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (K : Type u) [Field K] [Algebra k K] :
    baseChange2 p K ⟶ Spec (CommRingCat.of K) :=
  pullback.snd p (fieldExtensionMap k K)

abbrev ResolutionRule : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    BlowupSequence2 X

def isStrongResolution (R : ResolutionRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    AlgebraicGeometry.Smooth ((R k X f).finalMap ≫ f) ∧
    AlgebraicGeometry.IsProper (R k X f).finalMap ∧
    CategoryTheory.IsIso
      (AlgebraicGeometry.morphismRestrict (R k X f).finalMap f.smoothLocus) ∧
    Dense ((R k X f).finalMap.base ⁻¹' (f.smoothLocus : Set X)) ∧
    (R k X f).centersSupportedOver ((nonSmoothLocus f : TopologicalSpace.Closeds X) : Set X) ∧
    hasSimpleNormalCrossings (preimageVanishingIdeal (R k X f).finalMap (nonSmoothLocus f))

def isSmoothFunctorial (R : ResolutionRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r φ],
    φ ≫ f = f' → isPullbackAfterOmittingEmptyCenters φ (R k X' f') (R k X f)

def isFieldExtensionCompatible (R : ResolutionRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X]
    (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (baseChange2 f K)],
    isPullbackAfterOmittingEmptyCenters (baseChangeProjection f K)
      (R K (baseChange2 f K) (baseChangeStructureMap f K)) (R k X f)

def existsFunctorialResolution : Prop :=
  ∃ R : ResolutionRule.{u},
    isStrongResolution R ∧ isSmoothFunctorial R ∧ isFieldExtensionCompatible R

def existsWeakResolution : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X),
      AlgebraicGeometry.Smooth (π ≫ f) ∧
      AlgebraicGeometry.IsProper π ∧
      CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict π f.smoothLocus) ∧
      Dense (π.base ⁻¹' (f.smoothLocus : Set X))

end SchemeGeometry

end

end
