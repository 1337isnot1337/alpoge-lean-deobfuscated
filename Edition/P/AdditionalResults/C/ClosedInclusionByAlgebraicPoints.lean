/- Reading edition
Proves inclusion of two closed subsets of an abelian variety whenever every algebraic
point lying in the first also lies in the second.
-/

import P.AdditionalResults.C.ClosedLociAndHeightTransferCriteria

namespace AbelianSetting2

namespace ClosedLocusAndInclusionProperties

open CategoryTheory AlgebraicGeometry

variable {K : Ground2} {A : AbelianVariety2 K}

theorem closed_subset_of_algebraic_points {Y Z : Set A.X.left} (hY : IsClosed Y) (hDataZ : IsClosed Z)
    (h : ∀ P : A.RationalPoint2 (algebraMap K Algebraic2), Set.range P.left ⊆ Y → Set.range P.left ⊆ Z) : Y ⊆ Z := by
  intro y hy
  by_contra hyMemZ
  have := A.proper
  have : JacobsonSpace A.X.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) A.X.hom
  obtain ⟨x, ⟨hxAux, hXBound4⟩, hx⟩ := nonempty_inter_closedPoints (Z := Y ∩ Zᶜ) ⟨y, hy, hyMemZ⟩
    (hY.isLocallyClosed.inter hDataZ.isOpen_compl.isLocallyClosed)
  have hfin : IsFinite (A.X.left.fromSpecResidueField x ≫ A.X.hom) := by
    have : IsClosedImmersion (A.X.left.fromSpecResidueField x) :=
      isClosed_singleton_iff_isClosedImmersion.mp hx
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  let ψ := Spec.preimage (A.X.left.fromSpecResidueField x ≫ A.X.hom)
  have hψ : ψ.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, Spec.map_preimage]
    exact hfin
  letI : Algebra K (A.X.left.residueField x) := ψ.hom.toAlgebra
  have : Module.Finite K (A.X.left.residueField x) := hψ
  let φ : A.X.left.residueField x →ₐ[K] Algebraic2 := IsAlgClosed.lift
  let P : A.RationalPoint2 (algebraMap K Algebraic2) :=
    Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ A.X.left.fromSpecResidueField x) (by
      change _ = Spec.map _
      rw [Category.assoc, ← Spec.map_preimage (A.X.left.fromSpecResidueField x ≫ A.X.hom),
        ← Spec.map_comp]
      congr 1
      ext a
      exact φ.commutes a)
  have hP : Set.range P.left ⊆ {x} := by
    rintro _ ⟨p, rfl⟩
    rw [← A.X.left.range_fromSpecResidueField x]
    exact ⟨_, rfl⟩
  obtain ⟨_, ⟨p, rfl⟩⟩ : (Set.range P.left).Nonempty := ⟨_, IsLocalRing.closedPoint Algebraic2, rfl⟩
  have hpx : P.left p = x := hP ⟨p, rfl⟩
  exact hXBound4 (hpx ▸ h P (hP.trans (Set.singleton_subset_iff.mpr hxAux)) ⟨p, rfl⟩)

end ClosedLocusAndInclusionProperties

end AbelianSetting2
