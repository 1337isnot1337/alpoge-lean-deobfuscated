/- Reading edition
Shows the Rees algebra of an ideal in a Noetherian ring is finitely generated over its
degree zero part, so the Proj structure map to Spec is proper, universally closed,
quasi-compact and of finite type.
-/

import Mathlib
import R.AdditionalResults.R.ReesBlowupAffineCharts
import R.AdditionalResults.R.ReesAlgebraGradingAndGenerators

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

universe u

variable {R : Type u} [CommRing R]

private theorem algebra_map_degree_zero_eq_coe (I : Ideal R) (x : ↥(reesComponent I 0)) :
    algebraMap ↥(reesComponent I 0) ↥(reesAlgebra I) x = (x : ↥(reesAlgebra I)) := rfl

private theorem algebra_map_eq_via_degree_zero (I : Ideal R) (r : R) :
    algebraMap R ↥(reesAlgebra I) r =
      algebraMap ↥(reesComponent I 0) ↥(reesAlgebra I) (reesDegreeZeroEquiv I r) := by
  apply Subtype.ext
  rw [algebra_map_degree_zero_eq_coe, coe_rees_degree_zero_equiv]
  rfl

private noncomputable def adjoinOverDegreeZero (I : Ideal R) (s : Set ↥(reesAlgebra I)) :
    Subalgebra R ↥(reesAlgebra I) where
  toSubsemiring := (Algebra.adjoin ↥(reesComponent I 0) s).toSubsemiring
  algebraMap_mem' := fun r => by
    rw [algebra_map_eq_via_degree_zero]
    exact Subalgebra.algebraMap_mem (Algebra.adjoin ↥(reesComponent I 0) s) _

private theorem mem_adjoin_degree_zero_of_mem (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (x : ↥(reesAlgebra I)) (hx : x ∈ adjoinOverDegreeZero I s) :
    x ∈ Algebra.adjoin ↥(reesComponent I 0) s := hx

private theorem mem_of_mem_adjoin_degree_zero (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (x : ↥(reesAlgebra I)) (hx : x ∈ Algebra.adjoin ↥(reesComponent I 0) s) :
    x ∈ adjoinOverDegreeZero I s := hx

private theorem adjoin_le_adjoin_degree_zero (I : Ideal R) (s : Set ↥(reesAlgebra I)) :
    Algebra.adjoin R s ≤ adjoinOverDegreeZero I s := by
  refine Algebra.adjoin_le ?_
  intro y hy
  rw [SetLike.mem_coe]
  exact mem_of_mem_adjoin_degree_zero I s y (Algebra.subset_adjoin hy)

private theorem adjoin_degree_zero_eq_top (I : Ideal R) (s : Set ↥(reesAlgebra I))
    (hs : Algebra.adjoin R s = ⊤) : Algebra.adjoin ↥(reesComponent I 0) s = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Algebra.adjoin R s := by
    rw [hs]
    exact Algebra.mem_top
  exact mem_adjoin_degree_zero_of_mem I s x (adjoin_le_adjoin_degree_zero I s hx)

theorem rees_finite_type_over_degree_zero (I : Ideal R) [IsNoetherianRing R] :
    Algebra.FiniteType ↥(reesComponent I 0) ↥(reesAlgebra I) := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType R ↥(reesAlgebra I)).out
  exact ⟨⟨s, adjoin_degree_zero_eq_top I (↑s : Set ↥(reesAlgebra I)) hs⟩⟩

instance instFiniteTypeReesDegreeZero (I : Ideal R) [IsNoetherianRing R] :
    Algebra.FiniteType ↥(reesComponent I 0) ↥(reesAlgebra I) :=
  rees_finite_type_over_degree_zero I

private theorem is_proper_comp_iso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : AlgebraicGeometry.IsProper f) (hg : IsIso g) :
    AlgebraicGeometry.IsProper (f ≫ g) := by
  have := hf
  have := hg
  infer_instance

theorem rees_structure_map_proper (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.IsProper (ReesBlowup.structureMap3 I) := by
  have hft : Algebra.FiniteType ↥(reesComponent I 0) ↥(reesAlgebra I) :=
    rees_finite_type_over_degree_zero I
  have h1 : AlgebraicGeometry.IsProper (AlgebraicGeometry.Proj.toSpecZero (reesComponent I)) :=
    inferInstance
  rw [ReesBlowup.structure_map_def]
  exact is_proper_comp_iso _ _ h1 (isIso_SpecMap_iff.mpr (reesDegreeZeroEquiv I).bijective)

instance instIsProperReesStructureMap (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.IsProper (ReesBlowup.structureMap3 I) :=
  rees_structure_map_proper I

theorem rees_structure_map_locally_finite_type (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.LocallyOfFiniteType (ReesBlowup.structureMap3 I) := by
  have := rees_structure_map_proper I
  infer_instance

instance instLocallyFiniteTypeReesStructureMap (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.LocallyOfFiniteType (ReesBlowup.structureMap3 I) :=
  rees_structure_map_locally_finite_type I

theorem rees_structure_map_universally_closed (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.UniversallyClosed (ReesBlowup.structureMap3 I) := by
  have := rees_structure_map_proper I
  infer_instance

instance instUniversallyClosedReesStructureMap (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.UniversallyClosed (ReesBlowup.structureMap3 I) :=
  rees_structure_map_universally_closed I

theorem rees_structure_map_quasi_compact (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.QuasiCompact (ReesBlowup.structureMap3 I) := by
  have := rees_structure_map_proper I
  infer_instance

instance instQuasiCompactReesStructureMap (I : Ideal R) [IsNoetherianRing R] :
    AlgebraicGeometry.QuasiCompact (ReesBlowup.structureMap3 I) :=
  rees_structure_map_quasi_compact I

end SchemeGeometry
