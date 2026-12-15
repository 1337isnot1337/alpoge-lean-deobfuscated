/- Reading edition
Shows isomorphic abelian varieties have isomorphic underlying group objects and deduces
that good reduction at a place transfers along such isomorphisms by composing the model
isomorphism.
-/

import P.Periods.G.GoodReductionAndThetaIntegrality
import P.AdditionalResults.R.ReducedSchemeMorphismGluing

namespace PeriodLatticeRealization

open AbelianVarietyGalois CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

theorem Isomorphic2.nonempty_grp_iso {K : ComplexSubfield} {A B : AbelianVariety3 K} (h : Isomorphic2 A B) :
    Nonempty (Grp.mk A.X ≅ Grp.mk B.X) := by
  obtain ⟨f, φ, h⟩ := h
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    Torsion5.ext4 (S := Set.univ) (Set.image_univ ▸ Torsion5.alg_closed_points_very_dense (algebraMap K AlgNumbers) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans ((congrArg CoordinateFamily.hom (φ.map_add (.ofMul (P ≫ fst _ _)) (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm) mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one, _root_.mul_one]

theorem good_reduction_of_isomorphic2 : ModelInvariantUnderIso := fun _ _ _ _ _ h ⟨G, proper, smooth, ⟨ψ⟩⟩ =>
  ⟨G, proper, smooth, h.nonempty_grp_iso.map (· ≪≫ ψ)⟩

end PeriodLatticeRealization
