/- Reading edition
Computes the rank of function field differentials on a smooth projective model using a
standard smooth neighborhood of the generic point.
-/

module
public import P.Vojta.A.ArithmeticHeightReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry CategoryTheory Module

private theorem rank_differentials_fraction_field {k A K : Type} [Field k] [CommRing A]
    [IsDomain A] [Field K] [Algebra k A] [Algebra A K] [Algebra k K] [IsScalarTower k A K]
    [IsFractionRing A K] (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n k A] :
    Module.rank K Ω[K⁄k] = n := by
  have hbc : IsBaseChange K (KaehlerDifferential.map k k A K) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors A) K _).mp inferInstance
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n (R := k) (S := A)
  let b := Module.Free.chooseBasis A Ω[A⁄k]
  rw [← (hbc.basis b).mk_eq_rank'', b.mk_eq_rank'',
    Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n]

theorem differential_rank_eq_dim : DifferentialRankEqDim := by
  intro k _ V
  obtain ⟨U, -, W, hW, hx, e, hf⟩ :=
    V.smooth.exists_isStandardSmoothOfRelativeDimension (genericPoint V.X)
  obtain rfl : U = ⊤ := by
    ext y
    simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    rw [Subsingleton.elim y (V.toBase (genericPoint V.X))]
    exact e hx
  have : Nonempty W := ⟨⟨_, hx⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen V.X W hW
  let : Algebra k Γ(V.X, W) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appLE ⊤ W e).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension V.dim k Γ(V.X, W) :=
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv hf
  have : IsScalarTower k Γ(V.X, W) V.K := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    rw [V.algebraMap_eq]
    change _ = ((_ ≫ V.toBase.appLE ⊤ W e) ≫ V.X.germToFunctionField W).hom
    congr 1
    rw [Scheme.Hom.appLE, Category.assoc, Category.assoc, TopCat.Presheaf.germ_res]
    rfl
  exact rank_differentials_fraction_field (A := Γ(V.X, W)) V.dim

end ArithmeticCore.V.SchemeSetting2
