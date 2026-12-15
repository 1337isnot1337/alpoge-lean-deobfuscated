/- Reading edition
Rewrites multiplicity-weighted sums over infinite places as sums over complex embeddings.
Counts embeddings of E restricting to a fixed embedding of F as [E:F] to prove the
infinite place sum formula.
-/

import P.SurfaceInequalities.N.NumberFieldPlacePrerequisites

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module NumberField Coordinates4
open scoped Classical

namespace infinite_place_sum_holds

theorem sum_mult_eq_sum_embeddings2 (K : Type) [Field K] [NumberField K] (g : InfinitePlace K → ℝ) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * g w =
      ∑ σ : K →+* ℂ, g (InfinitePlace.mk σ) := by
  rw [← Finset.univ.sum_fiberwise (fun σ : K →+* ℂ => InfinitePlace.mk σ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g w) (fun σ hσ => by
    rw [(Finset.mem_filter.mp hσ).2]), Finset.sum_const, InfinitePlace.card_filter_mk_eq,
    nsmul_eq_mul]

def algHomEquivExtendingEmbeddings (F E : Type) [Field F] [Field E] [Algebra F E] (τ : F →+* ℂ) :
    letI := τ.toAlgebra
    (E →ₐ[F] ℂ) ≃ {σ : E →+* ℂ // σ.comp (algebraMap F E) = τ} :=
  letI := τ.toAlgebra
  { toFun := fun f => ⟨f.toRingHom, by
      ext x
      exact f.commutes x⟩
    invFun := fun σ =>
      { σ.1 with
        commutes' := fun x => by
          exact congrArg (fun h : F →+* ℂ => h x) σ.2 }
    left_inv := fun f => by ext; rfl
    right_inv := fun σ => by ext; rfl }

theorem card_extending_embeddings_eq_finrank2 (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (τ : F →+* ℂ) :
    (Finset.univ.filter fun σ : E →+* ℂ => σ.comp (algebraMap F E) = τ).card =
      Module.finrank F E := by
  let _ := τ.toAlgebra
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  rw [← Fintype.card_subtype, ← Fintype.card_congr (algHomEquivExtendingEmbeddings F E τ)]
  exact AlgHom.card F E ℂ

end infinite_place_sum_holds

theorem infinite_place_sum_holds : InfiniteSumFact := by
  intro F E _ _ _ _ _ φ
  rw [infinite_place_sum_holds.sum_mult_eq_sum_embeddings2 E, infinite_place_sum_holds.sum_mult_eq_sum_embeddings2 F, Finset.mul_sum]
  simp_rw [InfinitePlace.comap_mk]
  rw [← Finset.univ.sum_fiberwise (fun σ : E →+* ℂ => σ.comp (algebraMap F E))]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => φ (InfinitePlace.mk τ)) (fun σ hσ => by
    rw [(Finset.mem_filter.mp hσ).2]), Finset.sum_const, infinite_place_sum_holds.card_extending_embeddings_eq_finrank2, nsmul_eq_mul]

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
