/- Reading edition
Shows that every complex embedding of a number field factors through the given embedding
of the algebraic numbers into ℂ.
-/

import P.Periods.C.ConcreteEstimateInterfaces

namespace PeriodLatticeRealization.ConcreteEstimates.LevelScaling

open AbelianVarietyGalois

theorem exists_embedding_comp_eq {F : Type} [Field F] [NumberField F] (ψ : F →+* ℂ) (e : AlgNumbers →+* ℂ) :
    ∃ φ : F →+* AlgNumbers, e.comp φ = ψ := by
  let : Algebra AlgNumbers ℂ := e.toAlgebra
  have hmem : ∀ x : F, ψ x ∈ e.range := by
    intro x
    have hx : IsIntegral ℚ (ψ x) :=
      (Algebra.IsIntegral.isIntegral (R := ℚ) x).map ψ.toRatAlgHom
    have hx' : IsIntegral AlgNumbers (ψ x) := hx.tower_top
    exact minpoly.mem_range_of_degree_eq_one AlgNumbers (ψ x)
      (IsAlgClosed.degree_eq_one_of_irreducible AlgNumbers (minpoly.irreducible hx'))
  let σ : AlgNumbers ≃+* e.range :=
    RingEquiv.ofBijective e.rangeRestrict
      ⟨fun a b h => e.injective (congrArg Subtype.val h), e.rangeRestrict_surjective⟩
  refine ⟨σ.symm.toRingHom.comp (ψ.codRestrict e.range hmem), ?_⟩
  ext x
  exact congrArg Subtype.val (σ.apply_symm_apply ⟨ψ x, hmem x⟩)

end PeriodLatticeRealization.ConcreteEstimates.LevelScaling
