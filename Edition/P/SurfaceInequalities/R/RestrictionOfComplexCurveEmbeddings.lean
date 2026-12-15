/- Reading edition
Constructs a bijection of compatible complex embeddings by restriction to the curve
function field and uses it to compare sums over embeddings.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

namespace embedding_sum_eq_of_restriction

theorem exists_embedding_equiv_comp (hS : Scheme.SchemeInputs) (E K : Type) [Field E] [NumberField E] [Algebra E Qbar]
    [Field K] [Algebra Qbar K] (C : SmoothCurveData E) (j : C.field →+* K) (hj : IsGeneratingCurveEmbedding C j)
    (σ : Qbar →+* ℂ) :
    ∃ e : SmoothCurveData.embeddingsOver K σ ≃ SmoothCurveData.embeddingsOver C.field (σ.comp (algebraMap E Qbar)),
      ∀ χ, (e χ).1 = χ.1.comp j := by
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra E K := ((algebraMap Qbar K).comp (algebraMap E Qbar)).toAlgebra
  have _ : IsScalarTower E Qbar K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (hj.1 a).symm
  have _ : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have _ : Algebra.IsAlgebraic E Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  have hField : SmoothCurveData.IsFunctionField2 E C.field := (hS.curveFieldComparison E C).1
  obtain ⟨hEmbed, -, -⟩ := hS.familyData E C.field Qbar K hField inferInstance hj.2
  have _ := hEmbed
  let _ : Algebra E ℂ := (σ.comp (algebraMap E Qbar)).toAlgebra
  have back : ∀ ψ : SmoothCurveData.embeddingsOver C.field (σ.comp (algebraMap E Qbar)),
      ∃ χ : K →+* ℂ, χ.comp (algebraMap Qbar K) = σ ∧ χ.comp j = ψ.1 := by
    intro ψ
    have hc : ∀ a : E, ψ.1 (algebraMap E C.field a) = algebraMap E ℂ a :=
      fun a => congrArg (fun g : E →+* ℂ => g a) ψ.2
    let f : C.field →ₐ[E] ℂ := { ψ.1 with commutes' := hc }
    let g : Qbar →ₐ[E] ℂ := { σ with commutes' := fun a => rfl }
    refine ⟨(Algebra.pushoutDesc K f g fun x y => mul_comm _ _).toRingHom, ?_, ?_⟩
    · ext a
      exact Algebra.pushoutDesc_right K f g (fun x y => mul_comm _ _) a
    · ext a
      exact Algebra.pushoutDesc_left K f g (fun x y => mul_comm _ _) a
  have inj : ∀ χ₁ χ₂ : K →+* ℂ, χ₁.comp (algebraMap Qbar K) = χ₂.comp (algebraMap Qbar K) →
      χ₁.comp j = χ₂.comp j → χ₁ = χ₂ := by
    intro χ₁ χ₂ h₁ h₂
    ext x
    have hx : x ∈ IntermediateField.adjoin Qbar (Set.range j) := by
      rw [hj.2]; exact IntermediateField.mem_top
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact congrArg (fun g : C.field →+* ℂ => g y) h₂
    | algebraMap a => exact congrArg (fun g : Qbar →+* ℂ => g a) h₁
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  refine ⟨{ toFun := fun χ => ⟨χ.1.comp j, ?_⟩
            invFun := fun ψ => ⟨(back ψ).choose, (back ψ).choose_spec.1⟩
            left_inv := ?_
            right_inv := ?_ }, fun χ => rfl⟩
  · ext a
    change χ.1 (j (algebraMap E C.field a)) = σ (algebraMap E Qbar a)
    rw [hj.1 a]
    exact congrArg (fun g : Qbar →+* ℂ => g (algebraMap E Qbar a)) χ.2
  · intro χ
    apply Subtype.ext
    exact inj _ _ ((back _).choose_spec.1.trans χ.2.symm) (back _).choose_spec.2
  · intro ψ
    apply Subtype.ext
    exact (back ψ).choose_spec.2

end embedding_sum_eq_of_restriction

theorem embedding_sum_eq_of_restriction : EmbeddingMassBaseChangeStep := by
  intro hS E K _ _ _ _ _ _ C j hj σ m φ t
  obtain ⟨e, he⟩ := embedding_sum_eq_of_restriction.exists_embedding_equiv_comp hS E K C j hj σ
  have key : ∀ T : ℂ,
      (∑' χ : {χ : SmoothCurveData.embeddingsOver K σ // χ.1 (j t) = T}, ‖χ.1.1 (j φ)‖ₑ ^ (2 / m : ℝ)) =
        ∑' ψ : {ψ : SmoothCurveData.embeddingsOver C.field (σ.comp (algebraMap E Qbar)) // ψ.1 t = T},
          ‖ψ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
    intro T
    rw [← (e.subtypeEquiv (p := fun χ => χ.1 (j t) = T) (q := fun ψ => ψ.1 t = T)
      fun χ => by rw [he, RingHom.comp_apply]).tsum_eq]
    refine tsum_congr fun χ => ?_
    rw [Equiv.subtypeEquiv_apply, he, RingHom.comp_apply]
  simp only [SmoothCurveData.embeddingMass]
  exact MeasureTheory.lintegral_congr fun T => key T

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
