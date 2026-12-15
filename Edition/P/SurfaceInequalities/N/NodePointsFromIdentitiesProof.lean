/- Reading edition
Proves the node points statement by choosing finite sets of excluded points for each
component and combining them with base model hypotheses.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts
import P.SurfaceInequalities.M.MatrixHeightPointBounds
import P.SurfaceInequalities.P.PointBoundsOverPlaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

theorem bounded_evaluation_representation_of_inputs : BoundedEvaluationRepresentationOfInputs := by
  intro hK _ L Ω F _ _ _ _ _ _ t hB hg X b S M hM
  have hC := hK.saturated_of_lift_base
  choose T hTSubset3 hTcard using fun i =>
    (S.infinite_unbranched_places hC.liftExt i).exists_subset_card_eq (2 * S.d i + 1).toNat
  have hT : ∀ i, ∀ P ∈ T i, (⟨i, P⟩ : S.ComponentPlace) ∉ S.nodeSupport2 := fun i P hP => hTSubset3 i hP
  have hcard : ∀ i, 2 * S.d i < (T i).card := by
    intro i
    rw [hTcard i]
    have := Int.self_le_toNat (2 * S.d i + 1)
    omega
  set B : Finset S.ComponentPlace := Finset.univ.sigma T with hBDef
  choose y hy using hM.exists_gauss_norm_eq_weighted_coeff
  have hSpY : ∀ β ∈ B, M.sp (y β) = β := by
    intro β hβ
    have hn : β ∉ S.nodeSupport2 := hT β.1 β.2 (Finset.mem_sigma.mp hβ).2
    rcases hy β with h | h
    · exact h
    · rw [h, S.not_mem_branches_iff.mp hn]
  have hinj : ∀ β ∈ B, ∀ β' ∈ B, y β = y β' → β = β' := by
    intro β hβ β' hβ' h
    rw [← hSpY β hβ, ← hSpY β' hβ', h]
  refine ⟨B.image y, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hx
    rw [hSpY β hβ]
    exact hT β.1 β.2 (Finset.mem_sigma.mp hβ).2
  · intro x hx x' hx' hxx'
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨β', hβ', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx')
    rw [hSpY β hβ, hSpY β' hβ'] at hxx'
    rw [hxx']
  · intro ψ hψ
    have hreg : ∀ (q : X.R 2 0) β, (y β).OrderAtLeast3 0 (q.1 * M.gen X β ^ 2) := fun q β =>
      BoundedEvaluationRepresentation.integral_at_place_over hK hB X b hM.pre q.2 (hy β)
    let e := B.equivFin
    let ev : X.R 2 0 →ₗ[Ω] Fin B.card → Ω :=
      { toFun := fun q k => (y (e.symm k).1).val (q.1 * M.gen X (e.symm k).1 ^ 2)
        map_add' := fun q q' => by
          funext k
          simp only [Submodule.coe_add, add_mul, Pi.add_apply]
          exact (y _).val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul (hreg q _) (hreg q' _)
        map_smul' := fun a q => by
          funext k
          simp only [Submodule.coe_smul, smul_mul_assoc, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          exact (y _).val_smul2 hC a (hreg q _) }
    have hbound : ∀ q, b.1 (ψ q) ≤ BoundedEvaluationRepresentation.supNorm b.1 (ev q) := by
      intro q
      refine (hψ q).trans ((BoundedEvaluationRepresentation.height_le_sup_over_points hK hB hg X b hM T hT hcard y hSpY q.2).trans ?_)
      refine Finset.sup_le fun β hβ => ?_
      have := Finset.le_sup (f := fun k => b.1 (ev q k)) (Finset.mem_univ (e ⟨β, hβ⟩))
      simpa [ev, e, BoundedEvaluationRepresentation.supNorm] using this
    obtain ⟨c, hc1, hcBound⟩ := BoundedEvaluationRepresentation.exists_bounded_coefficients_of_le_sup_norm b.1 (hK.degreeSub.norm Ω _ _ b.1) ev ψ hbound
    refine ⟨fun x => if h : M.sp x ∈ B then c (e ⟨M.sp x, h⟩) else 0, fun x => ?_, fun q => ?_⟩
    · dsimp only
      split_ifs
      · exact hc1 _
      · simp
    · rw [hcBound q, Finset.sum_image hinj, ← Finset.sum_coe_sort B, ← e.sum_comp]
      refine Finset.sum_congr rfl fun β _ => ?_
      have h := hSpY β.1 β.2
      simp [ev, h]

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
