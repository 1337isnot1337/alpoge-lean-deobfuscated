/- Reading edition
Combines the standard frame package with step and depth inputs to establish a bound at
every place of the function field, by first proving a generic statement for each place.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem depth_bound_at_all_places : TwistedBoundaryStep := by
  intro hC hSt hK hSBasic hStandard hFAuxiliary hStep k F _ _ _ _ X hg Q hDepth5 Δ hΔ
  have gen : ∀ (o : Place5 k F) (m : ℤ) (i : ℕ), m ≤ 4 * genus2 k F - 4 →
      ∀ s ∈ box (riemannRochSpace2 k (.single o m)) (riemannRochSpace2 k (.single o m)) ⊓ jetFiltration X.D i, s ≠ 0 → Δ.order3 (Q.ι s) = i →
        Q.BasePointFree Δ 12 12 i := by
    intro o m i hm s hs hs0 hAux P'
    rcases Q.slot_optional_label_card_le P' with ⟨P, hP⟩ | hMem184
    · obtain ⟨s', hs', hNonzero, he⟩ :=
        hFAuxiliary k F X hg Q (.single o m) i (by rw [degree_single7]; exact hm) s hs hs0 P' P hP
      obtain ⟨hKP, hnm, -⟩ := (hK k F X hg Q).1 P' P hP
      have hDeltaNe : Δ ≠ P' := fun h => hnm (h ▸ hΔ.1)
      refine ⟨s', hs', hNonzero, ?_⟩
      simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply, if_neg hDeltaNe,
        hKP, smul_eq_mul, neg_zero, add_zero]
      exact he
    · obtain ⟨-, h2, h3⟩ := hStep k F X hg Q hDepth5 Δ hΔ o m i hm s hs hs0 P' hMem184
      have hK0 := ((hK k F X hg Q).2 P' hMem184).1
      by_cases hDeltaNe : P' = Δ
      · obtain ⟨s', hs', hNonzero, he⟩ := h2
        refine ⟨s', hs', hNonzero, ?_⟩
        rw [hDeltaNe] at he hK0 ⊢
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_eq_same, hK0,
          smul_zero, zero_add, he, hAux]
        ring
      · obtain ⟨s', hs', hNonzero, he⟩ := h3 hDeltaNe
        refine ⟨s', hs', hNonzero, ?_⟩
        simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.neg_apply, Finsupp.single_apply,
          if_neg (Ne.symm hDeltaNe), hK0, smul_zero, neg_zero, add_zero, he]
  obtain ⟨o⟩ : Nonempty (Place5 k F) := by
    have := hC.liftExt k F
    exact inferInstance
  have hIotaOne : Q.ι ((1 : F) ⊗ₜ[k] (1 : F)) = 1 := by
    rw [BaseChangeData.iota_tmul, map_one, map_one, map_one, one_mul]
  have h1 : (1 : F) ∈ riemannRochSpace2 k (.single o 0) := by
    rw [Finsupp.single_zero]
    simpa using const_mem_rrSpace_zero hC.spaceMono hC.valZero (F := F) (1 : k)
  have hne1 : (1 : F) ⊗ₜ[k] (1 : F) ≠ 0 := fun h => by
    have := congrArg Q.ι h
    rw [hIotaOne, map_zero] at this
    exact one_ne_zero this
  refine ⟨gen o 0 0 (by omega) _ (Submodule.mem_inf.2 ⟨tmul_mem_box h1 h1, by rw [jet_filtration_zero]; trivial⟩) hne1
    (by rw [hIotaOne, Δ.order_one13 hC.existence3]; rfl), fun j hj => ?_⟩
  obtain ⟨s, hs, hs0⟩ := hSt k F X j (.single o (4 * genus2 k F - 4)) hj (by rw [degree_single7])
  have hinj := (hSBasic k F X hg Q).1
  have hIotaNe : Q.ι s ≠ 0 := fun h => hs0 (hinj (by rw [h, map_zero]))
  have hSMem := ((hStandard k F X hg Q Δ hΔ j).1 s).1 (Submodule.mem_inf.1 hs).2
  have hj0 : (j : ℤ) ≤ Δ.order3 (Q.ι s) := (Δ.upperTail_iff_of_ne_zero hIotaNe).1 hSMem
  obtain ⟨⟨h0, hValLe⟩, -, -⟩ := hStep k F X hg Q hDepth5 Δ hΔ o (4 * genus2 k F - 4) j le_rfl s hs hs0 Δ hΔ.1
  have hToNat : ((Δ.order3 (Q.ι s)).toNat : ℤ) = Δ.order3 (Q.ι s) := Int.toNat_of_nonneg h0
  refine ⟨(Δ.order3 (Q.ι s)).toNat, by omega, by omega, gen o _ _ le_rfl s
    (Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 hs).1, ((hStandard k F X hg Q Δ hΔ _).1 s).2 (Or.inr hToNat.le)⟩) hs0
    hToNat.symm⟩

end ArithmeticCore.ValuedFunctionFields.riemannRoch
