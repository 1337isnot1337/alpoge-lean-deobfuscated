/- Reading edition
Specializes the universal quadratic decomposition of the plane discriminant to an
arbitrary commutative ring and ideal to prove the discriminant ideal square criterion.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.P.PlaneDiscriminantAtChartSingularities
import P.GeometricBounds.U.UniversalSingularChartSetup
import P.GeometricBounds.U.UniversalDiscriminantQuadraticDecomp

noncomputable section

open MvPolynomial

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights

open ChartSingularDiscriminant UniversalSingularChart Construction23

theorem local_discriminant_estimate_proof : DiscriminantIdealSquareCriterion := by
  intro δ Δ hδ hΔ R _ G x i I hG hx hiInput
  obtain ⟨a, b, hD, hb⟩ := universal_discriminant_quad_decomp hδ hΔ i
  have hSpecialize : map (specialize G x) (universalForm δ) = G := map_specialize_universalForm2 x hG
  have hSpecDisc : coeffInvariant Δ G = (specialize G x) (coeffInvariant Δ (universalForm δ)) := by rw [← value_map3, hSpecialize]
  have hSpecEval : (specialize G x) (eval (chartPoint2 i) (universalForm δ)) = eval x G := by
    rw [specialize_eval_chartPoint G hx, hSpecialize]
  have hz : ∀ j, (specialize G x) (eval (chartPoint2 i) (pderiv j (universalForm δ))) = evalGradient G x j := by
    intro j
    rw [specialize_eval_chartPoint G hx, ← pderiv_map, hSpecialize]
    simp [evalGradient]
  have hh : ∀ m j, (specialize G x) (eval (chartPoint2 i) (pderiv m (pderiv j (universalForm δ)))) =
      eval x (pderiv m (pderiv j G)) := by
    intro m j
    rw [specialize_eval_chartPoint G hx, ← pderiv_map, ← pderiv_map, hSpecialize]
  have hI : eval x G ∈ I → ∀ p ∈ singularIdeal i δ, (specialize G x) p ∈ I := by
    intro h0 p hp
    have hle : singularIdeal i δ ≤ I.comap (specialize G x) := by
      refine Ideal.span_le.2 ?_
      rintro _ (rfl | ⟨j, rfl⟩)
      · simpa [hSpecEval] using h0
      · simpa [hz j] using hiInput j
    exact hle hp
  have hsq : eval x G * (specialize G x) a ∈ I ^ 2 → coeffInvariant Δ G ∈ I ^ 2 := by
    intro h0
    rw [hSpecDisc, hD, map_add, map_mul, hSpecEval, map_sum]
    refine Ideal.add_mem _ h0 (Ideal.sum_mem _ fun j _ => ?_)
    rw [map_sum]
    refine Ideal.sum_mem _ fun k _ => ?_
    rw [map_mul, map_mul, hz j, hz k, pow_two]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (hiInput j) (hiInput k))
  refine ⟨fun h0 => hsq (by rw [h0, zero_mul]; exact Ideal.zero_mem _), ?_⟩
  intro y k h0 hyi hyk hyAux
  by_cases hki : k = i
  · subst hki
    have hOneZero : (1 : R) = 0 := hyk.symm.trans hyi
    have hAllMem : ∀ r : R, r ∈ I ^ 2 := fun r => by
      rw [← mul_one r, hOneZero, mul_zero]; exact Ideal.zero_mem _
    exact hAllMem _
  have hkMem : k ∈ ({i}ᶜ : Finset (Fin 3)) := by simpa using hki
  set c : Fin 3 → R := fun j => (specialize G x) (b k j + b j k) with hc
  set e : Fin 3 → Fin 3 → R := fun m j => eval x (pderiv m (pderiv j G)) with he
  have hT : ∀ m ∈ ({i}ᶜ : Finset (Fin 3)),
      (if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j ∈ I := by
    intro m hm
    have h1 := hI h0 _ (hb k hkMem m hm)
    rw [map_add, map_sum, apply_ite (specialize G x), map_zero] at h1
    simpa only [map_mul, hh, hc, he] using h1
  have hsum : ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), y m *
      ((if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j) ∈ I :=
    Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _ (hT m hm)
  have hSumMem : ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * ∑ m, e m j * y m ∈ I :=
    Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ (hyAux j (by simpa using hj))
  have hSumRestrict : ∀ j, ∑ m, e m j * y m = ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), e m j * y m := by
    intro j
    rw [← Finset.sum_add_sum_compl {i}, Finset.sum_singleton, hyi, mul_zero, zero_add]
  have he1 : ∑ m ∈ ({i}ᶜ : Finset (Fin 3)), y m *
      ((if k = m then (specialize G x) a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * e m j) =
      (specialize G x) a + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * ∑ m, e m j * y m := by
    simp only [hSumRestrict, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mul_sum]
    simp only [hkMem, ↓reduceIte]
    rw [hyk, one_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have ha : (specialize G x) a ∈ I := by
    have := I.sub_mem hsum hSumMem
    rwa [he1, add_sub_cancel_right] at this
  exact hsq (by rw [pow_two]; exact Ideal.mul_mem_mul h0 ha)

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
