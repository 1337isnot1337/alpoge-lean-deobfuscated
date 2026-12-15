/- Reading edition
Derives a conditional covering property by applying the input saturation fact together
with a local filling construction and two auxiliary hypotheses.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem filled_cover_property : WronskianOrderStep := by
  intro T hb hI h1 h2 L Ω F _ _ _ _ _ _ t₀ hB X b S M hM
  have hC := T.point_bound_inputs.saturated_of_lift_base
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have hBase := hb L Ω F t₀ hB X b S M hM
  have id := hI L Ω F t₀ hB X b S M hM
  have de := h1 L Ω F t₀ hB X b S M hM
  have e : ∀ a a' g : F, (a * X.D a' - a' * X.D a) * g ^ 15 =
      a * g ^ 7 * (g * X.D (a' * g ^ 7)) + -(a' * g ^ 7) * (g * X.D (a * g ^ 7)) := fun a a' g => by
    simp only [X.D.leibniz, smul_eq_mul]
    ring
  refine ⟨fun φ hφ => ⟨(hBase 15).2.2.1 (integralSpan_mono_of_subset ?_ hφ), fun β hβ => ?_⟩, fun a ha a' ha' β => ?_⟩
  · rintro _ ⟨a, ha, a', ha', rfl⟩
    refine subset_integralSpan (((hBase 15).1 _).mpr fun β => ?_)
    have m := ((hBase 7).1 a).mp ha β
    have m' := ((hBase 7).1 a').mp ha' β
    exact e .. ▸ (M.ring hC β).add_mem (mul_mem m (de β _ m').1) (mul_mem (neg_mem m') (de β _ m).1)
  · obtain ⟨-, hGenMem, hAevalAdd, hMul, -⟩ := id β
    refine integralSpan_induction (fun φ => inBranchIdeal M β (φ * M.gen X β ^ 15)) (by simpa) ?_ (fun a a' h h' => add_mul a a' _ ▸ hAevalAdd _ _ h h')
      (fun c a hc h => ?_) hφ
    · rintro _ ⟨a, ha, a', ha', rfl⟩
      have m := ((hBase 7).1 a).mp ha β
      have m' := ((hBase 7).1 a').mp ha' β
      exact e .. ▸ hAevalAdd _ _ (hMul _ m _ ((de β _ m').2 hβ)) (hMul _ ((M.ring hC β).neg_mem m') _ ((de β _ m).2 hβ))
    · rw [Algebra.smul_def, mul_assoc]
      exact hMul _ (M.algebraMap_mem_ring_of_le_one hC hM.toIsReductionModel β hc) _ h
  have m := ((hBase 7).1 a).mp ha β
  have m' := ((hBase 7).1 a').mp ha' β
  have n' := (M.ring hC β).neg_mem m'
  obtain ⟨r1, r2⟩ := h2 L Ω F t₀ hB X b S M hM β _ m'
  have g1 := (hm.value β _ m).1
  have g2 : β.2.OrderAtLeast3 (if β ∈ S.nodeSupport2 then 1 else 0) (M.red β.1 (M.gen X β * X.D (a * M.gen X β ^ 7))) := by
    split_ifs with h
    · exact (Place5.val_eq_zero_iff _ hC (hm.value β _ (de β _ m).1).1).mp ((id β).2.2.2.2.1 _ ((de β _ m).2 h)).2
    · exact (hm.value β _ (de β _ m).1).1
  simp only [sectionReduction]
  rw [e, hM.mulLe _ _ _ (hM.val_mul_le_one2 m.2.1 (de β _ m').1.2.1) (hM.val_mul_le_one2 n'.2.1 (de β _ m).1.2.1),
    hM.addLe _ _ _ m.2.1 (de β _ m').1.2.1, hM.addLe _ _ _ n'.2.1 (de β _ m).1.2.1, hM.reduce_neg2 m'.2.1]
  refine ⟨fun hVanish hOrder => ?_, fun hn k => hC.dualSpan _ _ _ _ _ _ (by simpa using β.2.bounded_mul67 hC.existence3 g1 (r2 hn k))
    (by simpa using β.2.bounded_mul67 hC.existence3 (β.2.bounded_neg7 hC.existence3 k) (hm.value β _ (de β _ m).1).1)⟩
  obtain ⟨s0, s1⟩ := r1 hOrder
  have a0 : M.red β.1 (a * M.gen X β ^ 7) ≠ 0 := fun h => hVanish ((Place5.val_eq_zero_iff _ hC g1).mpr (.inl h))
  have hProjOrder := hC.existence3 _ _ β.2 _ _ a0 s0
  rw [(Place5.val_ne_zero_iff2 _ hC a0 g1).mp hVanish, s1, zero_add] at hProjOrder
  rcases β.2.bounded_mul67 hC.existence3 (β.2.bounded_neg7 hC.existence3 (.inr hOrder.ge)) g2 with h | h
  · rw [h, add_zero]
    exact ⟨mul_ne_zero a0 s0, hProjOrder⟩
  · refine ⟨fun h' => ?_, (β.2.order_add_eq_left_of_lt2 hC (mul_ne_zero a0 s0) (by omega)).trans hProjOrder⟩
    rw [eq_neg_of_add_eq_zero_left h', β.2.order_neg10 hC.existence3] at hProjOrder
    omega

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
