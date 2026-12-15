/- Reading edition
Proves that each node admits a point expansion on genus zero partner components and
functions with prescribed valuations on both sides of the node
-/

import P.Arithmetic.G.GermUniquenessFromApproximation
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem node_units_and_expansions : NodeExpansionStep := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ
  have hC := G.saturated_of_lift_base
  have hV := hM.toIsReductionModel
  have hOther := S.other β (S.mem_int_image_iff.mp hβ)
  refine ⟨fun hg => ?_, fun s s' hs hs' => ?_⟩
  · obtain ⟨y, hy⟩ := approx hC S S.nodeSupport2 (fun δ => δ.2.uniformizer5) fun _ => 2
    have hValOne : ∀ δ ∈ S.nodeSupport2, δ.2.order3 (y δ.1) = 1 := fun δ hδ => by
      have p := δ.2.order_uniformizer hC.valNeZero
      rcases hy δ hδ with h | h
      · rwa [sub_eq_zero.mp h]
      · rw [← add_sub_cancel δ.2.uniformizer5 (y δ.1), δ.2.order_add_eq_left_of_lt2 hC (δ.2.uniformizer_ne_zero4 hC.valNeZero) (by omega), p]
    let y' : ∀ i, S.K i := fun i => if i = (S.other4 β).1 then 0 else y i
    have y2 : ∀ δ ∈ S.nodeSupport2, δ.2.OrderAtLeast3 0 (y' δ.1) ∧ δ.2.val (y' δ.1) = 0 := fun δ hδ => integral_and_val_of_close_const hC _ (by
      simp only [y', map_zero, sub_zero]
      split_ifs
      exacts [.inl rfl, .inr (hValOne δ hδ).ge])
    have reduceScaledValue : ∀ δ, M.reduceScaledValue (fun _ => (1 : Ω)) (fun _ => 1) δ = 1 := fun δ => by
      rw [GaussianRayAgreement.reduceScaledValue, inv_one, one_smul, hV.red_one]
    obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM (fun _ => 1) (fun _ => 1) {(S.other4 β).1} ∅ y'
      (fun _ => one_ne_zero) (fun _ _ => ⟨rfl, by simp⟩)
      (fun γ hγ h1 h2 => S.other γ (S.mem_int_image_iff.mp hγ) (h2.trans h1.symm))
      (by
        rintro _ rfl
        rw [hg, Finset.sum_eq_zero fun δ _ => by rw [reduceScaledValue, δ.2.order_one13 hC.existence3]]
        norm_num)
      (fun δ hδ => by
        rw [reduceScaledValue, reduceScaledValue, mul_one, mul_one, (y2 δ hδ).2, (y2 _ (S.swap_mem_branches_iff.mpr hδ)).2]
        exact ⟨(y2 δ hδ).1, rfl⟩)
      fun δ _ h => .inl (if_pos (h.resolve_right (Finset.notMem_empty δ)))
    simp only [one_smul, mul_one] at a1 a2
    have hRedVal : β.2.order3 (M.red β.1 a) = 1 := by rw [(a1 _).2, show y' β.1 = y β.1 from if_neg hOther.symm, hValOne β hβ]
    refine ⟨a, fun x ⟨γ, h1, h2⟩ => ?_, (hV.val_eq_one_iff_reduce_ne_zero (a1 _).1).mpr fun h => ?_, hRedVal⟩
    · by_cases hγ : γ ∈ S.nodeSupport2
      exacts [a2 γ hγ x h2, a3 γ hγ (.inl h1) x h2]
    · rw [h, Place5.valuation_order_zero] at hRedVal
      exact zero_ne_one hRedVal
  have small : ∀ r : Ω, r ≠ 0 → b.1 r < 1 → ∃ g : F, M.v β.1 g = 1 ∧ M.v (S.other4 β).1 g = b.1 r := by
    intro r hR0 r1
    obtain ⟨-, -, x1, hCoord⟩ := K.coord L Ω F t hB X b S M hM β
    have hValIff := (negLog_pos_iff ((map_ne_zero (M.v (S.other4 β).1)).mpr fun h => by simp [h] at x1)).mp (hCoord hβ).1
    obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr ((map_ne_zero b.1).mpr hR0)) hValIff
    have hKNeZero : k ≠ 0 := by
      rintro rfl
      exact r1.not_gt (by simpa using hk)
    obtain ⟨ξ, rfl⟩ := hB.exists_pow_eq2 r (Nat.pos_of_ne_zero hKNeZero)
    rw [map_pow] at hk r1
    obtain ⟨d1, -, d3⟩ := (K.clear L Ω F t hB X b S M hM β).1 ξ
      ⟨(pow_lt_one_iff hKNeZero).mp r1, fun _ => lt_of_pow_lt_pow_left₀ k zero_le hk⟩
    exact ⟨_ ^ k, by rw [map_pow, d1, one_pow], by rw [map_pow, map_pow, d3 hβ]⟩
  obtain ⟨g, g1, g2⟩ : ∃ g : F, M.v β.1 g = 1 ∧ M.v (S.other4 β).1 g = b.1 (s' / s) := by
    rcases lt_trichotomy (b.1 (s' / s)) 1 with h | h | h
    · exact small _ (div_ne_zero hs' hs) h
    · exact ⟨1, map_one _, (map_one _).trans h.symm⟩
    · obtain ⟨g, g1, g2⟩ := small (s' / s)⁻¹ (inv_ne_zero (div_ne_zero hs' hs))
        (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h)
      exact ⟨g⁻¹, by rw [map_inv₀, g1, inv_one], by rw [map_inv₀, g2, map_inv₀, inv_inv]⟩
  exact ⟨s • g, by rw [hV.val_smul3, g1, mul_one], by rw [hV.val_smul3, g2, ← map_mul, mul_div_cancel₀ _ hs]⟩

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
