/- Reading edition
Uses an additive relation to bound the filtration of a Witt character factor by twice a
prime power in one coordinate and zero elsewhere.
-/

import P.NumberFields.W.WittCharacterDualityCriteriaPart2

noncomputable section
namespace ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
open AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies

theorem character_factor_filtration_bound : NegativePrefixDegreeBound := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ
  have hR : IsAdditiveRelation fun (m : ℕ) (w : CoordIndex dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (geom_sum_le_two_mul D β.1.2), hw.2⟩) (F.prod_mem2 hR _ fun i _ => ?_)
  obtain ⟨g, -, hg⟩ := exists_poly_wittCharacterSeries_eq hc.zero (β.1.2 + 1) (-iterateWittFrobenius p i ξ) (n β i)
  rw [hg]
  refine aeval_mem (fun s => ?_) g
  by_cases hs : p ^ (β.1.2 + 1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.pow_mem_scaled_span β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le,
      fun β' hβ => Pi.single_eq_of_ne hβ _⟩

end ArithmeticCore.NumberFields.CMFieldProperties2.WittCharacterDuality
