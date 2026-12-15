/- Reading edition
Computes the negative logarithm of a valuation on factored products and uses it to prove
the integrality criterion for valuations above a node beyond its midpoint
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem negLog_val_factored_product {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0} (w : Valuation F ℝ≥0)
    (hw : ∀ e, w (algebraMap Ω F e) = b e) {e : Ω} (he : e ≠ 0) {x u : F} (hx : x ≠ 0) (hu : w u = 1) (k : ℤ)
    (m : Ω →₀ ℤ) (h : ∀ ξ ∈ m.support, x - algebraMap Ω F ξ ≠ 0) :
    size2 (w (e • (x ^ k * m.prod (fun ξ j => (x - algebraMap Ω F ξ) ^ j) * u))) =
      size2 (b e) + k * size2 (w x) + ∑ ξ ∈ m.support, m ξ * size2 (w (x - algebraMap Ω F ξ)) := by
  have nz : ∀ {f : F}, f ≠ 0 → w f ≠ 0 := fun h => (map_ne_zero w).mpr h
  have A : ∀ s ⊆ m.support, size2 (w (∏ ξ ∈ s, (x - algebraMap Ω F ξ) ^ m ξ)) =
      ∑ ξ ∈ s, m ξ * size2 (w (x - algebraMap Ω F ξ)) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp [neg_log_one]
    | insert ξ s hξ ih =>
      have hs' := (Finset.subset_insert ξ s).trans hs
      rw [Finset.prod_insert hξ, Finset.sum_insert hξ, map_mul,
        neg_log_mul (nz (zpow_ne_zero _ (h ξ (hs (Finset.mem_insert_self ξ s)))))
          (nz (Finset.prod_ne_zero_iff.mpr fun η hη => zpow_ne_zero _ (h η (hs' hη)))), ih hs', map_zpow₀, neg_log_zpow]
  have p0 := nz (Finset.prod_ne_zero_iff.mpr fun η hη => zpow_ne_zero (m η) (h η hη))
  rw [Algebra.smul_def, map_mul, map_mul, map_mul, hu, mul_one, hw, Finsupp.prod,
    neg_log_mul ((map_ne_zero b).mpr he) (mul_ne_zero (nz (zpow_ne_zero _ hx)) p0), neg_log_mul (nz (zpow_ne_zero _ hx)) p0,
    A _ subset_rfl, map_zpow₀, neg_log_zpow, add_assoc]

theorem le_one_iff_nonneg_negLog {a : ℝ≥0} (ha : a ≠ 0) : a ≤ 1 ↔ 0 ≤ size2 a := by rw [← negLog_le_iff one_ne_zero ha, neg_log_one]

theorem mid_integrality_criterion_holds : MidIntegralityStep := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c μ hc hμ w hw hO hlt a reg h1 h2
  have hC := G.saturated_of_lift_base
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have nz : ∀ (v : Valuation F ℝ≥0) {f : F}, f ≠ 0 → v f ≠ 0 := fun v _ h => (map_ne_zero v).mpr h
  obtain ⟨-, hCoordFst, hCoordSnd, -⟩ := K.coord L Ω F t hB X b S M hM β
  have cl := (K.clear L Ω F t hB X b S M hM β).1
  have x0 : M.par β ≠ 0 := fun h => by simp [h] at hCoordSnd
  have hValNe := (zero_le.trans_lt (hc.2 hβ)).ne'
  have c0 : c ≠ 0 := (map_ne_zero _).mp hValNe
  rw [le_one_iff_nonneg_negLog (nz _ ha)] at h1 h2 ⊢
  obtain ⟨e, k, m, u, he, -, hm, hu, hUnitPart, ho⟩ := K.factor L Ω F t hB X b S M hM β a ha
  have d0 : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by simpa [h] using (cl ξ (hm ξ hξ)).1
  have hAbsBound := hμ.1.sub_const_of_scaled c0 0
  rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at hAbsBound
  rw [hUnitPart, negLog_val_factored_product _ hμ.1.algebraMap_apply2 he x0 (hu.valuation_eq_one_of_bounded hC μ hμ.2) k m d0, hAbsBound] at h1
  rw [hUnitPart, negLog_val_factored_product _ (hM.ext β.1) he x0 (hu.2 β (.inl rfl)).1 k m d0, hCoordSnd, neg_log_one,
    Finset.sum_eq_zero fun ξ hξ => by rw [(cl ξ (hm ξ hξ)).1, neg_log_one, mul_zero]] at h2
  rw [hUnitPart, negLog_val_factored_product _ hw he x0 (hu.valuation_eq_one_of_bounded hC w hO) k m d0]
  have hNegLogPos := (negLog_pos_iff hValNe).mpr hc.1
  have p0 := (le_one_iff_nonneg_negLog (nz w x0)).mp (hO _ (hM.par β).1)
  have p1 := (negLog_le_iff (nz w x0) hValNe).mpr hlt.le
  have key : size2 (w (M.par β)) * ∑ ξ ∈ m.support, m ξ * size2 (μ (M.par β - algebraMap Ω F ξ)) ≤
      size2 (b.1 c) * ∑ ξ ∈ m.support, m ξ * size2 (w (M.par β - algebraMap Ω F ξ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ hξ => ?_
    rw [hμ.1.sub_const_of_scaled c0]
    rcases le_or_gt (b.1 ξ) (b.1 c) with h | h
    · rw [max_eq_left h, w.map_sub_eq_of_lt_left ((hw ξ).trans_lt (h.trans_lt hlt))]
      exact le_of_eq (by ring)
    · obtain ⟨y, ⟨hy, rfl⟩, -⟩ := hCoordFst ξ (hm ξ hξ)
      have m0 : (0 : ℝ) ≤ m (y.val (M.par β)) := by exact_mod_cast ho y hy ▸ (reg y hy h).resolve_left ha
      have hNe := (zero_le.trans_lt h).ne'
      have q0 := (negLog_pos_iff hNe).mpr (hm _ hξ).1
      have hNegLogEq := (negLog_le_iff hNe hValNe).mpr h.le
      rw [max_eq_right h.le, mul_left_comm, mul_left_comm (size2 (b.1 c))]
      refine mul_le_mul_of_nonneg_left ?_ m0
      rcases le_max_iff.mp (w.map_sub (M.par β) (algebraMap Ω F (y.val (M.par β)))) with h3 | h3
      · have := (negLog_le_iff (nz w x0) (nz w (d0 _ hξ))).mpr h3
        nlinarith
      · have := (negLog_le_iff hNe (nz w (d0 _ hξ))).mpr (hw _ ▸ h3)
        nlinarith
  refine nonneg_of_mul_nonneg_right (a := size2 (b.1 c)) ?_ hNegLogPos
  nlinarith [mul_nonneg p0 h1, mul_nonneg (sub_nonneg.mpr p1) h2]

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
