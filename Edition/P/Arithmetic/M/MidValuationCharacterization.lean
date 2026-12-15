/- Reading edition
Uses germ uniqueness to show a mid valuation at a node is integral above the node, differs
from component valuations, determines the node up to partner and has the expected log
value
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem mid_valuation_characterization : MidValuationStep := by
  intro G K hS L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := G.saturated_of_lift_base
  have hV := hM.toIsReductionModel
  have hM' := K.fill L Ω F t hB X b S M hM
  have size : ∀ β c m, c ≠ 0 → M.IsMidValuation b.1 β c m → m (M.par β) = b.1 c ∧
      (β ∈ S.nodeSupport2 → m (M.par (S.other4 β)) = M.v (S.other4 β).1 (M.par β) * (b.1 c)⁻¹) := by
    intro β c m hc hm
    have h1 := hm.1.sub_const_of_scaled hc 0
    rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at h1
    refine ⟨h1, fun hβ => ?_⟩
    obtain ⟨c0, -, -, hxy⟩ := (hM.par β).2.2 hβ
    rw [eq_mul_inv_iff_mul_eq₀ ((map_ne_zero _).mpr hc), ← h1, mul_comm, ← map_mul, hxy, hm.1.algebraMap_apply2,
      ← hV.ext (S.other4 β).1, ← hxy, map_mul, (K.coord L Ω F t hB X b S M hM _).2.2.1, mul_one]
  have hValMem : ∀ β c m, c ≠ 0 → M.IsAdmissibleScale b.1 β c → M.IsMidValuation b.1 β c m → ∀ a ∈ M.CoordPolynomial β,
      m (a - algebraMap Ω F (algebraMap L Ω (β.2.val (M.red β.1 a)))) < 1 := by
    intro β c m hc h hm a ha
    obtain ⟨s1, s2⟩ := size β c m hc hm
    have m1 := s1.trans_lt h.1
    have hParLtOne : m (M.par (S.other4 β)) < 1 := by
      by_cases hβ : β ∈ S.nodeSupport2
      · rw [s2 hβ, mul_inv_lt_iff₀ (zero_le.trans_lt (h.2 hβ)), one_mul]
        exact h.2 hβ
      · rwa [S.not_mem_branches_iff.mp hβ]
    obtain ⟨e, -, a', h1, a'', h2, he⟩ := (K.split L Ω F t hB X b S M hM β).2 a ha
    obtain ⟨x, hx⟩ := hM'.exists_gauss_norm_eq_weighted_coeff β
    have hx' := M.over_swap_iff.mpr hx
    have small : ∀ γ, M.Over x γ → ∀ f ∈ M.CoordPolynomial β, x.OrderAtLeast3 0 (M.par γ * f) ∧ b.1 (x.val (M.par γ * f)) < 1 := by
      intro γ hγ f hf
      have r := (hM.par γ).1.1 x hγ
      have f1 := b.1.map_add_le ((hM'.value β f hf).2 x hx).le (b.valuation_algebra_map_le_one12 (β.2.val (M.red β.1 f)))
      rw [sub_add_cancel] at f1
      refine ⟨x.bounded_mul67 hC.existence3 r (hf.1 x hx), ?_⟩
      rw [x.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul r (hf.1 x hx), map_mul]
      exact mul_lt_one_of_lt_of_le ((K.coord L Ω F t hB X b S M hM γ).1 x hγ).1.1 f1
    obtain ⟨p1, p2⟩ := small β hx a' h1
    obtain ⟨hSmallFst, hSmallSnd⟩ := small _ hx' a'' h2
    have v := (hM'.value β a ha).2 x hx
    generalize algebraMap L Ω (β.2.val (M.red β.1 a)) = l at v ⊢
    have r := x.ordGe_zero_algebraMap hC.valZero e
    rw [he, x.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul (hC.dualSpan _ _ _ _ _ _ r p1) hSmallFst,
      x.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul r p1,
      x.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul] at v
    have w := b.1.map_sub_lt (b.1.map_sub_lt v p2) hSmallSnd
    rw [show a - algebraMap Ω F l = algebraMap Ω F (e - l) + M.par β * a' + M.par (S.other4 β) * a'' by
      rw [he, map_sub]
      ring]
    refine m.map_add_lt (m.map_add_lt ?_ ?_) ?_
    · rw [hm.1.algebraMap_apply2]
      convert w using 2
      ring
    · exact map_mul m _ _ ▸ mul_lt_one_of_lt_of_le m1 (hm.2 _ h1)
    · exact map_mul m _ _ ▸ mul_lt_one_of_lt_of_le hParLtOne (hm.2 _ h2)
  intro β c m hc h hm
  have sep : ∀ γ, γ ≠ β → γ ≠ S.other4 β → ∃ a ∈ M.CoordPolynomial γ, m a < 1 ∧ γ.2.val (M.red γ.1 a) = 1 := fun γ h1 h2 => by
    obtain ⟨a, -, a2, a3, hSSpec⟩ := hS L Ω F t hB X b S M hM β γ ∅ h1 h2
    have := hValMem β c m hc h hm a (a2 β (by simp))
    rw [a3, map_zero, map_zero, sub_zero] at this
    exact ⟨a, a2 γ (by simp), this, hSSpec⟩
  refine ⟨hValMem β c m hc h hm, ?_, fun γ c' hc' h' hm' => ?_, fun hβ => ?_⟩
  · rintro i rfl
    have := hC.liftExt L (S.K i)
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ := (Set.infinite_range_of_injective
      (sigma_mk_injective (β := fun i => Place5 L (S.K i)) (i := i))).exists_notMem_finset {β, S.other4 β}
    obtain ⟨a, a1, a2, a3⟩ := sep ⟨i, P⟩ (fun h => hP (by simp [h])) fun h => hP (by simp [h])
    rw [(hV.regularMem _ _ a2.le).mpr a2, (P.val_eq_zero_iff hC (.inl rfl)).mpr (.inl rfl)] at a3
    exact zero_ne_one a3
  · by_contra hn
    obtain ⟨a, a1, a2, a3⟩ := sep γ (not_or.mp hn).1 (not_or.mp hn).2
    have := hValMem γ c' m hc' h' hm' a a1
    rw [a3, map_one, map_one] at this
    exact a2.ne (ValuationNearOne.apply_eq_one_of_close_one m this)
  · have x0 : M.par β ≠ 0 := fun h => hm.1.ne_zero8 (by rw [h, zero_div])
    rw [(size β c m hc hm).2 hβ, neg_log_mul ((map_ne_zero _).mpr x0) (inv_ne_zero ((map_ne_zero _).mpr hc)), neg_log_inv]
    rfl

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
