/- Reading edition
Proves a conditional division step by building a scale chain from an auxiliary hypothesis
and combining it with the saturation fact of the input.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem division_step_of_scale_chain : LocalDecompositionOfInputs := by
  intro T hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β hn h hh μ hμ
  have hC := T.point_bound_inputs.saturated_of_lift_base
  have hIComponent := (hI L Ω F t₀ hB X b S M hM β).2.2.2.2.2.1
  by_cases hMuZero3 : μ = 0
  · refine ⟨0, (M.ring hC β).zero_mem, 0, (M.ring hC β).zero_mem, ?_⟩
    simpa [hMuZero3] using hμ
  obtain ⟨n, e, c, c', u, -, c1, hu, rfl⟩ := T.laurent L Ω F t₀ hB X b S M hM β h hh
  obtain ⟨d, d0, -, d2⟩ := (hM.par β).2.2 hn
  have x1 : M.par β ∈ M.ring hC β := (hM.par β).1
  have hParMem : M.par (S.other4 β) ∈ M.ring hC β := by
    have := (hM.par (S.other4 β)).1
    rwa [M.local_ring_swap_eq] at this
  have hG := ((T.loc.vertex L Ω F t₀ hB X b S M hM (S.other4 β).1).1 _ hParMem.2.2 fun l hl => by
    have := (hM.par (S.other4 β)).2.1
    by_cases hlZero2 : l = 0
    · simp [hl, hlZero2, Place5.valuation_order_zero] at this
    · simp [hl, hC.valZero _ _ _ l hlZero2] at this).1
  have hParEq : M.par β = d • (M.par (S.other4 β))⁻¹ := by
    rw [Algebra.smul_def, ← d2, mul_inv_cancel_right₀ hG.ne_zero8]
  let f : ℤ →₀ Ω := .single 0 e + ∑ k ∈ Finset.range n, (.single (-(k + 1 : ℕ)) (c k * d ^ (k + 1)) +
    .single (k + 1 : ℕ) (c' k))
  have f1 := T.loc.gaussSum L Ω F t₀ hB X b _ _ hG f.support f
  have f2 : ∑ k ∈ f.support, f k • M.par (S.other4 β) ^ k =
      e • 1 + ∑ k ∈ Finset.range n, (c k • M.par β ^ (k + 1) + c' k • M.par (S.other4 β) ^ (k + 1)) := by
    refine (Finsupp.linearCombination_apply Ω (v := fun k : ℤ => M.par (S.other4 β) ^ k) f).symm.trans ?_
    simp only [f, map_add, map_sum, Finsupp.linearCombination_single, zpow_zero, zpow_neg, zpow_natCast, hParEq, smul_pow,
      mul_smul, inv_pow]
  rw [map_mul, hu.partner_valuation_eq_one, mul_one, ← f2, f1, Finset.sup_le_iff] at hμ
  have hNormLeOne : ∀ k, b.1 (f k / μ) ≤ 1 := fun k => by
    rw [map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le
    by_cases h : k ∈ f.support
    · exact hμ k h
    · simp [Finsupp.notMem_support_iff.mp h]
  have hfZero : f 0 = e := by
    simp only [f, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.finset_sum_apply, add_eq_left]
    exact Finset.sum_eq_zero fun k _ => by
      rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega), add_zero]
  have hfSucc : ∀ k ∈ Finset.range n, f (k + 1 : ℕ) = c' k := fun k hk => by
    simp only [f, Finsupp.add_apply, Finsupp.finset_sum_apply]
    rw [Finsupp.single_eq_of_ne (by omega), zero_add, Finset.sum_eq_single_of_mem k hk fun j _ hj => by
      rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega), add_zero],
      Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_same, zero_add]
  refine ⟨((e / μ) • 1 + ∑ k ∈ Finset.range n, (c' k / μ) • M.par (S.other4 β) ^ (k + 1)) * u,
    (M.ring hC β).mul_mem (add_mem (hIComponent _ (hfZero ▸ hNormLeOne 0) _ (M.ring hC β).one_mem) (sum_mem fun k hk =>
      hIComponent _ (hfSucc k hk ▸ hNormLeOne _) _ (pow_mem hParMem _))) hu.mem_coordinateRing, (∑ k ∈ Finset.range n, c k • M.par β ^ k) * u,
    (M.ring hC β).mul_mem (sum_mem fun k _ => hIComponent _ (c1 k).1 _ (pow_mem x1 _)) hu.mem_coordinateRing, ?_⟩
  rw [← smul_mul_assoc, ← mul_assoc, ← add_mul, smul_add, Finset.smul_sum, Finset.mul_sum, add_assoc,
    ← Finset.sum_add_distrib]
  simp only [smul_smul, mul_div_cancel₀ _ hMuZero3, mul_smul_comm, ← pow_succ', add_comm]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
