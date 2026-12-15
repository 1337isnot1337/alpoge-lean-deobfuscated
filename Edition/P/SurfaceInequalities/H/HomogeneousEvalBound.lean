/- Reading edition
Proves a conditional bound on evaluations of homogeneous polynomial data, using how
evaluation scales under homogeneity and bounds on the chosen parameters.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem homogeneous_eval_bound : SectionPairSpanStep := by
  intro T hb hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS k n hn s hs t ht s0 μ μ1 hMuSpec f hf
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
  have hC := T.point_bound_inputs.saturated_of_lift_base
  have hBasis := fun n => (hb L Ω F t₀ hB X b S M hM n).1
  have id := hI L Ω F t₀ hB X b S M hM
  obtain ⟨⟨hFinForms, hFormsAux, G2⟩, -⟩ := T.invertible2 L Ω F t₀ hB X b S M hM
  have hGenNe : ∀ γ, M.gen X γ ≠ 0 := fun γ h => hFinForms.ne γ (by simp [h])
  obtain ⟨hMulMem, -, hMulVal⟩ := ((T.mul L Ω F t₀ hB X b S M hM).2 _ hFinForms).1 j
  let p : S.ComponentPlace → F × F → Prop := fun γ w =>
    w.1 * M.gen X γ ^ (k + j) ∈ M.CoordPolynomial γ ∧ w.2 * M.gen X γ ^ (k + j) ∈ M.CoordPolynomial γ ∧ f = s * w.1 + t * w.2
  have p1 : ∀ γ, p γ (Classical.epsilon (p γ)) := fun γ => Classical.epsilon_spec <| by
    obtain ⟨u, hu, v, hWitness, e⟩ := hf γ
    have := pow_ne_zero (k + j) (hGenNe γ)
    refine ⟨(u / M.gen X γ ^ (k + j), v / M.gen X γ ^ (k + j)), by rwa [div_mul_cancel₀ _ this],
      by rwa [div_mul_cancel₀ _ this], mul_right_cancel₀ (pow_ne_zero (k + (k + j)) (hGenNe γ)) ?_⟩
    rw [e, pow_add _ k (k + j)]
    field_simp
  have p2 : ∀ γ, p (S.other4 γ) = p γ := fun γ => by
    by_cases h : γ ∈ S.nodeSupport2
    · have : ∀ w, w * M.gen X (S.other4 γ) ^ (k + j) ∈ M.CoordPolynomial (S.other4 γ) ↔ w * M.gen X γ ^ (k + j) ∈ M.CoordPolynomial γ := fun w => by
        rw [(T.loc.jetData L Ω F t₀ hB X b S M hM γ h).1, M.local_ring_swap_eq, neg_pow, ← M.mem_coordinateRing_criterion hC, ← M.mem_coordinateRing_criterion hC]
        rcases neg_one_pow_eq_or F (k + j) with h | h <;> simp [h]
      simp only [p, this]
    · rw [S.not_mem_branches_iff.mp h]
  have sz : ∀ i P P', M.v i (M.gen X ⟨i, P⟩) = M.v i (M.gen X ⟨i, P'⟩) := fun i P P' => by
    simpa using hFinForms.size i P P'
  obtain ⟨φ, hφ⟩ := T.exists_common_approximant L Ω F t₀ hB X b S M hM _ {i | S.d i = 0} hMulMem
    ⟨fun β hβ h1 h2 => ((hS.2 β hβ).mp h1).ne' h2, fun i hi => by
      rw [(hMulVal i).2.1, (G2 i).1, (hS.1 i).2 hi, show S.d i = 0 from hi]
      norm_num, fun i hi => by
      rw [(hMulVal i).2.1, (G2 i).1]
      have := (hS.1 i).1.lt_of_ne' hi
      nlinarith [show (2 : ℤ) ≤ j by omega]⟩
    (fun γ => μ • (Classical.epsilon (p γ)).2 / s) (fun γ => by
      rw [p2, sub_self, zero_div]
      exact (M.ring hC γ).zero_mem) (fun i P P' => by
      obtain ⟨Q, hQ⟩ := (S.infinite_unbranched_places hC.liftExt i).nonempty
      obtain ⟨u, hu, v, hWitness, e⟩ := hMuSpec ⟨i, Q⟩ hQ
      obtain ⟨a1, a2, a3⟩ := p1 ⟨i, P⟩
      obtain ⟨hScaledLe, hCapacity, hFirstCard⟩ := p1 ⟨i, P'⟩
      have mv : ∀ P w, w * M.gen X ⟨i, P⟩ ^ (k + j) ∈ M.CoordPolynomial ⟨i, P⟩ → M.v i (w * M.gen X ⟨i, Q⟩ ^ (k + j)) ≤ 1 :=
        fun P w h => by
        have := h.2.1
        rw [map_mul, map_pow] at this ⊢
        rwa [sz i Q P]
      rw [((T.one L Ω F t₀ hB X b S M hM _ hMulMem).2.1 ⟨i, Q⟩).2.2.1]
      generalize Classical.epsilon (p ⟨i, P⟩) = w at *
      generalize Classical.epsilon (p ⟨i, P'⟩) = w' at *
      have : μ • w.2 / s - μ • w'.2 / s = (u * (w.2 * M.gen X ⟨i, Q⟩ ^ (k + j) - w'.2 * M.gen X ⟨i, Q⟩ ^ (k + j)) -
          v * (w.1 * M.gen X ⟨i, Q⟩ ^ (k + j) - w'.1 * M.gen X ⟨i, Q⟩ ^ (k + j))) * ((M.gen X)⁻¹ ^ (j : ℤ)) ⟨i, Q⟩ := by
        have := hGenNe ⟨i, Q⟩
        simp only [Algebra.smul_def, e, Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, pow_add]
        field_simp
        linear_combination v * (hFirstCard - a3)
      rw [this, map_mul]
      exact mul_le_of_le_one_left' (hM.val_sub_le_one2 (hM.val_mul_le_one2 hu.2.1 (hM.val_sub_le_one2 (mv _ _ a2) (mv _ _ hCapacity)))
        (hM.val_mul_le_one2 hWitness.2.1 (hM.val_sub_le_one2 (mv _ _ a1) (mv _ _ hScaledLe)))))
    (((hC.finiteSupport2 Ω F s s0).union hFinForms.fin).subset fun x hx => by
      by_contra h
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
      refine hx ?_
      have a1 := ((id _).2.2.2.2.2.1 μ μ1 _ (p1 (M.sp x)).2.1).1 x (M.over_sp x)
      have a2 := x.bounded_mul67 hC.existence3 (x.bounded_mul67 hC.existence3 a1 (x.regular_pow3 hC (.inr h.2.ge) (k + j)))
        (x.inv_upperTail_zero hC s0 h.1)
      have := hGenNe (M.sp x)
      rw [add_zero, add_zero] at a2
      convert a2 using 1
      simp only [Algebra.smul_def, Pi.inv_apply, inv_pow]
      field_simp)
  simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, div_inv_eq_mul] at hφ
  refine ⟨(μ • f - t * (s * φ)) / s, (hBasis _ _).mpr fun γ => ?_, s * φ, (hBasis _ _).mpr fun γ => ?_, by field_simp; ring⟩
  · obtain ⟨a1, -, a3⟩ := p1 γ
    rw [← M.mem_coordinateRing_criterion hC]
    convert (M.ring hC γ).sub_mem ((id γ).2.2.2.2.2.1 μ μ1 _ a1) ((M.ring hC γ).mul_mem ((hBasis _ _).mp ht γ) (hφ γ))
      using 1
    generalize Classical.epsilon (p γ) = w at *
    simp only [Algebra.smul_def, a3, pow_add]
    field_simp
    ring
  · rw [← M.mem_coordinateRing_criterion hC]
    convert (M.ring hC γ).add_mem ((id γ).2.2.2.2.2.1 μ μ1 _ (p1 γ).2.1)
      ((M.ring hC γ).mul_mem ((hBasis _ _).mp hs γ) (hφ γ)) using 1
    simp only [Algebra.smul_def, pow_add]
    field_simp
    ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
