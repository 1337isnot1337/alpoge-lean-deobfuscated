/- Reading edition
Combines a valuation order on six two-by-two patterns with local bound hypotheses to
establish a conditional estimate for a chosen index and parameter.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem valuation_order_bound : CurveNeighborhoodStep := by
  intro T hb hI hD hT L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS β hβ hl k t ht hTorus h1 μ hμ
  have hT2 := hT L Ω F t₀ hB X b S M hM hS β hβ hl k t ht hTorus h1
  have hC := T.point_bound_inputs.saturated_of_lift_base
  have hR := T.point_bound_inputs.degreeSub.mean L Ω t₀ hB
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have K := T.point_bound_inputs.nodalAux L Ω F b.1 S M.toReductionData5 (T.point_bound_inputs.treeData L Ω t₀ hB b) hM.toIsReductionModel
  have hForm := T.point_bound_inputs.form.realize L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have go := T.loc.jetData L Ω F t₀ hB X b S M hM
  have sk := T.loc.skel L S
  obtain ⟨n1, d1⟩ := Finset.mem_filter.mp hβ
  obtain ⟨f1, f2, -, hSkel⟩ := sk.2.2.2.1 β n1 ((sk.2.2.2.2.1 hS β n1).2 hβ).1
  have tt := (hSkel _ (S.swap_mem_branches_iff.mpr f1)).mpr (.inr rfl)
  have hO := ((hb L Ω F t₀ hB X b S M hM k).1 t).mp ht
  have hGenNe : ∀ γ, M.gen X γ ≠ 0 := fun γ h => (T.invertible2 L Ω F t₀ hB X b S M hM).1.1.ne γ (by simp [h])
  have hValNe : sectionReduction X M k (S.proximity2 β) t ≠ 0 := fun h => by simp [h, Place5.valuation_order_zero] at h1
  have v1 := (hM.val_eq_one_iff_reduce_ne_zero (hO (S.proximity2 β)).2.1).mpr hValNe
  have t0 : t ≠ 0 := fun h => by simp [h] at v1
  have hMulNe : ∀ γ, t * M.gen X γ ^ k ≠ 0 := fun γ => mul_ne_zero t0 (pow_ne_zero _ (hGenNe γ))
  have x0 : ∀ γ, M.par γ ≠ 0 := fun γ h => by simpa [h] using (co γ).2.2.1
  have sg : ∀ γ ∈ S.nodeSupport2, ∀ δ, M.normalizedReductionOrder Ω δ (t * M.gen X (S.other4 γ) ^ k) = M.normalizedReductionOrder Ω δ (t * M.gen X γ ^ k) :=
    fun γ hγ δ => by
    have c0 : ((-1) ^ k : Ω) ≠ 0 := pow_ne_zero _ (by simp)
    rw [(go γ hγ).1, neg_pow, mul_left_comm, show ((-1) ^ k : F) =
      algebraMap Ω F ((-1) ^ k) by simp, K.addMul _ _ _ ((map_ne_zero _).mpr c0) (hMulNe γ), K.constZero _ _ c0, zero_add]
  have hValSum : ∀ γ, (M.normalizedReductionOrder Ω γ (t * M.gen X γ ^ k) +
      if γ ∈ S.nodeSupport2 then M.normalizedReductionOrder Ω (S.other4 γ) (t * M.gen X γ ^ k) else 0) = 0 →
      ∀ x, M.Over x γ → x.order3 (t * M.gen X γ ^ k) = 0 := fun γ h =>
    (M.localOrder_eq_zero_iff hC (hMulNe γ) (hO γ).1).mp ((hM.branch_order_eq_sum_endpoint_orders hC hR hm.group γ (hMulNe γ)).trans h)
  have hRedEq : (S.proximity2 β).2.order3 (M.red (S.proximity2 β).1 (t * M.gen X (S.proximity2 β) ^ k)) = 1 := h1
  have ne : S.other4 (S.proximity2 β) ≠ S.other4 β := fun h => f2 (S.swap_injective2 h)
  have hW := hValSum (S.proximity2 β) (by
    rw [if_pos f1, K.reduceUnit _ _ 1 (by rwa [one_smul]), one_smul, hRedEq, ← sg _ f1, hT2 _ tt, if_neg ne, if_pos rfl]
    rfl)
  have hCoeff := ((co _).2.2.2 f1).1
  have μb : b.1 μ ≠ 0 := fun h => by simp [hμ, h, neg_log_zero] at hCoeff
  have hMuNe : μ ≠ 0 := (map_ne_zero _).mp μb
  have μ1 : b.1 μ < 1 := (negLog_pos_iff μb).mp (hμ ▸ hCoeff)
  have hValEq : M.differentialNorm X k (S.other4 β).1 t = b.1 μ := by
    have hLoc := T.loc.stepBound8 L Ω F t₀ hB X b S M hM _ f1
    have a1 := (hLoc _ (hO _).1 v1).1
    have a2 := (hLoc _ (fun x hx => x.inv_upperTail_zero hC (hMulNe _) (hW x hx)) (by rw [map_inv₀, v1, inv_one])).1
    rw [hM.red_inv v1, Place5.valuation_order_inv _ hC.existence3 ((hM.val_eq_one_iff_reduce_ne_zero v1.le).mp v1), hRedEq, map_inv₀, neg_log_inv] at a2
    rw [hRedEq] at a1
    have hValNe2 : M.v (S.other4 (S.proximity2 β)).1 (t * M.gen X (S.proximity2 β) ^ k) ≠ 0 := (map_ne_zero _).mpr (hMulNe _)
    rw [← tt, ← (hForm _ k t).2.1, zpow_natCast]
    push_cast at a1 a2
    exact le_antisymm ((negLog_le_iff μb hValNe2).mp (by linarith)) ((negLog_le_iff hValNe2 μb).mp (by linarith))
  have hMax : ∀ γ, (∀ x, M.Over x γ → x.order3 (t * M.gen X γ ^ k) = 0) → b.1 μ ≤ M.differentialNorm X k γ.1 t →
      b.1 μ ≤ M.differentialNorm X k (S.other4 γ).1 t → ∃ u ∈ M.CoordPolynomial γ, algebraMap Ω F μ = t * M.gen X γ ^ k * u := fun γ a1 a2 a3 => by
    rw [← (hForm γ k t).1, zpow_natCast] at a2
    rw [← (hForm γ k t).2.1, zpow_natCast] at a3
    refine ⟨algebraMap Ω F μ * (t * M.gen X γ ^ k)⁻¹, ⟨fun x hx => ?_, ?_, ?_⟩, by field_simp [hGenNe γ]⟩
    · simpa only [add_zero] using x.bounded_mul67 hC.existence3 (x.ordGe_zero_algebraMap hC.valZero μ) (x.inv_upperTail_zero hC (hMulNe γ) (a1 x hx))
    · rw [map_mul, map_inv₀, hM.ext]
      exact div_le_one_of_le₀ a2 zero_le
    · rw [map_mul, map_inv₀, hM.ext]
      exact div_le_one_of_le₀ a3 zero_le
  refine ⟨fun γ hγ hGamma => ?_, ?_⟩
  · by_cases a2 : γ = S.other4 (S.proximity2 β)
    · refine hMax γ (fun x hx => ?_) (by rw [hγ, hValEq]) ?_
      · rw [a2] at hx ⊢
        rw [← hW x (M.over_swap_iff.mp hx), (go _ f1).1, neg_pow, mul_left_comm]
        rcases neg_one_pow_eq_or F k with h | h <;> simp [h, x.order_neg10 hC.existence3]
      · rw [a2, S.mapEq, ← (hForm _ k t).1, zpow_natCast, v1]
        exact μ1.le
    · have nn : γ ∉ S.nodeSupport2 := fun h => ((hSkel γ h).mp hγ).elim hGamma a2
      refine hMax γ (hValSum γ ?_) (by rw [hγ, hValEq]) (by rw [S.not_mem_branches_iff.mp nn, hγ, hValEq])
      rw [if_neg nn, hT2 γ hγ, if_neg hGamma, if_neg a2, add_zero]
  · obtain ⟨a, ha, h, hh, e⟩ := hTorus
    have hCo := (co (S.other4 β)).2.2.1
    rw [← (hForm β k t).2.1, zpow_natCast] at hValEq
    have hParLt : M.v (S.other4 β).1 (M.par β) < b.1 μ := not_le.mp fun h' =>
      (hμ ▸ hl).not_ge ((negLog_le_iff ((map_ne_zero _).mpr (x0 β)) μb).mpr h')
    have hDecomp : ∀ a ∈ M.CoordPolynomial β, ∀ h, t * M.gen X β ^ k = M.par β * a + M.par (S.other4 β) * h →
        M.v (S.other4 β).1 h = b.1 μ ∧ M.normalizedReductionOrder Ω (S.other4 β) h = 0 := fun a ha h e => by
      have s2 : M.v (S.other4 β).1 (M.par (S.other4 β) * h - t * M.gen X β ^ k) < M.v (S.other4 β).1 (t * M.gen X β ^ k) := by
        have : M.par (S.other4 β) * h - t * M.gen X β ^ k = -(M.par β * a) := by rw [e]; ring
        rw [this, Valuation.map_neg, map_mul, hValEq]
        exact (mul_le_of_le_one_right' ha.2.2).trans_lt hParLt
      have hValEq2 := Valuation.map_eq_of_sub_lt _ s2
      rw [map_mul, hCo, one_mul, hValEq] at hValEq2
      have hBoxEq : M.normalizedReductionOrder Ω (S.other4 β) (M.par (S.other4 β) * h) = M.normalizedReductionOrder Ω (S.other4 β) (t * M.gen X β ^ k) :=
        hM.localOrder_eq_of_close hC hR (hm.group _) _ s2
      rw [← sg β n1, hT2 _ rfl, if_pos rfl, K.addMul _ _ _ (x0 _) fun h' => μb (by rw [← hValEq2, h', map_zero]),
        K.reduceUnit _ _ 1 (by rwa [one_smul]), one_smul, (hM.par _).2.1] at hBoxEq
      exact ⟨hValEq2, by omega⟩
    obtain ⟨g, hg, a', ha', e'⟩ := hD L Ω F t₀ hB X b S M hM β n1 h hh μ (hDecomp a ha h e).1.le
    have y2 : M.par (S.other4 β) ∈ M.ring hC β := by
      have := (hM.par (S.other4 β)).1
      rwa [M.local_ring_swap_eq] at this
    have m1 : a + M.par (S.other4 β) * a' ∈ M.ring hC β := add_mem ha (mul_mem y2 ha')
    have e2 : t * M.gen X β ^ k = M.par β * (a + M.par (S.other4 β) * a') + M.par (S.other4 β) * μ • g := by
      rw [e, e']
      ring
    refine ⟨_, m1, g, hg, ?_, e2⟩
    obtain ⟨s1, s2⟩ := hDecomp _ m1 _ e2
    rw [K.smul, mul_eq_left₀ μb] at s1
    rw [K.reduceUnit _ _ μ⁻¹ (by rwa [inv_smul_smul₀ hMuNe]), inv_smul_smul₀ hMuNe] at s2
    rw [ReductionData5.ev, hm.node_values_agree (fun c hc => b.valuation_algebra_map_eq_one15 hc) hg]
    exact (Place5.val_ne_zero_iff2 _ hC ((hM.val_eq_one_iff_reduce_ne_zero s1.le).mp s1) (.inr s2.ge)).mpr s2

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
