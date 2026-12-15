/- Reading edition
Shows that an integer function on a fiber with finite support, zero sum and lower bound by
the indicator 1 at o and −1 at o′ equals that indicator, then applies this locally.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem eq_indicator_of_sum_zero_of_ge {ι : Type} {Pl : ι → Type} (o o' : Σ i, Pl i) (ho : o'.1 = o.1) (hNonzero : o' ≠ o) (f : (Σ i, Pl i) → ℤ)
    (fin : {P | f ⟨o.1, P⟩ ≠ 0}.Finite) (sum : ∑ᶠ P, f ⟨o.1, P⟩ = 0)
    (lo : ∀ γ, γ.1 = o.1 → (if γ = o then 1 else if γ = o' then -1 else 0) ≤ f γ) :
    ∀ γ, γ.1 = o.1 → f γ = if γ = o then 1 else if γ = o' then -1 else 0 := by
  obtain ⟨i, Q⟩ := o
  obtain ⟨_, Q'⟩ := o'
  obtain rfl := ho
  rintro ⟨_, P⟩ rfl
  have hq : Q' ≠ Q := fun h => hNonzero (h ▸ rfl)
  let s := fin.toFinset ∪ {Q, Q', P}
  rw [finsum_eq_sum_of_support_subset (s := s) _ fun x hx => by simp [s, Function.mem_support.mp hx]] at sum
  refine ((Finset.sum_eq_sum_iff_of_le (s := s) fun x _ => lo ⟨_, x⟩ rfl).mp ?_ P (by simp [s])).symm
  have : ∀ x, (if x = Q then 1 else if x = Q' then -1 else 0 : ℤ) =
      (if x = Q then 1 else 0) - if x = Q' then 1 else 0 := fun x => by
    by_cases h : x = Q
    · simp [h, hq.symm]
    · simp only [h, if_false]
      split_ifs <;> rfl
  simp only [sum, Sigma.mk.injEq, heq_eq_eq, true_and, this, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp [s]

theorem fiber_divisor_identity : CertificateStep := by
  intro T hb hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS β hβ hl k t ht hTNe h1
  have hC := T.point_bound_inputs.saturated_of_lift_base
  have hR := T.point_bound_inputs.degreeSub.mean L Ω t₀ hB
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have K := T.point_bound_inputs.nodalAux L Ω F b.1 S M.toReductionData5 (T.point_bound_inputs.treeData L Ω t₀ hB b) hM.toIsReductionModel
  have hForm := T.point_bound_inputs.form.realize L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have hLoc := T.loc.stepBound8 L Ω F t₀ hB X b S M hM
  have sk := T.loc.skel L S
  obtain ⟨n1, d1⟩ := Finset.mem_filter.mp hβ
  obtain ⟨f1, f2, -, hSkel⟩ := sk.2.2.2.1 β n1 ((sk.2.2.2.2.1 hS β n1).2 hβ).1
  have tt := (hSkel _ (S.swap_mem_branches_iff.mpr f1)).mpr (.inr rfl)
  have d0 : S.d (S.other4 β).1 = 0 := (hS.2 _ (S.swap_mem_branches_iff.mpr n1)).mpr (by rwa [S.mapEq])
  have hO := ((hb L Ω F t₀ hB X b S M hM k).1 t).mp ht
  obtain ⟨⟨hGOne, -, G2⟩, -⟩ := T.invertible2 L Ω F t₀ hB X b S M hM
  have hGenNe : ∀ γ, M.gen X γ ≠ 0 := fun γ h => hGOne.ne γ (by simp [h])
  have hValNe2 : sectionReduction X M k (S.proximity2 β) t ≠ 0 := fun h => by simp [h, Place5.valuation_order_zero] at h1
  have v1 := (hM.val_eq_one_iff_reduce_ne_zero (hO (S.proximity2 β)).2.1).mpr hValNe2
  have t0 : t ≠ 0 := fun h => by simp [h] at v1
  have hMulNe : ∀ γ, t * M.gen X γ ^ k ≠ 0 := fun γ => mul_ne_zero t0 (pow_ne_zero _ (hGenNe γ))
  have hBoxNonneg : ∀ γ, 0 ≤ M.normalizedReductionOrder Ω γ (t * M.gen X γ ^ k) +
      if γ ∈ S.nodeSupport2 then M.normalizedReductionOrder Ω (S.other4 γ) (t * M.gen X γ ^ k) else 0 := fun γ =>
    (M.localOrder_nonneg hC (hMulNe γ) (hO γ).1).trans_eq (hM.branch_order_eq_sum_endpoint_orders hC hR hm.group γ (hMulNe γ))
  have sg : ∀ γ ∈ S.nodeSupport2, ∀ δ, M.normalizedReductionOrder Ω δ (t * M.gen X (S.other4 γ) ^ k) = M.normalizedReductionOrder Ω δ (t * M.gen X γ ^ k) :=
    fun γ hγ δ => by
    have c0 : ((-1) ^ k : Ω) ≠ 0 := pow_ne_zero _ (by simp)
    rw [(T.loc.jetData L Ω F t₀ hB X b S M hM γ hγ).1, neg_pow, mul_left_comm, show ((-1) ^ k : F) =
      algebraMap Ω F ((-1) ^ k) by simp, K.addMul _ _ _ ((map_ne_zero _).mpr c0) (hMulNe γ), K.constZero _ _ c0, zero_add]
  obtain ⟨hMulFirst, -, hMulLast⟩ := ((T.mul L Ω F t₀ hB X b S M hM).2 _ hGOne).1 k
  have dg := (T.deg L Ω F t₀ hB X b S M hM _ hMulFirst).2.1 t t0 (S.other4 β).1
  simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, div_inv_eq_mul] at dg
  refine eq_indicator_of_sum_zero_of_ge _ _ tt (fun h => f2 (S.swap_injective2 h)) (fun γ : S.ComponentPlace => M.normalizedReductionOrder Ω γ (t * M.gen X γ ^ k)) dg.1
    (dg.2.trans ?_) fun γ hγ => ?_
  · have := (hMulLast (S.other4 β).1).2.1
    rw [(G2 _).1, d0, mul_zero] at this
    simpa using this
  split_ifs with a1 a2
  · rw [a1, sg β n1]
    obtain ⟨a, ha, h, hh, e⟩ := hTNe
    have s1 := (hLoc _ f1 _ (hO _).1 v1).1
    rw [show (S.proximity2 β).2.order3 (M.red (S.proximity2 β).1 (t * M.gen X (S.proximity2 β) ^ k)) = 1 from h1, Int.cast_one, one_mul,
      ← zpow_natCast, (hForm _ k t).2.1, tt, ← (hForm β k t).2.1, zpow_natCast] at s1
    have x0 : M.par β ≠ 0 := fun h => by simpa [h] using (co β).2.2.1
    have hCoOrder := (co (S.other4 β)).2.2.1
    have hValNe : M.v (S.other4 β).1 (t * M.gen X β ^ k) ≠ 0 := (map_ne_zero _).mpr (hMulNe β)
    have s2 : M.v (S.other4 β).1 (M.par (S.other4 β) * h - t * M.gen X β ^ k) < M.v (S.other4 β).1 (t * M.gen X β ^ k) := by
      have : M.par (S.other4 β) * h - t * M.gen X β ^ k = -(M.par β * a) := by rw [e]; ring
      rw [this, Valuation.map_neg, map_mul]
      refine (mul_le_of_le_one_right' ha.2.2).trans_lt (not_le.mp fun h' => ?_)
      exact (s1.trans_lt hl).not_ge ((negLog_le_iff ((map_ne_zero _).mpr x0) hValNe).mpr h')
    have hMapEq := Valuation.map_eq_of_sub_lt _ s2
    rw [map_mul, hCoOrder, one_mul] at hMapEq
    have h0 : h ≠ 0 := fun h' => hValNe (by rw [← hMapEq, h', map_zero])
    have hBoxEq : M.normalizedReductionOrder Ω (S.other4 β) (M.par (S.other4 β) * h) = M.normalizedReductionOrder Ω (S.other4 β) (t * M.gen X β ^ k) :=
      hM.localOrder_eq_of_close hC hR (hm.group _) _ s2
    obtain ⟨c, hc⟩ := K.scale (S.other4 β).1 h h0
    rw [← hBoxEq, K.addMul _ _ _ (fun h' => by simp [h'] at hCoOrder) h0, K.reduceUnit _ _ 1 (by rwa [one_smul]), one_smul,
      (hM.par _).2.1, K.reduceUnit _ _ c hc]
    have hScaled := (hLoc _ (S.swap_mem_branches_iff.mpr n1) (c • h) (fun x hx => by
      rw [Algebra.smul_def]
      simpa using x.bounded_mul67 hC.existence3 (x.ordGe_zero_algebraMap hC.valZero c) (hh.1 x (M.over_swap_iff.mp hx))) hc).1
    rw [K.smul, hMapEq] at hc
    have c0 : b.1 c ≠ 0 := left_ne_zero_of_mul_eq_one hc
    have hCongr := congrArg size2 hc
    have hHValNe : M.v β.1 h ≠ 0 := (map_ne_zero _).mpr h0
    have hLawIff := (negLog_le_iff one_ne_zero hHValNe).mpr hh.2.1
    rw [neg_log_mul c0 hValNe, neg_log_one] at hCongr
    rw [S.mapEq, K.smul, neg_log_mul c0 hHValNe, ((co β).2.2.2 n1).2] at hScaled
    rw [neg_log_one] at hLawIff
    have hCoNeg := ((co β).2.2.2 n1).1
    have : ((-1 : ℤ) : ℝ) < (S.other4 β).2.order3 (M.red (S.other4 β).1 (c • h)) :=
      lt_of_mul_lt_mul_right (by push_cast; linarith) hCoNeg.le
    have := Int.cast_lt.mp this
    omega
  · have := hBoxNonneg (S.proximity2 β)
    rw [if_pos f1, K.reduceUnit _ _ 1 (by rwa [one_smul]), one_smul,
      show (S.proximity2 β).2.order3 (M.red (S.proximity2 β).1 (t * M.gen X (S.proximity2 β) ^ k)) = 1 from h1] at this
    rw [a2, sg _ f1]
    omega
  · have := hBoxNonneg γ
    rwa [if_neg fun h => ((hSkel γ h).mp hγ).elim a1 a2, add_zero] at this

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
