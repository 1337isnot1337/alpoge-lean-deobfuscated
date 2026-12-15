/- Reading edition
Combines the ground axioms, local ring existence and weight normalization with an
auxiliary pairing statement to derive the root strip property for every reduction model
and every admissible pair of branches.
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem root_strips_of_local_data : RootStripsStep := by
  intro G K W hL L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS β hβ η hη
  have hC := G.saturated_of_lift_base
  have hV := hM.toIsReductionModel
  have n1 := (Finset.mem_filter.mp hβ).1
  obtain ⟨S', M', h', β', hBetaPrime, hv, ho, l1, hSpec⟩ := hL L Ω F t hB X b S M hM.pre hS β hβ η hη
  obtain ⟨xInit, x1, hParSpec⟩ := h'.par β'
  obtain ⟨c0, hcZeroProp, hcZeroCond, hxy⟩ := hParSpec hBetaPrime
  obtain ⟨c, rfl⟩ := hB.exists_pow_eq2 c0 two_pos
  have hc : c ≠ 0 := fun h => hcZeroProp (by simp [h])
  have hbCNeZero : b.1 c ≠ 0 := (map_ne_zero _).mpr hc
  have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc
  have v1 := (K.coord L Ω F t hB X b S' M' h' β').2.2.1
  have v2 : M'.v (S'.other4 β').1 (M'.par β') = b.1 c ^ 2 := by
    rw [← map_pow, ← h'.ext (S'.other4 β').1, ← hxy, map_mul, (K.coord L Ω F t hB X b S' M' h' _).2.2.1, mul_one]
  have c1 : b.1 c < 1 := by rwa [map_pow, pow_lt_one_iff two_ne_zero] at hcZeroCond
  have len : M'.branchLength β' = 2 * size2 (b.1 c) := by rw [GaussianRayAgreement.branchLength, v2, neg_log_pow, Nat.cast_two]
  have mid : M'.IsAdmissibleScale b.1 β' c := ⟨c1, fun _ => by
    rw [v2, sq]
    exact mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr hbCNeZero) c1⟩
  obtain ⟨m, hm, -⟩ := K.middle L Ω F t hB X b S' M' h' β' c hc mid
  have gen : M'.gen X β' = M'.par β' / X.D (M'.par β') := by rw [GaussianRayAgreement.gen, if_pos hBetaPrime]
  refine ⟨m, _, _, c, M'.ring hC β', ⟨hc, c1, len ▸ l1, len ▸ hSpec⟩, hxy, hm.1, hm.2,
    (K.split L Ω F t hB X b S' M' h' β').2, fun f => ?_, (G.taylorGaussNorm L Ω F t hB b m _ hm.1).2.2.1, fun n hn q hq h1 => ?_⟩
  · have h := ((K.cover2 L Ω F t hB X b).1 m _ hm.1).2 f
    have e : X.D (M'.par β' / algebraMap Ω F c) = X.D (M'.par β') / algebraMap Ω F c := by
      rw [div_eq_inv_mul, div_eq_inv_mul, ← map_inv₀, ← Algebra.smul_def, ← Algebra.smul_def, X.D.map_smul]
    rw [← one_mul (m (_ / _)), ← hm.1.apply_eq_one, ← map_mul, e] at h
    convert h using 2
    field_simp
  obtain ⟨r1, r2, hBound, -⟩ := W.realize L Ω F t hB X b S' M' h' β' n q
  have le : ∀ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsPreModel b.1 M → ∀ i, M.differentialNorm X n i q ≤ 1 := fun S M h i =>
    (Finset.le_sup (f := fun i => M.differentialNorm X n i q) (Finset.mem_univ i)).trans
      ((W.gaussSupNorm L Ω F t hB X b S M h n (by omega) q hq).2.ge.trans h1)
  rw [gen] at r1 r2 hBound
  have hProdMem : q * (M'.par β' / X.D (M'.par β')) ^ n ∈ M'.CoordPolynomial β' := by
    refine ⟨fun x hx => ?_, r1 ▸ le S' M' h' _, r2 ▸ le S' M' h' _⟩
    by_cases h0 : q = 0
    · exact .inl (by rw [h0, zero_mul])
    · have := ((hC.spaceMono _ _ _ q).mp hq x).resolve_left h0
      refine .inr ?_
      rw [hBound h0 x hx]
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at this
      omega
  refine ⟨hProdMem, fun h0 => ?_⟩
  rw [hv] at v1
  rw [ho] at x1
  have hValEqOne : M.v β.1 (q / X.D (M.z β.1) ^ n) = 1 := (hV.val_eq_one_iff_reduce_ne_zero (le S M hM.pre β.1)).mpr h0
  obtain ⟨t1, -, z0⟩ := K.vertex L Ω F t hB X b S M hM.pre β.1
  have d1 : M.v β.1 (X.D (M'.par β') / X.D (M.z β.1)) = 1 := by
    rw [map_div₀, (t1 _ v1.le fun l h => ?_).2, div_self ((map_ne_zero _).mpr z0)]
    by_cases hl : l = 0
    · exact (hV.val_eq_one_iff_reduce_ne_zero v1.le).mp v1 (by rw [h, hl, map_zero])
    · rw [h, hC.valZero _ _ _ l hl] at x1
      exact zero_ne_one x1
  have d2 := K.rank4 L Ω F t hB X b S M hM.pre β.1 _ v1.le
  rw [GaussianRayAgreement.reduceQuotientByDerivPow, zpow_one] at d2
  have g1 : M.v β.1 (M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) = 1 := by rw [map_div₀, v1, d1, div_one]
  have e : q * (M'.par β' / X.D (M'.par β')) ^ n =
      q / X.D (M.z β.1) ^ n * (M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) ^ n := by
    rw [div_div_eq_mul_div, mul_div_right_comm, mul_zpow]
    field_simp
  have g2 : M.v β.1 ((M'.par β' / (X.D (M'.par β') / X.D (M.z β.1))) ^ n) = 1 := by rw [map_zpow₀, g1, one_zpow]
  have a1 : M'.v β'.1 (q * (M'.par β' / X.D (M'.par β')) ^ n) = 1 := by rw [hv, e, map_mul, hValEqOne, g2, one_mul]
  have a2 := (K.stepBound8 L Ω F t hB X b S' M' h' β' hBetaPrime _ hProdMem.1 a1).2 c m mid hm
  have a3 := ((K.fill L Ω F t hB X b S' M' h').value β' _ hProdMem).1.resolve_left ((h'.toIsReductionModel.val_eq_one_iff_reduce_ne_zero a1.le).mp a1)
  obtain ⟨s1, s2⟩ := (K.skel L S).2.2.1 β
  have hRedEq : β'.2.order3 (M'.red β'.1 (q * (M'.par β' / X.D (M'.par β')) ^ n)) =
      β.2.order3 (M.reduceQuotientByDerivPow X n q β.1 * S.gen β ^ n) := by
    have u := (hV.val_eq_one_iff_reduce_ne_zero g1.le).mp g1
    rw [ho, e, hV.addLe _ _ _ hValEqOne.le g2.le, hV.red_zpow g1, hC.existence3 _ _ _ _ _ h0 (zpow_ne_zero _ s1),
      hC.existence3 _ _ _ (M.red β.1 _) _ h0 (zpow_ne_zero _ u), β.2.order_zpow2 hC.existence3 u, β.2.order_zpow2 hC.existence3 s1,
      hV.red_div v1.le d1, β.2.order_div9 hC.existence3 ((hV.val_eq_one_iff_reduce_ne_zero v1.le).mp v1) ((hV.val_eq_one_iff_reduce_ne_zero d1.le).mp d1), d2,
      s2, (K.skel L S).2.1, if_pos n1, hC.valSub2 _ _ _ _ _ x1, x1, GaussianRayAgreement.reduceQuotientByDerivPow]
    ring
  rw [hRedEq] at a2 a3
  exact a2.trans (mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast a3))

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
