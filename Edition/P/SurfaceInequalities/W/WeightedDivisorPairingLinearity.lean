/- Reading edition
Shows that the weighted pairing of a shifted divisor with a point function is additive
over finite sums and commutes with scalar multiples, then assembles a weighted divisor
step.
-/

import P.SurfaceInequalities.S.ScaledSpanMembership
import P.SurfaceInequalities.S.SquareRootValuationAssembly

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

namespace PackageCountBound

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem divisorPairing_sum {ι : Type} (X : Frame Ω F) (P : Finset ι) (f : ι → Place5 Ω F → ℝ) (n : ℤ) (q : F) :
    weightedDivisorSum X (fun y => ∑ β ∈ P, f β y) n q = ∑ β ∈ P, weightedDivisorSum X (f β) n q := by
  unfold weightedDivisorSum
  simp only [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem divisorPairing_const_mul (X : Frame Ω F) (c : ℝ) (f : Place5 Ω F → ℝ) (n : ℤ) (q : F) :
    weightedDivisorSum X (fun y => c * f y) n q = c * weightedDivisorSum X f n q := by
  unfold weightedDivisorSum
  rw [Finsupp.mul_sum]
  congr 1
  ext y m
  ring

end PackageCountBound

theorem weighted_divisor_step_holds : PackageCountStep := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hs hd
  obtain ⟨d₀, hd₀, hd0Bound, -⟩ := hd.includeDirections
  have hpre := hP.model.pre
  have hR := o.projectiveIndex.rings L Ω F t hB E.X b S M hpre
  have hC := o.canonical2 L Ω F t hB hg E.X E.l E.k hE.can b S M P hP
  have hCoord := o.k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := o.k.model.jetData L Ω F t hB E.X b S M hpre
  have hOne := o.projectiveIndex.one L Ω F t hB E.X b S M hpre
  obtain ⟨⟨hK0, hK0Spec, -⟩, -⟩ := o.projectiveIndex.invertible2 L Ω F t hB E.X b S M hpre
  have hGenNeZero : ∀ β, M.gen E.X β ≠ 0 := fun β h => hK0.ne β (by simp [h])
  have hValInvGen : ∀ y β, M.Over y β → y.order3 (M.gen E.X β)⁻¹ = -E.X.K y := by
    intro y β hy
    have := (hOne _ hK0).1 y β hy
    rw [hK0Spec] at this
    simp only [Pi.inv_apply] at this
    linarith
  have hValG : ∀ y β, M.Over y β → y.order3 (G β) = -((n : ℤ) * E.X.K y) := by
    intro y β hy
    have := (hOne _ hG.coneGenerators).1 y β hy
    rw [hG.poleDivisor] at this
    simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
    linarith
  have hNegMem : ∀ β, ∀ a ∈ M.CoordPolynomial β, -a ∈ M.CoordPolynomial β := fun β a ha =>
    ((hR.2 β).2.2.1 _).2 fun V _ hV => V.neg_mem _ (hV a ha)
  have hNegOneMem : ∀ β, (-1 : F) ∈ M.CoordPolynomial β := fun β =>
    ((hR.2 β).2.2.1 _).2 fun V _ _ => V.neg_mem _ V.one_mem
  have hMemRing : ∀ β, ∀ a ∈ M.CoordPolynomial β, a ∈ componentPlaceValuationSubring M β := fun β a ha => ((hR.2 β).2.2.2 a ha).1
  have hlen : ∀ β ∈ P, 0 ≤ M.branchLength β := fun β hβ => ((hCoord β).2.2.2 (hP.sub hβ)).1.le
  have hPairInSupport : ∀ β, β ∈ P ∨ S.other4 β ∈ P → β ∈ S.nodeSupport2 := by
    rintro β (h | h)
    · exact hP.sub h
    · have h' := hP.sub h
      simp only [NodalConfiguration.nodeSupport2, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.mapEq] at h' ⊢
      exact fun e => h' e.symm
  have hxx : ∀ β, β ∈ P ∨ S.other4 β ∈ P → selectedParameter M P β = M.par β ∧ selectedParameter M P (S.other4 β) = M.par (S.other4 β) := by
    intro β h
    have h' : S.other4 β ∈ P ∨ S.other4 (S.other4 β) ∈ P := by rw [S.mapEq]; exact h.symm
    exact ⟨by simp [selectedParameter, h], by simp only [selectedParameter, h', ite_true]⟩
  have hxx' : ∀ β, ¬(β ∈ P ∨ S.other4 β ∈ P) → selectedParameter M P β = 1 := fun β h => by simp [selectedParameter, h]
  have hParProd : ∀ β (w₀ : Ω), M.par β * M.par (S.other4 β) = algebraMap Ω F w₀ → M.branchLength β = size2 (b.1 w₀) := by
    intro β w₀ hw
    have h1 := (hCoord (S.other4 β)).2.2.1
    have h2 : M.v (S.other4 β).1 (M.par β) * M.v (S.other4 β).1 (M.par (S.other4 β)) = b.1 w₀ := by
      rw [← map_mul, hw, hpre.ext]
    rw [h1, mul_one] at h2
    simp only [GaussianRayAgreement.branchLength, h2]
  have hValCompare : ∀ β, β ∈ P ∨ S.other4 β ∈ P →
      (componentPlaceValuationSubring M β).valuation (M.par (S.other4 β)) ≤ (componentPlaceValuationSubring M β).valuation (M.par β) := by
    intro β h
    obtain ⟨w₀, hw0, hwb, hw⟩ := (hpre.par β).2.2 (hPairInSupport β h)
    have h1 := (hCoord β).2.2.1
    have hp0 : M.par β ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
    rw [valuation_le_iff_div_mem5 _ hp0, ((hR.2 β).1 _)]
    have h2 : M.v β.1 (M.par (S.other4 β)) = b.1 w₀ := by
      have := congrArg (M.v β.1) hw
      rw [map_mul, h1, one_mul, hpre.ext] at this
      exact this
    have h3 : M.v β.1 (M.par (S.other4 β) / M.par β) = b.1 w₀ := by rw [map_div₀, h1, h2, div_one]
    refine ⟨h3.le.trans hwb.le, Or.inl ?_⟩
    exact (hpre.regularMem β.1 _ (h3.le.trans hwb.le)).2 (h3 ▸ hwb)
  have hParNe : ∀ β, β ∈ P ∨ S.other4 β ∈ P → M.par β ≠ 0 := by
    intro β h
    obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β).2.2 (hPairInSupport β h)
    exact fun e => hw0 (by simpa [e] using hw.symm)
  have hConductorBound : ∀ β, β ∈ P ∨ S.other4 β ∈ P → DominatesBranchChart M P β (componentPlaceValuationSubring M β) := by
    intro β h
    refine ⟨hMemRing β, ?_⟩
    rw [(hxx β h).1, (hxx β h).2, ← valuation_le_iff_div_mem5 _ (hParNe β h)]
    exact hValCompare β h
  have hPathValue : ∀ β (V : ValuationSubring F), (∀ a ∈ M.CoordPolynomial β, a ∈ V) → supScalarValuation d V = V.valuation (G β) :=
    fun β V hV => (hd0Bound V).trans (hd₀.size β V hV)
  have hkConst : ∀ β β', β' ∈ ({β} : Finset S.ComponentPlace) ∨ S.other4 β' ∈ ({β} : Finset S.ComponentPlace) → k β' = k β := by
    intro β β' h
    rcases h with h | h <;> rw [Finset.mem_singleton] at h
    · rw [h]
    · rw [← h, hk.other4]
  have hPairClosed : ∀ β ∈ P, ∀ β', β' ∈ ({β} : Finset S.ComponentPlace) ∨ S.other4 β' ∈ ({β} : Finset S.ComponentPlace) → β' ∈ P ∨ S.other4 β' ∈ P := by
    intro β hβ β' h
    rcases h with h | h <;> rw [Finset.mem_singleton] at h
    · exact Or.inl (h ▸ hβ)
    · exact Or.inr (h ▸ hβ)
  have hsub : ∀ β ∈ P, ({β} : Finset S.ComponentPlace) ⊆ S.nodeSupport2 := fun β hβ => by
    simpa using hP.sub hβ
  have hZeros := fun β (hβ : β ∈ P) => o.zeros L Ω F t hB E.X b S M hpre {β} (hsub β hβ)
  set μ₁ : S.ComponentPlace → Place5 Ω F → ℝ := fun β y => ∑ β' ∈ ({β} : Finset S.ComponentPlace) with M.Over y β', M.branchLength β' / 2
  have hμ : (fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.branchLength β / 2) = fun y => ∑ β ∈ P, (k β : ℝ) * μ₁ β y := by
    ext y
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [μ₁, Finset.sum_filter, Finset.sum_singleton]
    split_ifs <;> ring
  have hValBound : ∀ (m : ℤ) (q : F) (a : S.ComponentPlace → ℝ), (∀ β ∈ P, weightedDivisorSum E.X (μ₁ β) m q ≤ a β) →
      weightedDivisorSum E.X (fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.branchLength β / 2) m q ≤ ∑ β ∈ P, (k β : ℝ) * a β := by
    intro m q a h
    rw [hμ, PackageCountBound.divisorPairing_sum]
    refine Finset.sum_le_sum fun β hβ => ?_
    rw [PackageCountBound.divisorPairing_const_mul]
    exact mul_le_mul_of_nonneg_left (h β hβ) (Nat.cast_nonneg _)
  have hmem : ∀ β, β ∈ P ∨ S.other4 β ∈ P → componentPlaceValuationSubring M β ∈ (P ∪ P.image S.other4).image (componentPlaceValuationSubring M) := by
    intro β h
    refine Finset.mem_image.2 ⟨β, ?_, rfl⟩
    rcases h with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨S.other4 β, h, S.mapEq β⟩)
  have hkWeighted : ∀ β ∈ P, (k β : ℝ) * M.branchLength β = N * size2 (b.1 ω) := by
    intro β hβ
    have h := congrArg size2 (hk.pow β hβ).2
    simp only [size2, NNReal.coe_pow, Real.log_pow, GaussianRayAgreement.branchLength] at h ⊢
    ring_nf at h ⊢
    linarith
  have hsq : ∀ β ∈ P, (k β : ℝ) * ((k β : ℝ) * M.branchLength β) = (N : ℝ) ^ 2 * (size2 (b.1 ω) ^ 2 / M.branchLength β) := by
    intro β hβ
    by_cases hl : M.branchLength β = 0
    · have h0 : (N : ℝ) * size2 (b.1 ω) = 0 := by rw [← hkWeighted β hβ, hl, mul_zero]
      simp [hl]
    · calc (k β : ℝ) * ((k β : ℝ) * M.branchLength β) = ((k β : ℝ) * M.branchLength β) ^ 2 / M.branchLength β := by field_simp
        _ = _ := by rw [hkWeighted β hβ]; ring
  refine ⟨fun y => ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.branchLength β / 2, (P ∪ P.image S.other4).image (componentPlaceValuationSubring M),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hV
    exact (hR.2 β).2.1
  · intro y V hV2
    set β₀ := M.sp y with hβ₀
    have hO : ∀ a ∈ M.CoordPolynomial β₀, a ∈ V := fun a ha =>
      (hV2 a).2 (((hR.1 y).1 a).1 ((hR.1 y).2.2.2 β₀ (Or.inl rfl) a ha).1)
    have hCoordMemV : ∀ a ∈ M.CoordPolynomial (S.other4 β₀), a ∈ V := fun a ha => hO a (M.local_ring_swap_eq β₀ ▸ ha)
    obtain ⟨β', hAllMem, hHeightCond, hOver⟩ : ∃ β', (∀ a ∈ M.CoordPolynomial β', a ∈ V) ∧ DominatesBranchChart M P β' V ∧ M.Over y β' := by
      rcases V.mem_or_inv_mem (selectedParameter M P (S.other4 β₀) / selectedParameter M P β₀) with h | h
      · exact ⟨β₀, hO, ⟨hO, h⟩, Or.inl rfl⟩
      · refine ⟨S.other4 β₀, hCoordMemV, ⟨hCoordMemV, ?_⟩, Or.inr (S.mapEq β₀).symm⟩
        rw [inv_div] at h
        rwa [S.mapEq]
    have hsuv := hPathValue β' V hAllMem
    have hTop := hd.top β' V hHeightCond
    have hSlotDeg : baseValuationPower t E V = E.l.sup V.valuation * V.valuation (M.gen E.X β') ^ 3 := (hC β' V hAllMem).symm
    have hg0 : V.valuation (M.gen E.X β') ≠ 0 := (V.valuation.ne_zero_iff).2 (hGenNeZero β')
    suffices key : ∃ c₀ : Ω, c₀ ≠ 0 ∧ size2 (b.1 c₀) ≤ ∑ β ∈ P with M.Over y β, (k β : ℝ) * M.branchLength β / 2 ∧
        V.valuation (algebraMap Ω F c₀) ≤ V.valuation (selectedParameter M P β') ^ k β' by
      obtain ⟨c₀, hc0, hlg, hle⟩ := key
      refine ⟨c₀, hc0, hlg, ?_⟩
      rw [hsuv, hTop, hSlotDeg, map_div₀, map_mul, map_pow, div_pow, mul_comm (E.l.sup V.valuation), ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 3 hg0)]
      have : V.valuation (algebraMap Ω F c₀) * V.valuation (G β') ≤
          V.valuation (G β') * V.valuation (selectedParameter M P β') ^ k β' := by
        rw [mul_comm]; gcongr
      exact mul_le_mul_left (pow_le_pow_left' this 3) _
    by_cases h : β' ∈ P ∨ S.other4 β' ∈ P
    · obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β').2.2 (hPairInSupport β' h)
      have := hB.closed
      obtain ⟨c₁, hc₁⟩ := IsAlgClosed.exists_pow_nat_eq w₀ (by norm_num : 0 < 2)
      have hc1 : c₁ ≠ 0 := by
        rintro rfl
        exact hw0 (by simpa using hc₁.symm)
      refine ⟨c₁ ^ k β', pow_ne_zero _ hc1, ?_, ?_⟩
      · have hlg : size2 (b.1 w₀) = 2 * size2 (b.1 c₁) := by
          rw [← hc₁, map_pow]
          simp only [size2, NNReal.coe_pow, Real.log_pow]
          push_cast
          ring
        have hDimPow2 : size2 (b.1 (c₁ ^ k β')) = k β' * size2 (b.1 c₁) := by
          simp only [map_pow, size2, NNReal.coe_pow, Real.log_pow]
          ring
        obtain ⟨β₁, h1, hOver2, hw1, hSpec⟩ : ∃ β₁ ∈ P, M.Over y β₁ ∧
            M.par β₁ * M.par (S.other4 β₁) = algebraMap Ω F w₀ ∧ k β₁ = k β' := by
          rcases h with h | h
          · exact ⟨β', h, hOver, hw, rfl⟩
          · refine ⟨S.other4 β', h, ?_, by rw [S.mapEq, mul_comm]; exact hw, hk.other4 β'⟩
            rcases hOver with e | e
            · exact Or.inr (by rw [S.mapEq]; exact e)
            · exact Or.inl e
        have hl := hParProd β₁ w₀ hw1
        calc size2 (b.1 (c₁ ^ k β')) = (k β₁ : ℝ) * M.branchLength β₁ / 2 := by rw [hDimPow2, hl, hlg, hSpec]; ring
          _ ≤ _ := Finset.single_le_sum (f := fun β => (k β : ℝ) * M.branchLength  β / 2)
            (fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1;        positivity)
            (Finset.mem_filter.2 ⟨h1, hOver2⟩)
      · have hp0 := hParNe β' h
        have hle : V.valuation (M.par (S.other4 β')) ≤ V.valuation (M.par β') := by
          have h2 := hHeightCond.2
          rw [(hxx β' h).1, (hxx β' h).2] at h2
          exact (valuation_le_iff_div_mem5 _ hp0).2 h2
        have hValLe : V.valuation (algebraMap Ω F c₁) ≤ V.valuation (M.par β') := by
          rw [valuation_le_iff_div_mem5 _ hp0]
          apply CountExistence.mem_of_sq_mem
          have : (algebraMap Ω F c₁ / M.par β') ^ 2 = M.par (S.other4 β') / M.par β' := by
            rw [div_pow, ← map_pow, hc₁, ← hw, pow_two, mul_div_mul_left _ _ hp0]
          rw [this, ← valuation_le_iff_div_mem5 _ hp0]
          exact hle
        rw [map_pow, map_pow, (hxx β' h).1]
        exact pow_le_pow_left' hValLe _
    · refine ⟨1, one_ne_zero, ?_, ?_⟩
      · simp only [map_one, size2, NNReal.coe_one, Real.log_one, neg_zero]
        exact Finset.sum_nonneg fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity
      · rw [hxx' β' h, map_one, map_one, one_pow]
  · intro q hq hqNe15 hqV
    refine (hValBound ((n : ℤ) + 1) q (fun β => (k β : ℝ) * M.branchLength β) fun β hβ => ?_).trans
      (le_of_eq ((Finset.sum_congr rfl hsq).trans (Finset.mul_sum _ _ _).symm))
    have := hZeros β hβ ((n : ℤ) + 1) (k β) q (fun β => G β * (M.gen E.X β)⁻¹) (by exact_mod_cast hq) hqNe15
      fun β' h => by
        have h' := hPairClosed β hβ β' h
        have hNodeNe2 := (hg1 β' (hPairInSupport β' h')).1
        refine ⟨mul_ne_zero (hG.coneGenerators.ne β') (inv_ne_zero (hGenNeZero β')), ?_, fun y hy => ?_, ?_⟩
        · rw [hNodeNe2, inv_neg, mul_neg, neg_div, mul_div_mul_right _ _ (inv_ne_zero (hGenNeZero β'))]
          exact hNegMem β' _ (hG.coneGenerators.other4 β')
        · rw [o.k.saturated_of_lift_base.existence3 Ω F y _ _ (hG.coneGenerators.ne β') (inv_ne_zero (hGenNeZero β')), hValG y β' hy, hValInvGen y β' hy]
          ring
        · rw [hqV _ (hmem β' h'), hd.top β' _ (hConductorBound β' h'), (hxx β' h').1, hkConst β β' h]
          congr 1
          rw [div_eq_mul_inv]
          ring
    simpa [μ₁] using this
  · intro q hq hqNe15 hqV
    refine (hValBound (n : ℤ) q (fun _ => 0) fun β hβ => ?_).trans (by simp)
    have := hZeros β hβ (n : ℤ) 0 q G hq hqNe15 fun β' h =>
      have h' := hPairClosed β hβ β' h
      ⟨hG.coneGenerators.ne β', hG.coneGenerators.other4 β', fun y hy => hValG y β' hy, by
        rw [hqV _ (hmem β' h'), hPathValue β' _ (hMemRing β'), pow_zero, mul_one]⟩
    simpa [μ₁] using this
  · intro q hq hqNe15 hqV
    refine (hValBound 3 q (fun _ => 0) fun β hβ => ?_).trans (by simp)
    set T : Ω := if b.1 t ≤ 1 then 1 else t ^ E.k with hTDef
    have hTNeZero : T ≠ 0 := by
      rw [hTDef]
      split_ifs with hbt
      · exact one_ne_zero
      · exact pow_ne_zero _ fun h0 => hbt (by simp [h0])
    have := hZeros β hβ 3 0 q (fun β => algebraMap Ω F T * (M.gen E.X β)⁻¹ ^ 3) hq hqNe15 fun β' h => by
      have h' := hPairClosed β hβ β' h
      have hNodeNe2 := (hg1 β' (hPairInSupport β' h')).1
      have hTMapNeZero : algebraMap Ω F T ≠ 0 := (map_ne_zero _).2 hTNeZero
      refine ⟨mul_ne_zero hTMapNeZero (pow_ne_zero _ (inv_ne_zero (hGenNeZero β'))), ?_, fun y hy => ?_, ?_⟩
      · rw [hNodeNe2, inv_neg, Odd.neg_pow (by decide), mul_neg, neg_div,
          div_self (mul_ne_zero hTMapNeZero (pow_ne_zero _ (inv_ne_zero (hGenNeZero β'))))]
        exact hNegOneMem β'
      · have hm := o.k.saturated_of_lift_base.existence3 Ω F y
        have hi := inv_ne_zero (hGenNeZero β')
        rw [pow_succ, pow_two, hm _ _ hTMapNeZero (mul_ne_zero (mul_ne_zero hi hi) hi), hm _ _ (mul_ne_zero hi hi) hi,
          hm _ _ hi hi, o.k.saturated_of_lift_base.valZero Ω F y T hTNeZero, hValInvGen y β' hy]
        ring
      · set V := componentPlaceValuationSubring M β'
        have hValT : V.valuation (algebraMap Ω F T) = max 1 (V.valuation (algebraMap Ω F t)) ^ E.k := by
          rw [hTDef]
          split_ifs with hbt
          · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 ((hR.2 β').2.1 t hbt)), one_pow]
          · have h1 : 1 < V.valuation (algebraMap Ω F t) := lt_of_not_ge fun hle =>
              hbt ((hpre.ext β'.1 t) ▸ (((hR.2 β').1 _).1 ((V.valuation_le_one_iff _).1 hle)).1)
            simp only [map_pow]
            rw [max_eq_right h1.le]
        rw [hqV _ (hmem β' h'), pow_zero, mul_one, map_mul, map_pow, map_inv₀, hValT, inv_pow, ← div_eq_mul_inv,
          eq_div_iff (pow_ne_zero 3 ((V.valuation.ne_zero_iff).2 (hGenNeZero β')))]
        exact hC β' V (hMemRing β')
    simpa [μ₁] using this

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9
