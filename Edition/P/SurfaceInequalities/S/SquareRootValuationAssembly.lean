/- Reading edition
Shows valuation-ring membership descends from squares and computes a second supremum as a
maximum of two generator quotients, assembling the corresponding local estimate.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

namespace CountExistence

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ : ℕ}

theorem valuation_snd_le_of_mem_span (V : ValuationSubring F) (s : Set (SubFamily F ρ)) (m : V.ValueGroup)
    (hs : ∀ g ∈ s, V.valuation g.2 ≤ m) : ∀ g ∈ Submodule.span V s, V.valuation g.2 ≤ m := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Prod.snd_add]
    exact (V.valuation.map_add x.2 y.2).trans (max_le hx hy)
  | smul a x _ hx =>
    have : (a • x).2 = (a : F) * x.2 := rfl
    rw [this, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one a)).trans hx

omit [Algebra L Ω] in
theorem sup_second_valuation_eq_max_branches {X : Frame Ω F} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} {P : Finset S.ComponentPlace} {τ : Ω}
    {lam : S.ComponentPlace → Fin ρ → F} {G : S.ComponentPlace → F} {d : Finset (GeneratorDatum Ω F ρ)} (hd : LocalGeneratorSystem X M P τ lam G d)
    (β : S.ComponentPlace) (V : ValuationSubring F) (hV : ∀ a ∈ M.CoordPolynomial β, a ∈ V) :
    supSecondValuation d V = max (V.valuation (G β * (selectedParameter M P β / M.gen X β)))
      (V.valuation (G β * (selectedParameter M P (S.other4 β) / M.gen X (S.other4 β)))) := by
  have hSpan := hd.span β V hV
  have hgen : ∀ g ∈ (G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {branchGenerator X M P lam β, branchGenerator X M P lam (S.other4 β)}), V.valuation g.2 ≤
        max (V.valuation (G β * (selectedParameter M P β / M.gen X β)))
          (V.valuation (G β * (selectedParameter M P (S.other4 β) / M.gen X (S.other4 β)))) := by
    rintro _ ⟨g, hg, rfl⟩
    rcases hg with ⟨j, rfl⟩ | hg
    · simp
    · rcases hg with rfl | hg
      · exact le_of_eq_of_le (by simp [branchGenerator]) (le_max_left _ _)
      · rw [Set.mem_singleton_iff] at hg
        subst hg
        exact le_of_eq_of_le (by simp [branchGenerator]) (le_max_right _ _)
  have hsg : ∀ g ∈ unitSubmodule (auxiliaryImage d) V, V.valuation g.2 ≤ supSecondValuation d V := by
    refine valuation_snd_le_of_mem_span V _ _ fun g hg => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (show g ∈ d.image GeneratorDatum.g from hg)
    exact Finset.le_sup (f := fun i : GeneratorDatum Ω F ρ => V.valuation i.g.2) hi
  rw [hSpan] at hsg
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    have : i.g ∈ unitSubmodule (auxiliaryImage d) V := Submodule.subset_span (by simp [auxiliaryImage]; exact ⟨i, hi, rfl⟩)
    rw [hSpan] at this
    exact valuation_snd_le_of_mem_span V _ _ hgen _ this
  · apply max_le
    · have := hsg (G β • branchGenerator X M P lam β) (Submodule.subset_span ⟨_, Or.inr (by simp), rfl⟩)
      simpa [branchGenerator] using this
    · have := hsg (G β • branchGenerator X M P lam (S.other4 β)) (Submodule.subset_span ⟨_, Or.inr (by simp), rfl⟩)
      simpa [branchGenerator] using this

theorem mem_of_sq_mem (V : ValuationSubring F) {a : F} (h : a ^ 2 ∈ V) : a ∈ V := by
  rcases V.mem_or_inv_mem a with ha | ha
  · exact ha
  · by_cases h0 : a = 0
    · simp [h0]
    · have : a = a ^ 2 * a⁻¹ := by field_simp
      rw [this]
      exact mul_mem h ha

end CountExistence

theorem square_root_valuation_proof : CountStep := by
  intro k hModel hcan hz L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd
  have hpre := hP.model.pre
  have hR := hModel.rings L Ω F t hB E.X b S M hpre
  have hzInst := hz L Ω F t hB E.X b S M hpre P hP.sub
  have hC := hcan L Ω F t hB hg E.X E.l E.k hE.can b S M P hP
  have hCoord := k.model.coord L Ω F t hB E.X b S M hpre
  have hg1 := k.model.jetData L Ω F t hB E.X b S M hpre
  have hOne := hModel.one L Ω F t hB E.X b S M hpre
  obtain ⟨⟨hK0, hInvertible, -⟩, -⟩ := hModel.invertible2 L Ω F t hB E.X b S M hpre
  have hGenNeZero : ∀ β, M.gen E.X β ≠ 0 := fun β h => hK0.ne β (by simp [h])
  have hValInvGen : ∀ y β, M.Over y β → y.order3 (M.gen E.X β)⁻¹ = -E.X.K y := by
    intro y β hy
    have := (hOne _ hK0).1 y β hy
    rw [hInvertible] at this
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
  have hSignValuation : ∀ β, β ∈ P ∨ S.other4 β ∈ P →
      supSecondValuation d (componentPlaceValuationSubring M β) = (componentPlaceValuationSubring M β).valuation (G β * (M.par β / M.gen E.X β)) := by
    intro β h
    rw [CountExistence.sup_second_valuation_eq_max_branches hd β _ (hMemRing β), (hxx β h).1, (hxx β h).2, (hg1 β (hPairInSupport β h)).1]
    refine max_eq_left ?_
    simp only [map_mul, map_div₀, Valuation.map_neg]
    exact mul_le_mul_right (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left (hValCompare β h) _) _
  have hmem : ∀ β, β ∈ P ∨ S.other4 β ∈ P → componentPlaceValuationSubring M β ∈ (P ∪ P.image S.other4).image (componentPlaceValuationSubring M) := by
    intro β h
    refine Finset.mem_image.2 ⟨β, ?_, rfl⟩
    rcases h with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨S.other4 β, h, S.mapEq β⟩)
  refine ⟨fun y => ∑ β ∈ P with M.Over y β, M.branchLength β / 2, (P ∪ P.image S.other4).image (componentPlaceValuationSubring M), ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hV
    exact (hR.2 β).2.1
  · intro y V hV2
    set β₀ := M.sp y with hβ₀
    have hO : ∀ a ∈ M.CoordPolynomial β₀, a ∈ V := fun a ha =>
      (hV2 a).2 (((hR.1 y).1 a).1 ((hR.1 y).2.2.2 β₀ (Or.inl rfl) a ha).1)
    have hSize := hd.size β₀ V hO
    have hSlotDeg : baseValuationPower t E V = E.l.sup V.valuation * V.valuation (M.gen E.X β₀) ^ 3 := (hC β₀ V hO).symm
    have hsg := CountExistence.sup_second_valuation_eq_max_branches hd β₀ V hO
    have hg0 : V.valuation (M.gen E.X β₀) ≠ 0 := (V.valuation.ne_zero_iff).2 (hGenNeZero β₀)
    suffices key : ∃ c₀ : Ω, c₀ ≠ 0 ∧ size2 (b.1 c₀) ≤ ∑ β ∈ P with M.Over y β, M.branchLength β / 2 ∧
        V.valuation (algebraMap Ω F c₀) * V.valuation (G β₀) ≤ supSecondValuation d V * V.valuation (M.gen E.X β₀) by
      obtain ⟨c₀, hc0, hlg, hle⟩ := key
      refine ⟨c₀, hc0, hlg, ?_⟩
      rw [hSize, hSlotDeg]
      calc (V.valuation (algebraMap Ω F c₀) * V.valuation (G β₀)) ^ 3 * E.l.sup V.valuation
          ≤ (supSecondValuation d V * V.valuation (M.gen E.X β₀)) ^ 3 * E.l.sup V.valuation :=
            mul_le_mul_left (pow_le_pow_left' hle 3) _
        _ = supSecondValuation d V ^ 3 * (E.l.sup V.valuation * V.valuation (M.gen E.X β₀) ^ 3) := by
            rw [mul_pow, mul_assoc, mul_comm (V.valuation (M.gen E.X β₀) ^ 3)]
    have hValMul : ∀ a : F, V.valuation (G β₀ * (a / M.gen E.X β₀)) * V.valuation (M.gen E.X β₀) =
        V.valuation a * V.valuation (G β₀) := by
      intro a
      rw [map_mul, map_div₀, div_eq_mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hg0, mul_one]
      exact mul_comm _ _
    by_cases h : β₀ ∈ P ∨ S.other4 β₀ ∈ P
    · obtain ⟨w₀, hw0, -, hw⟩ := (hpre.par β₀).2.2 (hPairInSupport β₀ h)
      have := hB.closed
      obtain ⟨c₀, hc₀⟩ := IsAlgClosed.exists_pow_nat_eq w₀ (by norm_num : 0 < 2)
      have hc0 : c₀ ≠ 0 := by
        rintro rfl
        exact hw0 (by simpa using hc₀.symm)
      refine ⟨c₀, hc0, ?_, ?_⟩
      · obtain ⟨β₁, h1, hOver, hw1⟩ : ∃ β₁ ∈ P, M.Over y β₁ ∧
            M.par β₁ * M.par (S.other4 β₁) = algebraMap Ω F w₀ := by
          rcases h with h | h
          · exact ⟨β₀, h, Or.inl rfl, hw⟩
          · exact ⟨S.other4 β₀, h, Or.inr (S.mapEq β₀).symm, by rw [S.mapEq, mul_comm]; exact hw⟩
        have hl := hParProd β₁ w₀ hw1
        have hlg : size2 (b.1 w₀) = 2 * size2 (b.1 c₀) := by
          rw [← hc₀, map_pow]
          simp only [size2, NNReal.coe_pow, Real.log_pow]
          push_cast
          ring
        calc size2 (b.1 c₀) = M.branchLength β₁ / 2 := by rw [hl, hlg]; ring
          _ ≤ _ := Finset.single_le_sum (f := fun       β => M.branchLength β / 2)
            (fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity)
            (Finset.mem_filter.2 ⟨h1, hOver⟩)
      · have hp0 : M.par β₀ ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
        have hParNe : M.par (S.other4 β₀) ≠ 0 := fun e => hw0 (by simpa [e] using hw.symm)
        have hNodeNe2 := (hg1 β₀ (hPairInSupport β₀ h)).1
        rw [hsg, (hxx β₀ h).1, (hxx β₀ h).2, hNodeNe2]
        have hneg : V.valuation (G β₀ * (M.par (S.other4 β₀) / -M.gen E.X β₀)) =
            V.valuation (G β₀ * (M.par (S.other4 β₀) / M.gen E.X β₀)) := by
          rw [div_neg, mul_neg, Valuation.map_neg]
        rw [hneg]
        have hValProd : ∀ p p' : F, p ≠ 0 → p * p' = algebraMap Ω F w₀ → V.valuation p' ≤ V.valuation p →
            V.valuation (algebraMap Ω F c₀) ≤ V.valuation p := by
          intro p p' hp hpp hle
          rw [valuation_le_iff_div_mem5 _ hp]
          apply CountExistence.mem_of_sq_mem
          have : (algebraMap Ω F c₀ / p) ^ 2 = p' / p := by
            rw [div_pow, ← map_pow, hc₀, ← hpp, pow_two, mul_div_mul_left _ _ hp]
          rw [this, ← valuation_le_iff_div_mem5 _ hp]
          exact hle
        rcases le_total (V.valuation (M.par (S.other4 β₀))) (V.valuation (M.par β₀)) with hle | hle
        · calc _ ≤ V.valuation (M.par β₀) * V.valuation (G β₀) := mul_le_mul_left (hValProd _ _ hp0 hw hle) _
            _ = _ := (hValMul _).symm
            _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
        · calc _ ≤ V.valuation (M.par (S.other4 β₀)) * V.valuation (G β₀) :=
                mul_le_mul_left (hValProd _ _ hParNe (by rw [mul_comm]; exact hw) hle) _
            _ = _ := (hValMul _).symm
            _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
    · refine ⟨1, one_ne_zero, ?_, ?_⟩
      · simp only [map_one, size2, NNReal.coe_one, Real.log_one, neg_zero]
        exact Finset.sum_nonneg fun β hβ => by have := hlen β (Finset.mem_filter.1 hβ).1; positivity
      · have := hValMul (selectedParameter M P β₀)
        rw [hxx' β₀ h, map_one, one_mul] at this
        rw [map_one, map_one, one_mul, ← this, hsg, hxx' β₀ h]
        exact mul_le_mul_left (le_max_left (V.valuation (G β₀ * (1 / M.gen E.X β₀))) _) _
  · intro q hq hqNe15 hqV
    have := hzInst ((n : ℤ) + 1) 1 q (fun β => G β * (M.gen E.X β)⁻¹) (by exact_mod_cast hq) hqNe15 fun β h => by
      have hNodeNe2 := (hg1 β (hPairInSupport β h)).1
      refine ⟨mul_ne_zero (hG.coneGenerators.ne β) (inv_ne_zero (hGenNeZero β)), ?_, fun y hy => ?_, ?_⟩
      · rw [hNodeNe2, inv_neg, mul_neg, neg_div, mul_div_mul_right _ _ (inv_ne_zero (hGenNeZero β))]
        exact hNegMem β _ (hG.coneGenerators.other4 β)
      · rw [k.saturated_of_lift_base.existence3 Ω F y _ _ (hG.coneGenerators.ne β) (inv_ne_zero (hGenNeZero β)), hValG y β hy, hValInvGen y β hy]
        ring
      · rw [hqV _ (hmem β h), hSignValuation β h, pow_one, mul_assoc, div_eq_mul_inv, mul_comm (M.par β)]
    simpa using this
  · intro q hq hqNe15 hqV
    have := hzInst (n : ℤ) 0 q G hq hqNe15 fun β h => ⟨hG.coneGenerators.ne β, hG.coneGenerators.other4 β, fun y hy => hValG y β hy, by
      rw [hqV _ (hmem β h), hd.size β _ (hMemRing β), pow_zero, mul_one]⟩
    simpa using this
  · intro q hq hqNe15 hqV
    set T : Ω := if b.1 t ≤ 1 then 1 else t ^ E.k with hTDef
    have hTNeZero : T ≠ 0 := by
      rw [hTDef]
      split_ifs with hbt
      · exact one_ne_zero
      · exact pow_ne_zero _ fun h0 => hbt (by simp [h0])
    have := hzInst 3 0 q (fun β => algebraMap Ω F T * (M.gen E.X β)⁻¹ ^ 3) hq hqNe15 fun β h => by
      have hNodeNe2 := (hg1 β (hPairInSupport β h)).1
      have hTMapNeZero : algebraMap Ω F T ≠ 0 := (map_ne_zero _).2 hTNeZero
      refine ⟨mul_ne_zero hTMapNeZero (pow_ne_zero _ (inv_ne_zero (hGenNeZero β))), ?_, fun y hy => ?_, ?_⟩
      · rw [hNodeNe2, inv_neg, Odd.neg_pow (by decide), mul_neg, neg_div,
          div_self (mul_ne_zero hTMapNeZero (pow_ne_zero _ (inv_ne_zero (hGenNeZero β))))]
        exact hNegOneMem β
      · have hm := k.saturated_of_lift_base.existence3 Ω F y
        have hi := inv_ne_zero (hGenNeZero β)
        rw [pow_succ, pow_two, hm _ _ hTMapNeZero (mul_ne_zero (mul_ne_zero hi hi) hi), hm _ _ (mul_ne_zero hi hi) hi,
          hm _ _ hi hi, k.saturated_of_lift_base.valZero Ω F y T hTNeZero, hValInvGen y β hy]
        ring
      · set V := componentPlaceValuationSubring M β
        have hValT : V.valuation (algebraMap Ω F T) = max 1 (V.valuation (algebraMap Ω F t)) ^ E.k := by
          rw [hTDef]
          split_ifs with hbt
          · rw [map_one, map_one, max_eq_left ((V.valuation_le_one_iff _).2 ((hR.2 β).2.1 t hbt)), one_pow]
          · have h1 : 1 < V.valuation (algebraMap Ω F t) := lt_of_not_ge fun hle =>
              hbt ((hpre.ext β.1 t) ▸ (((hR.2 β).1 _).1 ((V.valuation_le_one_iff _).1 hle)).1)
            simp only [map_pow]
            rw [max_eq_right h1.le]
        rw [hqV _ (hmem β h), pow_zero, mul_one, map_mul, map_pow, map_inv₀, hValT, inv_pow, ← div_eq_mul_inv,
          eq_div_iff (pow_ne_zero 3 ((V.valuation.ne_zero_iff).2 (hGenNeZero β)))]
        exact hC β V (hMemRing β)
    simpa using this

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
