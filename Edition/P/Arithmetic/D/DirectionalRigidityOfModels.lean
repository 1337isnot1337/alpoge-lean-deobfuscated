/- Reading edition
Shows the pole approximation relation between models is symmetric and uses it with germ
uniqueness to prove that matched nodes keep their fibres, partners and residue counts
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem pole_approximation_symm {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S S' : NodalConfiguration L} {M : GaussianRayAgreement Ω F S}
    {M' : GaussianRayAgreement Ω F S'} {e : S.ComponentPlace ≃ S'.ComponentPlace} (h : M.PreservesReductionData M' e) : M'.PreservesReductionData M e.symm := by
  intro β'
  obtain ⟨β, rfl⟩ := e.surjective β'
  rw [e.symm_apply_apply]
  exact ⟨(h β).1.symm, fun f hf => ⟨((h β).2 f ((h β).1 ▸ hf)).1.symm, ((h β).2 f ((h β).1 ▸ hf)).2.symm⟩⟩

theorem local_model_of_inputs : MainImplication2 := by
  intro G K hS hAux L Ω F _ _ _ _ _ _ t hB X b
  have hC := G.saturated_of_lift_base
  have hR := G.degreeSub.mean L Ω t hB
  have hOverTransfer : ∀ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsPreModel b.1 M → ∀ (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S'), IsPreModel b.1 M' →
      ∀ e, M.PreservesReductionData M' e → ∀ γ x, M'.Over x (e γ) → M.Over x γ := by
    intro S M hM S' M' hM' e he γ x hx
    by_contra hn
    obtain ⟨δ, hδ⟩ := e.surjective (S'.other4 (e γ))
    obtain ⟨a, a1, a2, a3, hASpec⟩ := hS L Ω F t hB X b S M hM (M.sp x) γ {δ} (fun h => hn (h ▸ M.over_sp x))
      fun h => hn (h ▸ M.over_swap_iff.mpr (M.over_sp x))
    have hAMem : a ∈ M'.CoordPolynomial (e γ) := by
      refine ⟨fun y hy => ?_, (he γ).1 ▸ a1 _, by rw [← hδ, (he δ).1]; exact a1 _⟩
      obtain ⟨ε, h1, h2⟩ := hAux L Ω F t hB X b S M hM S' M' hM' e he y
      refine (a2 ε ?_).1 y h1
      rcases M'.eq_or_eq_partner_of_over hy h2 with h | h
      · exact .inr (.inr (.inr (e.injective h)))
      · exact .inr (.inl (Finset.mem_singleton.mpr (e.injective (h.trans hδ.symm))))
    have v1 := ((K.fill L Ω F t hB X b S M hM).value _ a (a2 _ (.inr (.inr (.inl rfl))))).2 x (M.over_sp x)
    have v2 := ((K.fill L Ω F t hB X b S' M' hM').value _ a hAMem).2 x hx
    rw [((he γ).2 a (a1 _)).2, hASpec, map_one] at v2
    rw [a3, map_zero, sub_zero, ValuationNearOne.apply_eq_one_of_close_one _ v2] at v1
    exact lt_irrefl _ v1
  intro S M hM S' M' hM' e he
  have hOverIff : ∀ β x, M'.Over x (e β) ↔ M.Over x β := fun β x => ⟨hOverTransfer S M hM S' M' hM' e he β x, fun h =>
    hOverTransfer S' M' hM' S M hM e.symm (pole_approximation_symm he) (e β) x (by rwa [e.symm_apply_apply])⟩
  intro β
  have op : e (S.other4 β) = S'.other4 (e β) := by
    obtain ⟨x, hx⟩ := (K.fill L Ω F t hB X b S M hM).exists_gauss_norm_eq_weighted_coeff β
    have h1 := (hOverIff β x).mpr hx
    rcases M'.eq_or_eq_partner_of_over h1 ((hOverIff _ x).mpr (M.over_swap_iff.mpr hx)) with h | h
    · obtain ⟨δ, hδ⟩ := e.surjective (S'.other4 (e β))
      rcases M.eq_or_eq_partner_of_over hx ((hOverIff δ x).mp (hδ ▸ M'.over_swap_iff.mpr h1)) with h' | h'
      · rw [h, ← hδ, h']
      · rw [← hδ, h']
    · exact h
  refine ⟨hOverIff β, op, ?_⟩
  have x1 := (K.coord L Ω F t hB X b S M hM β).2.2.1
  have hCoordProperty := (K.coord L Ω F t hB X b S' M' hM' (e β)).2.2.1
  rw [(he β).1] at hCoordProperty
  unfold GaussianRayAgreement.branchLength
  rw [← op, (he (S.other4 β)).1]
  by_cases hβ : β ∈ S.nodeSupport2
  swap
  · rw [S.not_mem_branches_iff.mp hβ, x1, hCoordProperty]
  have hβ' : e β ∈ S'.nodeSupport2 := S'.mem_int_image_iff.mpr fun h => S.mem_int_image_iff.mp hβ (e.injective (op.trans h))
  have nz : ∀ {a}, M.v β.1 a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have hV := hM.toIsReductionModel
  have u1 : M.v β.1 (M'.par (e β) / M.par β) = 1 := by rw [map_div₀, x1, hCoordProperty, div_one]
  have hUnitCriterion := (hV.val_eq_one_iff_reduce_ne_zero u1.le).mp u1
  have hOrderRatioZero : β.2.order3 (M.red β.1 (M'.par (e β) / M.par β)) = 0 := by
    rw [hV.red_div hCoordProperty.le x1, β.2.order_div9 hC.existence3 ((hV.val_eq_one_iff_reduce_ne_zero hCoordProperty.le).mp hCoordProperty) ((hV.val_eq_one_iff_reduce_ne_zero x1.le).mp x1),
      ← ((he β).2 _ hCoordProperty.le).1, (hM'.par _).2.1, (hM.par β).2.1, sub_self]
  have hRatioUnit := (β.2.val_ne_zero_iff2 hC hUnitCriterion (.inr hOrderRatioZero.ge)).mpr hOrderRatioZero
  have l1 := β.2.sub_val_upperTail_one hC (a := M.red β.1 (M'.par (e β) / M.par β)) (.inr hOrderRatioZero.ge)
  generalize β.2.val (M.red β.1 (M'.par (e β) / M.par β)) = l at hRatioUnit l1
  have lb := b.valuation_algebra_map_eq_one15 (inv_ne_zero hRatioUnit)
  have one := K.unit L Ω F t hB X b S M hM β (algebraMap L Ω l⁻¹ • (M'.par (e β) / M.par β)) (fun x hx => by
    rw [Algebra.smul_def, x.order_const_mul hC.existence3 hC.valZero ((map_ne_zero _).mpr (inv_ne_zero hRatioUnit)),
      x.order_div9 hC.existence3 (nz hCoordProperty) (nz x1), (K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx,
      (K.clear L Ω F t hB X b S' M' hM' _).2.1 hβ' x ((hOverIff β x).mpr hx), sub_self])
    (by rw [hV.val_smul3, lb, u1, one_mul]) (by
      have := β.2.bounded_mul67 hC.existence3 (β.2.ordGe_zero_algebraMap hC.valZero l⁻¹) l1
      rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ hRatioUnit, map_one, ← hV.reduce_algebraMap_smul lb.le u1.le] at this)
  have w := one.partner_valuation_eq_one
  rw [hV.val_smul3, lb, one_mul, map_div₀, div_eq_one_iff_eq ((map_ne_zero _).mpr (nz x1))] at w
  rw [w]

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
