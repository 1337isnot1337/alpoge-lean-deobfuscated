/- Reading edition
Combines estimates for lifted derivations, pole data and gathering operations to prove a
combined bound under the curve, coefficient and progression hypotheses.
-/

import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical NNReal

theorem derivation_bound_assembly : IntegralReductionStep := by
  intro cl hAuxFirst co lo hAuxSecond rc hAuxThird L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf
  have le := fun i => hM.exists_dualising_nodal_derivation2 i a (fun c => by rw [hI.lift c, hM.ext]; exact hI.log c) (hI.size i)
  have exists_dualising_nodal_derivation2 := fun i => (hAuxThird L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).1
  have reg : ∀ y ∉ D, ∀ h, y.OrderAtLeast3 0 h → y.OrderAtLeast3 0 (a h) := fun y hy h =>
    (((lo Ω F X d a hI.lift).2 y _ (y.order_uniformizer cl.valNeZero)).2.1 (hI.finite_poles2.2 y hy) h).1
  have hCoBeta := fun β : S.ComponentPlace => co L _ (S.X _) β.2 (reducedParameter M β) (hM.par β).2.1
  have hSpRel : ∀ x ∈ D, ∀ j, LocalCondition2 b.1 (x.laurentCoeff (centeredParameter2 M x) j (a (centeredParameter2 M x))) ((M.sp x).2.laurentCoeff (reducedParameter M (M.sp x)) j
      (reducedVectorCoeff M a (M.sp x).1 * (S.X _).D (reducedParameter M (M.sp x)))) := fun x hx j => by
    obtain ⟨-, -, h1, h2, h3, -⟩ := rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)
    have := h3 _ ((le _ _).trans h1.le) (fun y hy e => reg y (fun hyNotMem3 => hy (hI.marks.1 hyNotMem3 hx e)) _
      (y.bounded_sub8 cl.existence3 cl.dualSpan ((hM.par _).1.1 y (Or.inl e)) (y.ordGe_zero_algebraMap cl.valZero _))) j
    rwa [exists_dualising_nodal_derivation2 _ _ h1.le, h2] at this
  have node : ∀ β ∈ S.nodeSupport2, a (M.par β) / M.par β ∈ M.CoordPolynomial β ∧
      M.red β.1 (a (M.par β) / M.par β) = reducedParameter M β ^ (-1 : ℤ) * (reducedVectorCoeff M a β.1 * (S.X _).D (reducedParameter M β)) := by
    intro β hβ
    obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 hβ
    obtain ⟨p0, hSecondNe2⟩ := mul_ne_zero_iff.1 (hc ▸ (map_ne_zero (algebraMap Ω F)).2 c0)
    have v1 : ∀ i, M.v i (a (M.par β) / M.par β) ≤ 1 := fun i => by
      rw [map_div₀]
      exact div_le_one_of_le₀ (le i _) (by simp)
    refine ⟨⟨fun y hy => ?_, v1 _, v1 _⟩, ?_⟩
    · have hyNotMem3 : y ∉ D := fun h => hI.marks.2.1 y h (hy.elim (· ▸ hβ) (· ▸ S.swap_mem_branches_iff.2 hβ))
      have h1 := (hM.par β).1.1 y hy
      have h2 := (y.upperTail_iff_of_ne_zero hSecondNe2).1 ((hM.par (S.other4 β)).1.1 y (M.over_swap_iff.2 hy))
      have h3 := cl.existence3 Ω F y _ _ p0 hSecondNe2
      rw [hc, cl.valZero Ω F y c c0] at h3
      have h4 := (y.upperTail_iff_of_ne_zero p0).1 h1
      simpa [div_eq_mul_inv] using y.bounded_mul67 cl.existence3 (reg y hyNotMem3 _ h1) (y.inv_upperTail_zero cl p0 (by omega))
    · rw [hM.toIsReductionModel.red_div ((le _ _).trans (hM.par β).1.2.1) (hAuxFirst.coord L Ω F t ht X b S M hM.pre β).2.2.1,
        exists_dualising_nodal_derivation2 _ _ (hM.par β).1.2.1, zpow_neg_one, div_eq_inv_mul, reducedParameter]
  have val : ∀ β ∈ S.nodeSupport2, ∀ y, M.Over y β →
      LocalCondition2 b.1 (y.val (a (M.par β) / M.par β)) (linearParameterCoeff S (reducedVectorCoeff M a) (reducedParameter M) β) := fun β hβ y hy => by
    obtain ⟨h1, h2⟩ := hM.value β _ (node β hβ).1
    have := h2 y hy
    rwa [(hCoBeta β).2.2.2.2.2.2.1 _ h1, (node β hβ).2, (hCoBeta β).2.2.1] at this
  refine ⟨fun β => ⟨(hM.par β).2.1, ?_⟩, fun x hx => hSpRel x hx 1, fun β hβ c hc => ?_⟩
  · split_ifs with c1 c2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 c1
      refine ((hCoBeta _).2.2.2.2.1 _ _).2 fun l hl => (hSpRel x hx l).unique2 ?_
      rw [((co Ω F X x _ (hI.finite_poles2.1 x hx).1).2.2.2.2.1 _ _).1 (hI.finite_poles2.1 x hx).2 l hl]
      simp [LocalCondition2]
    · refine ((hCoBeta _).2.2.2.2.1 _ _).2 fun l hl => ?_
      have := ((hCoBeta _).2.2.2.2.1 _ _).1 (hM.value β _ (node β c2).1).1 (l - 1) (by omega)
      rw [(node β c2).2, (hCoBeta β).2.2.1] at this
      simpa using this
    · rw [reducedParameter, ← exists_dualising_nodal_derivation2 _ _ (hM.par β).1.2.1]
      refine (hM.value β _ ⟨fun y hy => reg y (fun h => c1 (Finset.mem_image.2 ⟨y, h, ?_⟩)) _ ((hM.par β).1.1 y hy),
        (le _ _).trans (hM.par β).1.2.1, (le _ _).trans (hM.par β).1.2.2⟩).1
      exact hy.elim id fun h => h.trans (S.not_mem_branches_iff.1 c2)
  · obtain ⟨y, hy⟩ := hM.exists_gauss_norm_eq_weighted_coeff β
    have hβ' := S.swap_mem_branches_iff.2 hβ
    have := (val β hβ y hy).add (val _ hβ' y (M.over_swap_iff.2 hy))
    obtain ⟨c', c0, -, hc'⟩ := (hM.par β).2.2 hβ
    obtain ⟨p0, hSecondNe2⟩ := mul_ne_zero_iff.1 (hc' ▸ (map_ne_zero (algebraMap Ω F)).2 c0)
    have e : a (M.par β) / M.par β + a (M.par (S.other4 β)) / M.par (S.other4 β) = algebraMap Ω F (d c / c) := by
      rw [map_div₀, ← hI.lift c, ← show _ = algebraMap Ω F c from hc, a.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rwa [← y.val_add16 cl.existence3 cl.dualSpan cl.valZero cl.valMul ((node β hβ).1.1 y hy)
      ((node _ hβ').1.1 y (M.over_swap_iff.2 hy)), e, y.valuation_algebraMap_eq_one3 cl.existence3 cl.dualSpan cl.valZero cl.valMul] at this

end ArithmeticCore.ValuedFunctionFields.Conjugation
