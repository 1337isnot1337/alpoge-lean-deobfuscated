/- Reading edition
Proves that twist monotonicity yields closure, by producing a conjugate frame from ground
relation data, reindexing conjugation, and reduction membership of polynomial evaluations.
-/

import P.Arithmetic.G.GluingAndOrthonormalityStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas

namespace ArithmeticCore.ValuedFunctionFields.Statements3

open Module
open scoped Classical NNReal

theorem field_system_lifting_of_ground_relation : SectionFamilyReduction := by
  intro groundRelation K hGlConj gatherAt hAevalRed L Ω F _ _ _ _ _ _ t ht X b S M hP s G T Z y hs hG hT hg hn hy
  have cl := groundRelation.saturated_of_lift_base
  have hNeZero : ∀ β ∈ S.nodeSupport2, M.reduceScaledValue s G β ≠ 0 := fun β hβ => by
    have : M.v β.1 ((s β.1)⁻¹ • G β) = 1 := by
      rw [hP.toIsReductionModel.val_smul3, (hG β hβ).2, map_inv₀, inv_mul_cancel₀ (by simpa using hs _)]
    exact (hP.toIsReductionModel.val_eq_one_iff_reduce_ne_zero this.le).1 this
  have ex : ∀ i, ∃ E : Divisor2 L (S.K i), (∀ P, ⟨i, P⟩ ∈ S.nodeSupport2 → E P = P.order3 (M.reduceScaledValue s G ⟨i, P⟩)) ∧
      (∀ P, ⟨i, P⟩ ∉ S.nodeSupport2 → (i ∈ T ∨ ⟨i, P⟩ ∈ Z → E P = 0) ∧ P.OrderAtLeast3 (-E P) (y i)) ∧
      (i ∉ T → S.d i < E.indexWeight) := fun i => by
    obtain ⟨E, hE⟩ : ∃ E : Divisor2 L (S.K i), ∀ P, E P =
        if ⟨i, P⟩ ∈ S.nodeSupport2 then P.order3 (M.reduceScaledValue s G ⟨i, P⟩) else max 0 (-P.order3 (y i)) := by
      have fin : {P : Place5 L (S.K i) | P.order3 (y i) ≠ 0}.Finite := by
        by_cases h : y i = 0
        · simp [h, Place5.valuation_order_zero]
        · exact cl.finiteSupport2 _ _ _ h
      refine ⟨_, Divisor2.assemble_apply _ ((fin.union (S.nodeSupport2.finite_toSet.preimage
        (sigma_mk_injective (β := fun i => Place5 L (S.K i)) (i := i)).injOn)).subset fun P hP => ?_)⟩
      rw [Function.mem_support] at hP
      split_ifs at hP with c
      exacts [Or.inr c, Or.inl fun h => hP (by simp [h])]
    have z : ∀ P, ⟨i, P⟩ ∉ S.nodeSupport2 → i ∈ T ∨ ⟨i, P⟩ ∈ Z → E P = 0 := fun P h h' => by
      rw [hE, if_neg h]
      rcases hy _ h h' with c | c
      · simp [show y i = 0 from c, Place5.valuation_order_zero]
      · exact max_eq_left (neg_nonpos.2 c)
    by_cases hi : i ∈ T
    · refine ⟨E, fun P h => by rw [hE, if_pos h], fun P h => ⟨z P h, Or.inr ?_⟩, fun h => absurd hi h⟩
      rw [hE, if_neg h]
      omega
    obtain ⟨Q, hQ, hQ'⟩ := (S.infinite_unbranched_places cl.liftExt i).exists_notMem_finite
      (Z.finite_toSet.preimage (sigma_mk_injective (β := fun i => Place5 L (S.K i)) (i := i)).injOn)
    refine ⟨E + Finsupp.single Q (|S.d i - E.indexWeight| + 1), fun P h => ?_, fun P h => ⟨fun h' => ?_, Or.inr ?_⟩,
      fun _ => ?_⟩
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne fun c : P = Q => hQ (c ▸ h), hE, if_pos h, add_zero]
    · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne fun c : P = Q => hQ' (c ▸ h'.resolve_left hi), z P h h', add_zero]
    · have := abs_nonneg (S.d i - E.indexWeight)
      rw [Finsupp.add_apply, hE, if_neg h, Finsupp.single_apply]
      split_ifs <;> omega
    · have := le_abs_self (S.d i - E.indexWeight)
      rw [Divisor2.degree_add3, Divisor2.indexWeight.eq_1 (Finsupp.single _ _), Finsupp.sum_single_index rfl]
      omega
  choose E hCompat77 E2 GeometricPointStabilizers using ex
  obtain ⟨D, d1, d2, d3, hDSpec⟩ := hAevalRed L Ω F t ht X b S M hP s G E hs fun β hβ =>
    ⟨(hG β hβ).1, (hG β hβ).2, (hCompat77 _ _ hβ).symm⟩
  have e1 := hGlConj L S 1 E (M.reduceScaledValue s G) T (one_mul 1) (fun β hβ => ⟨hNeZero β hβ, (hCompat77 _ _ hβ).symm⟩) hT (fun i hi => by
    convert hg i hi
    rw [Divisor2.indexWeight, Finsupp.sum_of_support_subset _ (s := S.nodeSupport2.preimage (Sigma.mk i) sigma_mk_injective.injOn)
      (fun P h => Finset.mem_preimage.2 (by_contra fun c => Finsupp.mem_support_iff.1 h ((E2 i P c).1 (Or.inl hi))))
      _ (by simp), Finset.sum_congr rfl fun P h => hCompat77 i P (Finset.mem_preimage.1 h),
      Finset.sum_preimage' (Sigma.mk i) _ _ fun β : S.ComponentPlace => β.2.order3 (M.reduceScaledValue s G β)]
    congr 1
    ext β
    simp [Set.range_sigmaMk]) GeometricPointStabilizers
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← d1, K.degree L Ω F t ht X b S M hP] at e1
  have e2 := cl.degreeMul Ω F X D
  have hMulSmul : ∀ (q : F) i, q * algebraMap Ω F (s i) = s i • q := fun q i => by rw [mul_comm, Algebra.smul_def]
  have fin : Module.Finite L (Submodule.span L (S.Auxiliary3 1 E (M.reduceScaledValue s G))) := by
    have : Module.Finite L (Submodule.pi Set.univ fun i => riemannRochSpace2 L (E i)) :=
      Module.Finite.iff_fg.2 (Submodule.fg_pi fun i => Module.Finite.iff_fg.1 (cl.finiteDim _ _ _))
    exact Submodule.finiteDimensional_of_le (S₂ := Submodule.pi Set.univ fun i => riemannRochSpace2 L (E i))
      (Submodule.span_le.2 fun q hq i _ => hq.1 i)
  obtain ⟨a, ha, h⟩ := (gatherAt L Ω F t ht X b S M hP (fun i => algebraMap Ω F (s i)) (riemannRochSpace2 Ω D) _
    (fun h => hs S.pos.some (by simpa using congrFun h _)) (cl.finiteDim _ _ _) fin fun q hq hqProp => by
      simp only [hMulSmul] at hqProp ⊢
      exact Submodule.subset_span (hDSpec q hq hqProp)).2 (by omega) y (Submodule.subset_span
    ⟨fun i => (cl.spaceMono _ _ _ _).2 fun P => by
      by_cases c : (⟨i, P⟩ : S.ComponentPlace) ∈ S.nodeSupport2
      · refine (eq_or_ne _ 0).imp_right fun h0 => ?_
        have := (hn _ c).1
        rw [Place5.upperTail_iff_of_ne_zero _ (mul_ne_zero h0 (hNeZero _ c)), cl.existence3 _ _ _ _ _ h0 (hNeZero _ c)] at this
        rwa [hCompat77 i P c, neg_le_iff_add_nonneg]
      · exact (E2 i P c).2, fun β hβ => by rw [one_mul, (hn β hβ).2]⟩)
  rw [cl.spaceMono] at ha
  refine ⟨a, by simpa only [hMulSmul] using h, fun β hβ x hx => ?_, fun β hβ h' x hx => ?_⟩
  · simpa using x.bounded_mul67 cl.existence3 (ha x) (Or.inr (d2 β hβ x hx).le)
  · obtain rfl : M.sp x = β := hx.elim id fun h => h.trans (S.not_mem_branches_iff.1 hβ)
    simpa [d3 x hβ ((E2 _ _ hβ).1 h')] using ha x

end ArithmeticCore.ValuedFunctionFields.Statements3
