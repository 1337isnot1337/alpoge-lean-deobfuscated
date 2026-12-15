/- Reading edition
Combines local ring estimates and nonnegativity of branch divisors to find global sections
matching prescribed values to prescribed jet orders when generator degrees are large
enough.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace jet_approximation_of_degree

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem local_ring_swap_eq {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) {β : S.ComponentPlace} {x : F} (h : x ∈ M.CoordPolynomial β) :
    x ∈ M.CoordPolynomial (S.other4 β) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y hy => h1 y ?_, h3, by rw [S.mapEq]; exact h2⟩
  unfold GaussianRayAgreement.Over at hy ⊢
  rw [S.mapEq] at hy
  exact hy.symm

theorem opposite_mem_branches2 {S : NodalConfiguration L} {β : S.ComponentPlace} (h : β ∈ S.nodeSupport2) : S.other4 β ∈ S.nodeSupport2 := by
  unfold NodalConfiguration.nodeSupport2 at h ⊢
  rw [Set.Finite.mem_toFinset] at h ⊢
  intro h'
  rw [S.mapEq] at h'
  exact h h'.symm

theorem branchDivisor_apply {S : NodalConfiguration L} (i : S.ι) (P : Place5 L (S.K i)) :
    S.indicatorDivisor i P = if (⟨i, P⟩ : S.ComponentPlace) ∈ S.nodeSupport2 then 1 else 0 := by
  unfold NodalConfiguration.indicatorDivisor
  apply Divisor2.assemble_apply
  refine (Set.Finite.preimage (f := Sigma.mk i) (fun _ _ _ _ h => sigma_mk_injective h)
    S.nodeSupport2.finite_toSet).subset ?_
  intro P hP
  by_contra h
  apply hP
  show (if (⟨i, P⟩ : S.ComponentPlace) ∈ S.nodeSupport2 then (1 : ℤ) else 0) = 0
  rw [ite_eq_right_iff]
  exact fun h' => absurd h' h

theorem component_coefficient_nonneg {S : NodalConfiguration L} (i : S.ι) (P : Place5 L (S.K i)) : 0 ≤ S.indicatorDivisor i P := by
  rw [branchDivisor_apply]
  split_ifs <;> norm_num

theorem index_weight_nonneg3 {K : Type} [Field K] [Algebra L K] {D : Divisor2 L K} (hD : 0 ≤ D) :
    0 ≤ D.indexWeight := by
  unfold Divisor2.indexWeight Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using hD P

end jet_approximation_of_degree

theorem jet_approximation_of_degree : JetApproximationReduction := by
  intro k hR hSupport hCover hO L Ω F _ _ _ _ _ _ t ht X b S M hM G n a hG hn ha
  have cl := k.saturated_of_lift_base
  have hVanishMul := cl.existence3
  have hClSpec := cl.dualSpan
  have hBaseBound := k.underlying_model_of_model ht hM
  obtain ⟨-, hRb⟩ := hR L Ω F t ht X b S M hM
  have g1 := hSupport L Ω F t ht X b S M hM G hG
  have hOSpec := hO L Ω F t ht X b S M hM
  have reg : ∀ β, ∀ x ∈ M.CoordPolynomial β, M.v β.1 x ≤ 1 ∧ β.2.OrderAtLeast3 0 (M.red β.1 x) := fun β x hx =>
    ((hRb β).1 x).1 ((hRb β).2.2.2 x hx).1
  have hsub : ∀ i x y, M.v i x ≤ 1 → M.v i y ≤ 1 → M.v i (x - y) ≤ 1 := fun i x y hx hy =>
    ((M.v i).map_sub x y).trans (max_le hx hy)
  have hc : ∀ i, ∃ c : Ω, ∀ P, M.v i (c • G ⟨i, P⟩) = 1 := by
    intro i
    have := cl.liftExt L (S.K i)
    obtain ⟨P0⟩ : Nonempty (Place5 L (S.K i)) := inferInstance
    obtain ⟨c, hc⟩ := hBaseBound.scale i (G ⟨i, P0⟩) (hG.ne _)
    refine ⟨c, fun P => ?_⟩
    rw [hBaseBound.smul] at hc ⊢
    rwa [hG.size i P P0]
  choose c hc using hc
  have hNormalize : ∀ β : S.ComponentPlace, M.v β.1 (c β.1 • G β) = 1 := fun β => hc β.1 β.2
  have hc0 : ∀ β : S.ComponentPlace, algebraMap Ω F (c β.1) ≠ 0 := fun β h0 => by
    have := hNormalize β
    rw [Algebra.smul_def, h0, zero_mul, map_zero] at this
    exact zero_ne_one this
  have hW : ∀ β : S.ComponentPlace, M.red β.1 (c β.1 • G β) ≠ 0 := fun β h0 => by
    have := ((hM.regularMem β.1 _ (hNormalize β).le).mp h0)
    rw [hNormalize β] at this
    exact lt_irrefl _ this
  have hOrderEq : ∀ β : S.ComponentPlace, componentDivisor M G β.1 β.2 = -β.2.order3 (M.red β.1 (c β.1 • G β)) := fun β => by
    rw [(g1.2.1 β).1, hBaseBound.reduceUnit β (G β) (c β.1) (hNormalize β)]
  have hTailNeg : ∀ β : S.ComponentPlace, β.2.OrderAtLeast3 (-β.2.order3 (M.red β.1 (c β.1 • G β)))
      (M.red β.1 (c β.1 • G β))⁻¹ := fun β =>
    (β.2.upperTail_iff_of_ne_zero (inv_ne_zero (hW β))).mpr (by rw [β.2.valuation_order_inv hVanishMul (hW β)])
  have hca : ∀ β : S.ComponentPlace, c β.1 • a β = (a β / G β) * (c β.1 • G β) := fun β => by
    rw [Algebra.smul_def, Algebra.smul_def]
    field_simp [hG.ne β]
  have haBound : ∀ β : S.ComponentPlace, M.v β.1 (c β.1 • a β) ≤ 1 := fun β => by
    rw [hca, map_mul, hNormalize, mul_one]
    exact (reg β _ (ha β).1).1
  have hA : ∀ β : S.ComponentPlace, β.2.OrderAtLeast3 (β.2.order3 (M.red β.1 (c β.1 • G β))) (M.red β.1 (c β.1 • a β)) :=
    fun β => by
      rw [hca, hM.addLe _ _ _ (reg β _ (ha β).1).1 (hNormalize β).le]
      simpa using β.2.bounded_mul67 hVanishMul (reg β _ (ha β).1).2 ((β.2.upperTail_iff_of_ne_zero (hW β)).mpr le_rfl)
  have hf : ∀ i, ∃ f : S.K i, ∀ P : Place5 L (S.K i),
      P.OrderAtLeast3 (n i P + S.indicatorDivisor i P - componentDivisor M G i P) (f - M.red i (c i • a ⟨i, P⟩)) := by
    intro i
    set E : Divisor2 L (S.K i) := componentDivisor M G i - n i - S.indicatorDivisor i with hE
    have hbot : riemannRochSpace2 L ((1 : ℤ) • (S.X i).K + -E) = ⊥ := by
      apply cl.weightGluing
      rw [Divisor2.degree_add3, Divisor2.degree_zsmul, Divisor2.degree_neg2, hE, Divisor2.degree_sub,
        Divisor2.degree_sub]
      have h1 : S.d i + (n i).indexWeight < (componentDivisor M G i).indexWeight := (hn i).2
      have h2 : S.d i = ((S.X i).K + S.indicatorDivisor i).indexWeight := rfl
      rw [Divisor2.degree_add3] at h2
      omega
    obtain ⟨f, hf1, hf2⟩ := (cl.diffAux L (S.K i) (S.X i) E ((n i).support ∪ (S.indicatorDivisor i).support)
      fun P => M.red i (c i • a ⟨i, P⟩)).mpr (by
        intro q hq
        have hqZero : q = 0 := by
          have h' : q ∈ riemannRochSpace2 L ((1 : ℤ) • (S.X i).K + -E) := hq
          rw [hbot] at h'
          exact (Submodule.mem_bot L).mp h'
        subst hqZero
        apply Finset.sum_eq_zero
        intro P _
        have h3 := (cl.basisData3 L (S.K i) (S.X i) P 0 0 0).1
        simp only [mul_zero, add_zero] at h3 ⊢
        linear_combination -h3)
    refine ⟨f, fun P => ?_⟩
    have hNegEq : -(E P) = n i P + S.indicatorDivisor i P - componentDivisor M G i P := by
      rw [hE]
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      ring
    by_cases hP : P ∈ (n i).support ∪ (S.indicatorDivisor i).support
    · rw [← hNegEq]
      exact hf1 P hP
    · have hnZero : n i P = 0 := by
        by_contra h0
        exact hP (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h0))
      have hWZero : S.indicatorDivisor i P = 0 := by
        by_contra h0
        exact hP (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h0))
      rw [← hNegEq]
      apply P.bounded_sub8 hVanishMul hClSpec (hf2 P hP)
      rw [hNegEq, hnZero, hWZero, zero_add, zero_sub, hOrderEq ⟨i, P⟩, neg_neg]
      exact hA ⟨i, P⟩
  choose f hf using hf
  have hlift : ∀ i, ∃ y : F, M.v i y ≤ 1 ∧ M.red i y = f i := fun i => hM.evaluate3 i (f i)
  choose y hyv hyr using hlift
  set h : S.ι → F := fun i => (c i)⁻¹ • y i with hh
  have hDivBound : ∀ β : S.ComponentPlace, ∀ x, M.v β.1 x ≤ 1 → M.v β.1 (x / (c β.1 • G β)) ≤ 1 ∧
      M.red β.1 (x / (c β.1 • G β)) = M.red β.1 x * (M.red β.1 (c β.1 • G β))⁻¹ := by
    intro β x hx
    have hi : M.v β.1 (c β.1 • G β)⁻¹ = 1 := by rw [map_inv₀, hNormalize, inv_one]
    refine ⟨by rw [map_div₀, hNormalize, div_one]; exact hx, ?_⟩
    rw [div_eq_mul_inv, hM.addLe _ _ _ hx hi.le, hBaseBound.inv _ _ (hNormalize β)]
  have hDivEq : ∀ β : S.ComponentPlace, h β.1 / G β = y β.1 / (c β.1 • G β) := fun β => by
    simp only [hh, Algebra.smul_def, map_inv₀]
    have := hc0 β
    field_simp [hG.ne β]
  have hQuotEq : ∀ β : S.ComponentPlace, (h β.1 - a β) / G β = (y β.1 - c β.1 • a β) / (c β.1 • G β) :=
    fun β => by
      simp only [hh, Algebra.smul_def, map_inv₀]
      have := hc0 β
      field_simp [hG.ne β]
  have hhDivBound : ∀ β : S.ComponentPlace, M.v β.1 (h β.1 / G β) ≤ 1 := fun β => by
    rw [hDivEq]
    exact (hDivBound β _ (hyv β.1)).1
  have hValQuot2 : ∀ β : S.ComponentPlace, M.v β.1 ((h β.1 - a β) / G β) ≤ 1 := fun β => by
    rw [sub_div]
    exact hsub _ _ _ (hhDivBound β) (reg β _ (ha β).1).1
  have key : ∀ β : S.ComponentPlace, β.2.OrderAtLeast3 (n β.1 β.2 + S.indicatorDivisor β.1 β.2)
      (M.red β.1 ((h β.1 - a β) / G β)) := fun β => by
    have hSub := hsub _ _ _ (hyv β.1) (haBound β)
    rw [hQuotEq, (hDivBound β _ hSub).2, hBaseBound.sub _ _ _ (hyv β.1) (haBound β), hyr]
    refine β.2.bounded_mono232 (le_of_eq ?_) (β.2.bounded_mul67 hVanishMul (hf β.1 β.2) (hTailNeg β))
    rw [hOrderEq β]
    ring
  have eval_eval2_aeval : ∀ (γ : S.ComponentPlace) (x z : F), M.v γ.1 x ≤ 1 → M.v γ.1 z ≤ 1 → γ.2.OrderAtLeast3 0 (M.red γ.1 z) →
      γ.2.OrderAtLeast3 1 (M.red γ.1 (x - z)) → γ.2.OrderAtLeast3 0 (M.red γ.1 x) ∧ M.ev γ x = M.ev γ z := by
    intro γ x z hx hz hxzSub h1
    have hr : M.red γ.1 x = M.red γ.1 (x - z) + M.red γ.1 z := by
      rw [← hM.mulLe _ _ _ (hsub _ _ _ hx hz) hz, sub_add_cancel]
    refine ⟨by rw [hr]; exact hClSpec _ _ γ.2 0 _ _ (γ.2.bounded_mono232 (by norm_num) h1) hxzSub, ?_⟩
    show γ.2.val (M.red γ.1 x) = γ.2.val (M.red γ.1 z)
    apply γ.2.val_eq_measure hVanishMul hClSpec cl.valZero cl.valMul
    rw [hr, add_sub_assoc]
    exact hClSpec _ _ γ.2 1 _ _ h1 (γ.2.sub_val_upperTail cl.valMul hxzSub)
  have hSubBound : ∀ (γ : S.ComponentPlace) (x z : F), M.v γ.1 x ≤ 1 → M.v γ.1 z ≤ 1 →
      γ.2.OrderAtLeast3 0 (M.red γ.1 z) → γ.2.OrderAtLeast3 0 (M.red γ.1 (x - z)) → γ.2.OrderAtLeast3 0 (M.red γ.1 x) := by
    intro γ x z hx hz hxzSub h0
    rw [← sub_add_cancel x z, hM.mulLe _ _ _ (hsub _ _ _ hx hz) hz]
    exact hClSpec _ _ γ.2 0 _ _ h0 hxzSub
  have hMemIdeal : ∀ β : S.ComponentPlace, h β.1 / G β ∈ componentPlaceValuationSubring M β := fun β => by
    rw [(hRb β).1]
    have hz := reg β _ (ha β).1
    refine ⟨hhDivBound β, hSubBound β _ _ (hhDivBound β) hz.1 hz.2 ?_⟩
    rw [← sub_div]
    refine β.2.bounded_mono232 ?_ (key β)
    have := (hn β.1).1 β.2
    have := jet_approximation_of_degree.component_coefficient_nonneg β.1 β.2
    simp only [Finsupp.coe_zero, Pi.zero_apply] at *
    omega
  have hnn : ∀ γ : S.ComponentPlace, γ ∈ S.nodeSupport2 → 1 ≤ n γ.1 γ.2 + S.indicatorDivisor γ.1 γ.2 := fun γ hγ => by
    have hc1 : S.indicatorDivisor γ.1 γ.2 = 1 := by
      rw [jet_approximation_of_degree.branchDivisor_apply]
      split_ifs with h'
      · rfl
      · exact absurd hγ h'
    have := (hn γ.1).1 γ.2
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    omega
  have hEvEq : ∀ β ∈ S.nodeSupport2, M.ev β (h β.1 / G β) = M.ev (S.other4 β) (h (S.other4 β).1 / G β) := by
    intro β hβ
    have hz := reg β _ (ha β).1
    have e1 := (eval_eval2_aeval β _ _ (hhDivBound β) hz.1 hz.2 (by
      rw [← sub_div]; exact β.2.bounded_mono232 (hnn β hβ) (key β))).2
    have hγ : S.other4 β ∈ S.nodeSupport2 := jet_approximation_of_degree.opposite_mem_branches2 hβ
    have hReg := reg (S.other4 β) _ (jet_approximation_of_degree.local_ring_swap_eq M (ha β).1)
    have hRegG := reg (S.other4 β) _ (jet_approximation_of_degree.local_ring_swap_eq M (hG.other4 β))
    have haEq : a (S.other4 β) = a β := (ha β).2
    have hFactorDiv : h (S.other4 β).1 / G β = (h (S.other4 β).1 / G (S.other4 β)) * (G (S.other4 β) / G β) := by
      field_simp [hG.ne β, hG.ne (S.other4 β)]
    have hDiffEq : h (S.other4 β).1 / G β - a β / G β =
        ((h (S.other4 β).1 - a (S.other4 β)) / G (S.other4 β)) * (G (S.other4 β) / G β) := by
      rw [haEq]
      field_simp [hG.ne β, hG.ne (S.other4 β)]
    have hx' : M.v (S.other4 β).1 (h (S.other4 β).1 / G β) ≤ 1 := by
      rw [hFactorDiv, map_mul]
      exact mul_le_one' (hhDivBound _) hRegG.1
    have e2 := (eval_eval2_aeval (S.other4 β) _ _ hx' hReg.1 hReg.2 (by
      rw [hDiffEq, hM.addLe _ _ _ (hValQuot2 _) hRegG.1]
      refine (S.other4 β).2.bounded_mono232 ?_ ((S.other4 β).2.bounded_mul67 hVanishMul (key _) hRegG.2)
      have := hnn _ hγ
      omega)).2
    have hRbSpec := ((hRb β).2.2.2 _ (ha β).1).2.1
    rw [e1, e2, hRbSpec]
  have hEmpty : DegreeExceedsGenus M G (∅ : Set S.ι) := by
    refine ⟨fun β _ h0 => by simp at h0, fun i h0 => by simp at h0, fun i _ => ?_⟩
    have := jet_approximation_of_degree.index_weight_nonneg3 (hn i).1
    have h1 := (hn i).2
    omega
  obtain ⟨-, hon⟩ := hOSpec G ∅ hG hEmpty
  obtain ⟨φ, hφ, hPhiSpec⟩ := hon h hMemIdeal hEvEq
  refine ⟨φ, hφ, fun β => ?_⟩
  have hNormEq : componentGeneratorSize M G β.1 = M.v β.1 (G β) := (g1.2.1 β).2.2.1
  have hValPos : 0 < M.v β.1 (G β) := by
    rw [pos_iff_ne_zero]
    exact (M.v β.1).ne_zero_iff.mpr (hG.ne β)
  have hlt : M.v β.1 ((φ - h β.1) / G β) < 1 := by
    rw [map_div₀, div_lt_one hValPos, ← hNormEq]
    exact hPhiSpec β.1
  have hsplit : (φ - a β) / G β = (φ - h β.1) / G β + (h β.1 - a β) / G β := by ring
  rw [hsplit, hM.mulLe _ _ _ hlt.le (hValQuot2 β), (hM.regularMem _ _ hlt.le).mpr hlt, zero_add]
  exact key β

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
