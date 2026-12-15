/- Reading edition
Shows integrality of a squared generator product at places over a component, computes the
degree of a sum of point divisors, and bounds a height by a supremum over chosen points.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.BoundedEvaluationRepresentation

open Module ValuedFunctionFields
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] {t : Ω}

theorem integral_at_place_over (hK : GaloisBasis) (hB : FunctionFieldBase L t) (X : Frame Ω F) (b : NormalizedPlace L t) {S : NodalConfiguration L}
    {M : GaussianRayAgreement Ω F S} (hM : IsPreModel b.1 M) {q : F} (hq : q ∈ X.R 2 0) {β : S.ComponentPlace} {x : Place5 Ω F}
    (hx : M.Over x β) : x.OrderAtLeast3 0 (q * M.gen X β ^ 2) := by
  by_cases hqZero7 : q = 0
  · subst hqZero7
    rw [zero_mul]
    exact Or.inl rfl
  have h := (hK.form.realize L Ω F t hB X b S M hM β 2 q).2.2.1 hqZero7 x hx
  have hL := (hK.saturated_of_lift_base.spaceMono Ω F _ q).mp hq x
  refine Or.inr ?_
  rw [show M.gen X β ^ 2 = M.gen X β ^ (2 : ℤ) by norm_num, h]
  rcases hL with h0 | h1
  · exact absurd h0 hqZero7
  · simp at h1
    omega

theorem degree_sum_single_eq_card {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (s : Finset (Place5 k K)) :
    (∑ P ∈ s, Finsupp.single P (1 : ℤ) : Divisor2 k K).indexWeight = s.card := by
  induction s using Finset.induction_on with
  | empty => simp [Divisor2.indexWeight]
  | insert P s hP ih =>
    rw [Finset.sum_insert hP, Divisor2.degree_add3, ih, Finset.card_insert_of_notMem hP]
    simp [Divisor2.indexWeight, Finsupp.sum_single_index]
    ring

theorem height_le_sup_over_points (hK : GaloisBasis) (hB : FunctionFieldBase L t) (hg : 2 ≤ genus2 Ω F) (X : Frame Ω F) (b : NormalizedPlace L t)
    {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} (hM : IsAdaptedModel X b.1 M) (T : ∀ i, Finset (Place5 L (S.K i)))
    (hT : ∀ i, ∀ P ∈ T i, (⟨i, P⟩ : S.ComponentPlace) ∉ S.nodeSupport2) (hcard : ∀ i, 2 * S.d i < (T i).card)
    (y : S.ComponentPlace → Place5 Ω F) (hy : ∀ β ∈ Finset.univ.sigma T, M.sp (y β) = β) {q : F} (hq : q ∈ X.R 2 0) :
    gaussSupNorm X 2 b.1 q ≤ (Finset.univ.sigma T).sup fun β => b.1 ((y β).val (q * M.gen X β ^ 2)) := by
  have hC := hK.saturated_of_lift_base
  have hpre := hM.pre
  have := S.pos
  set m := (Finset.univ.sigma T).sup fun β => b.1 ((y β).val (q * M.gen X β ^ 2)) with hm
  have hFormSpec := (hK.form.gaussSupNorm L Ω F t hB X b S M hpre 2 (by norm_num) q hq).2
  by_contra hlt
  rw [not_le, hFormSpec] at hlt
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => M.differentialNorm X 2 i q
  rw [hi] at hlt
  obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ (2 : ℤ))
  have hValEq : M.differentialNorm X 2 i q = b.1 c := hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [hValEq, map_zero] at hlt
    exact absurd hlt (not_lt.mpr zero_le)
  have hbc : b.1 c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  set q' := c⁻¹ • q with hMulEq10
  have hq' : q' ∈ X.R 2 0 := Submodule.smul_mem _ _ hq
  have hvf : ∀ j, M.differentialNorm X 2 j q' = (b.1 c)⁻¹ * M.differentialNorm X 2 j q := by
    intro j
    simp only [GaussianRayAgreement.differentialNorm, hMulEq10, smul_div_assoc]
    rw [hM.toIsReductionModel.val_smul3, map_inv₀]
  have hle : ∀ j, M.differentialNorm X 2 j q' ≤ 1 := by
    intro j
    rw [hvf]
    have hj := Finset.le_sup (f := fun i => M.differentialNorm X 2 i q) (Finset.mem_univ j)
    rw [hi, hValEq] at hj
    calc (b.1 c)⁻¹ * M.differentialNorm X 2 j q ≤ (b.1 c)⁻¹ * b.1 c := mul_le_mul' le_rfl hj
      _ = 1 := inv_mul_cancel₀ hbc
  have hValOne : M.differentialNorm X 2 i q' = 1 := by rw [hvf, hValEq, inv_mul_cancel₀ hbc]
  have hFormData := ((hK.form.forms2 L Ω F t hB hg X b S M hM).2.2.2.2 2 0
    (fun x hx => (hx (Finsupp.zero_apply)).elim)).1 q' hq' hle
  have hsk := hK.model.skel L S
  have hmem := ((hsk.2.2.2.2.2.1 2 (M.push 0) (M.reduceQuotientByDerivPow X 2 q')
    (fun β _ => by rw [M.push_zero]; rfl)).mp hFormData).1 i
  rw [M.push_zero, add_zero] at hmem
  have hGenNeZero : M.reduceQuotientByDerivPow X 2 q' i ≠ 0 := (hM.toIsReductionModel.val_eq_one_iff_reduce_ne_zero (hle i)).mp hValOne
  have hOrderBound : ∀ P ∈ T i, 1 - 2 * (S.X i).K P ≤ P.order3 (M.reduceQuotientByDerivPow X 2 q' i) := by
    intro P hP
    have hMemSigma : (⟨i, P⟩ : S.ComponentPlace) ∈ Finset.univ.sigma T := Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hP⟩
    have hNotMemBranch := hT i P hP
    have hEquivFix : S.other4 ⟨i, P⟩ = ⟨i, P⟩ := S.not_mem_branches_iff.mp hNotMemBranch
    have hx : M.Over (y ⟨i, P⟩) ⟨i, P⟩ := Or.inl (hy _ hMemSigma)
    obtain ⟨hv1, -, -, u, hu0, hu, -, hUnitSpec⟩ := hK.form.realize L Ω F t hB X b S M hpre ⟨i, P⟩ 2 q'
    have hPowCast : q' * M.gen X ⟨i, P⟩ ^ 2 = q' * M.gen X ⟨i, P⟩ ^ (2 : ℤ) := by norm_num
    have hMemRing : q' * M.gen X ⟨i, P⟩ ^ 2 ∈ M.CoordPolynomial ⟨i, P⟩ := by
      refine ⟨fun x' hx' => integral_at_place_over hK hB X b hpre hq' hx', ?_, ?_⟩
      · rw [hPowCast, hv1]
        exact hle _
      · rw [hEquivFix, hPowCast, hv1]
        exact hle _
    obtain ⟨hValueLeft, hValueRight⟩ := hM.value ⟨i, P⟩ _ hMemRing
    have hValLtOne : b.1 ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2)) < 1 := by
      have hreg := integral_at_place_over hK hB X b hpre hq hx
      rw [hMulEq10, smul_mul_assoc, (y ⟨i, P⟩).val_smul2 hC _ hreg, map_mul, map_inv₀]
      have hxm : b.1 ((y ⟨i, P⟩).val (q * M.gen X ⟨i, P⟩ ^ 2)) ≤ m :=
        Finset.le_sup (f := fun β => b.1 ((y β).val (q * M.gen X β ^ 2))) hMemSigma
      rw [hValEq] at hlt
      calc (b.1 c)⁻¹ * b.1 ((y ⟨i, P⟩).val (q * M.gen X ⟨i, P⟩ ^ 2)) ≤ (b.1 c)⁻¹ * m :=
            mul_le_mul' le_rfl hxm
        _ < (b.1 c)⁻¹ * b.1 c := mul_lt_mul_of_pos_left hlt (inv_pos.mpr (pos_iff_ne_zero.mpr hbc))
        _ = 1 := inv_mul_cancel₀ hbc
    have hResZero : P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2)) = 0 := by
      by_contra hNonzero
      have h1 := hValueRight _ hx
      have h2 : b.1 (algebraMap L Ω (P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2)))) = 1 := b.valuation_algebra_map_eq_one15 hNonzero
      have h3 := Valuation.map_sub b.1 ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2))
        ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2) -
          algebraMap L Ω (P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2))))
      rw [sub_sub_cancel, h2] at h3
      exact lt_irrefl _ (lt_of_le_of_lt h3 (max_lt hValLtOne h1))
    have hLeAux := hUnitSpec (hle i)
    rw [← hPowCast] at hLeAux
    change M.red i (q' * M.gen X ⟨i, P⟩ ^ 2) = M.reduceQuotientByDerivPow X 2 q' i * S.gen ⟨i, P⟩ ^ (2 : ℤ) * u at hLeAux
    rw [hLeAux] at hResZero hValueLeft
    have hgen := (hsk.2.2.1 ⟨i, P⟩)
    have hcusp : S.indicatorDivisor i P = 0 := by simp [hsk.2.1 i P, hNotMemBranch]
    have hg0 : M.reduceQuotientByDerivPow X 2 q' i * S.gen ⟨i, P⟩ ^ (2 : ℤ) * u ≠ 0 :=
      mul_ne_zero (mul_ne_zero hGenNeZero (zpow_ne_zero _ hgen.1)) hu0
    have h1 := (P.val_eq_zero_iff hC hValueLeft).mp hResZero
    rw [P.upperTail_iff_of_ne_zero hg0] at h1
    have hM' := hC.existence3 L (S.K i)
    rw [hM' P _ _ (mul_ne_zero hGenNeZero (zpow_ne_zero _ hgen.1)) hu0, hM' P _ _ hGenNeZero (zpow_ne_zero _ hgen.1),
      P.order_zpow2 hC.existence3 hgen.1] at h1
    change P.order3 u = 0 at hu
    have hGenOrder : P.order3 (S.gen ⟨i, P⟩) = (S.X i).K P + S.indicatorDivisor i P := hgen.2
    rw [hGenOrder, hcusp, hu] at h1
    omega
  have hMemSpace : M.reduceQuotientByDerivPow X 2 q' i ∈ riemannRochSpace2 L ((2 : ℤ) • (S.X i).K + (2 : ℤ) • S.indicatorDivisor i - ∑ P ∈ T i, Finsupp.single P 1) := by
    rw [hC.spaceMono L (S.K i)]
    intro P
    have hP0 := (hC.spaceMono L (S.K i) _ _).mp hmem P
    refine Or.inr ?_
    have hs : (∑ P' ∈ T i, Finsupp.single P' (1 : ℤ)) P = if P ∈ T i then 1 else 0 := by
      rw [Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hs]
    split_ifs with hP
    · have h := hOrderBound P hP
      have hcusp : S.indicatorDivisor i P = 0 := by simp [hsk.2.1 i P, hT i P hP]
      omega
    · rcases hP0 with h | h
      · exact absurd h hGenNeZero
      · simp at h
        omega
  have hDegNeg : ((2 : ℤ) • (S.X i).K + (2 : ℤ) • S.indicatorDivisor i - ∑ P ∈ T i, Finsupp.single P 1).indexWeight < 0 := by
    rw [Divisor2.degree_sub, Divisor2.degree_add3, Divisor2.degree_zsmul, Divisor2.degree_zsmul, degree_sum_single_eq_card]
    have hd : S.d i = ((S.X i).K + S.indicatorDivisor i).indexWeight := rfl
    rw [Divisor2.degree_add3] at hd
    have := hcard i
    omega
  rw [hC.weightGluing L (S.K i) _ hDegNeg] at hMemSpace
  exact hGenNeZero ((Submodule.mem_bot L).mp hMemSpace)

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.BoundedEvaluationRepresentation
