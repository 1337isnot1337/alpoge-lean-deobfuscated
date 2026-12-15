/- Reading edition
Bounds the projective area density on affine coordinate charts of a smooth complex plane
curve and integrates over maximal-coordinate regions to prove an explicit degree-linear
area upper bound.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.S.SmoothPlaneCurveFibreCardinality
import P.GeometricBounds.H.HolomorphicAreaBoundByMultiplicity

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights

open MvPolynomial MeasureTheory Matrix ComplexBranchEstimates.CurveAreaBound.HolomorphicAreaBound ComplexBranchEstimates.CurveAreaBound.PlaneCurveFibreBound

private theorem eval_smul_of_isHomogeneous {δ : ℕ} {G : CoordDual ℂ} (hG : G.IsHomogeneous δ) (c : ℂ)
    (x : Fin 3 → ℂ) : eval (c • x) G = c ^ δ * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hSupportSum : ∑ l ∈ d.support, d l = δ := by
    have := hG (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [hSupportSum]
  ring

private theorem cross_coords_and_orthogonality (x y : Fin 3 → ℂ) (i : Fin 3) :
    (x ⨯₃ y) (i + 2) = x i * y (i + 1) - x (i + 1) * y i ∧
    (x ⨯₃ y) (i + 1) = x (i + 2) * y i - x i * y (i + 2) ∧
    x i * (x ⨯₃ y) i + x (i + 1) * (x ⨯₃ y) (i + 1) + x (i + 2) * (x ⨯₃ y) (i + 2) = 0 := by
  fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;> simp [cross_apply] <;> ring

private theorem fin3_cases_shift (i l : Fin 3) : l = i ∨ l = i + 1 ∨ l = i + 2 := by
  fin_cases i <;> fin_cases l <;> decide

private theorem cross_norm_div_le_chart_derivs (x y : Fin 3 → ℂ) (i : Fin 3) (hi : x i ≠ 0)
    (hmax : ∀ l, ‖x l‖ ≤ ‖x i‖) :
    ‖x ⨯₃ y‖ ^ 2 / ‖x‖ ^ 4 ≤
      2 * ‖(y (i + 1) * x i - x (i + 1) * y i) / x i ^ 2‖ ^ 2 +
      2 * ‖(y (i + 2) * x i - x (i + 2) * y i) / x i ^ 2‖ ^ 2 := by
  obtain ⟨h2, h1, h0⟩ := cross_coords_and_orthogonality x y i
  set c := x ⨯₃ y
  have hxn : ‖x‖ = ‖x i‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hmax) (norm_le_pi_norm x i)
  have hpos : 0 < ‖x i‖ := norm_pos_iff.2 hi
  have hci : ‖c i‖ ≤ ‖c (i + 1)‖ + ‖c (i + 2)‖ := by
    have e : x i * c i = -(x (i + 1) * c (i + 1) + x (i + 2) * c (i + 2)) := by
      linear_combination h0
    have h := congrArg norm e
    rw [norm_mul, norm_neg] at h
    have : ‖x i‖ * ‖c i‖ ≤ ‖x i‖ * (‖c (i + 1)‖ + ‖c (i + 2)‖) := by
      rw [h]
      calc _ ≤ ‖x (i + 1) * c (i + 1)‖ + ‖x (i + 2) * c (i + 2)‖ := norm_add_le _ _
        _ ≤ ‖x i‖ * ‖c (i + 1)‖ + ‖x i‖ * ‖c (i + 2)‖ := by
          rw [norm_mul, norm_mul]; gcongr <;> exact hmax _
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hpos
  have hc : ‖c‖ ≤ ‖c (i + 1)‖ + ‖c (i + 2)‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
    rcases fin3_cases_shift i l with rfl | rfl | rfl
    · exact hci
    · linarith [norm_nonneg (c (i + 2))]
    · linarith [norm_nonneg (c (i + 1))]
  have e1 : ‖(y (i + 1) * x i - x (i + 1) * y i) / x i ^ 2‖ = ‖c (i + 2)‖ / ‖x i‖ ^ 2 := by
    rw [norm_div, norm_pow, h2]; congr 2; ring
  have e2 : ‖(y (i + 2) * x i - x (i + 2) * y i) / x i ^ 2‖ = ‖c (i + 1)‖ / ‖x i‖ ^ 2 := by
    rw [norm_div, norm_pow, h1, ← norm_neg (x (i + 2) * y i - x i * y (i + 2))]; congr 2; ring
  rw [e1, e2, hxn]
  have key : 2 * (‖c (i + 2)‖ / ‖x i‖ ^ 2) ^ 2 + 2 * (‖c (i + 1)‖ / ‖x i‖ ^ 2) ^ 2 =
      (2 * ‖c (i + 2)‖ ^ 2 + 2 * ‖c (i + 1)‖ ^ 2) / ‖x i‖ ^ 4 := by
    field_simp
  rw [key]
  gcongr
  have h3 : ‖c‖ ^ 2 ≤ (‖c (i + 1)‖ + ‖c (i + 2)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  nlinarith [sq_nonneg (‖c (i + 1)‖ - ‖c (i + 2)‖)]

private theorem lintegral_area_density_chart_le (hPlaneSyzygies : PlaneIntersectionAndSyzygies) {δ : ℕ} {G : CoordDual ℂ} {U S : Set ℂ}
    {X : ℂ → Fin 3 → ℂ} (hδ : 2 ≤ δ) (hG : G.IsHomogeneous δ) (hSmooth44 : DefinesSmoothPlaneCurve G) (hU : IsOpen U)
    (hX : DifferentiableOn ℂ X U)
    (hCurveInj : ∀ s ∈ U, eval (X s) G = 0 ∧ X s ≠ 0 ∧ ∀ s' ∈ U, X s ⨯₃ X s' = 0 → s = s') (i : Fin 3)
    (hS : MeasurableSet S) (hSProp3 : ∀ s ∈ S, s ∈ U ∧ ∀ l, ‖X s l‖ ≤ ‖X s i‖) :
    ∫⁻ s in S, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) ≤
      4 * (δ * ENNReal.ofReal Real.pi) := by
  have hcont : ContinuousOn X U := hX.continuousOn
  have hderiv : ∀ s ∈ U, ∀ l, HasDerivAt (fun t => X t l) (deriv X s l) s := fun s hs l =>
    hasDerivAt_pi.1 ((hX s hs).differentiableAt (hU.mem_nhds hs)).hasDerivAt l
  let V : Set ℂ := U ∩ X ⁻¹' {x | x i ≠ 0}
  have hV : IsOpen V :=
    hcont.isOpen_inter_preimage hU (isOpen_ne_fun (continuous_apply i) continuous_const)
  have hSSub : S ⊆ V := by
    intro s hs
    obtain ⟨hsU, hmax⟩ := hSProp3 s hs
    refine ⟨hsU, ?_⟩
    show X s i ≠ 0
    obtain ⟨l, hl⟩ : ∃ l, X s l ≠ 0 := by
      by_contra h
      push Not at h
      exact (hCurveInj s hsU).2.1 (funext h)
    intro h0
    have := hmax l
    rw [h0, norm_zero] at this
    exact hl (norm_le_zero_iff.1 this)
  have hquot : ∀ m : Fin 3, ∀ s ∈ V, HasDerivAt (fun t => X t m / X t i)
      ((deriv X s m * X s i - X s m * deriv X s i) / X s i ^ 2) s := fun m s hs =>
    (hderiv s hs.1 m).div (hderiv s hs.1 i) hs.2
  have hRatioDiff : ∀ m : Fin 3, DifferentiableOn ℂ (fun t => X t m / X t i) V := fun m s hs =>
    (hquot m s hs).differentiableAt.differentiableWithinAt
  have hEvalZero : ∀ s ∈ S, eval (fun l => X s l / X s i) G = 0 := by
    intro s hs
    have : (fun l => X s l / X s i) = (X s i)⁻¹ • X s := by
      funext l; simp [div_eq_inv_mul]
    rw [this, eval_smul_of_isHomogeneous hG, ((hCurveInj s (hSProp3 s hs).1).1), mul_zero]
  have hRatioEq : ∀ s ∈ S, ∀ t ∈ S, X s (i + 1) / X s i = X t (i + 1) / X t i →
      X s (i + 2) / X s i = X t (i + 2) / X t i → s = t := by
    intro s hs t ht ha hb
    have hsi : X s i ≠ 0 := (hSSub hs).2
    have hti : X t i ≠ 0 := (hSSub ht).2
    have hSmulEq : X s = (X s i / X t i) • X t := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      rcases fin3_cases_shift i l with rfl | rfl | rfl
      · field_simp
      · calc X s (i + 1) = X s i * (X s (i + 1) / X s i) := by field_simp
          _ = X s i * (X t (i + 1) / X t i) := by rw [ha]
          _ = X s i / X t i * X t (i + 1) := by ring
      · calc X s (i + 2) = X s i * (X s (i + 2) / X s i) := by field_simp
          _ = X s i * (X t (i + 2) / X t i) := by rw [hb]
          _ = X s i / X t i * X t (i + 2) := by ring
    refine ((hCurveInj s (hSProp3 s hs).1).2.2 t (hSProp3 t ht).1 ?_)
    rw [hSmulEq, map_smul, LinearMap.smul_apply, cross_self, smul_zero]
  have hDistinctCoords : ∀ (p q : Fin 3), p ≠ q → p ≠ i → q ≠ i →
      ∀ T : Finset ℂ, ↑T ⊆ S → (∀ s ∈ T, ∀ t ∈ T, X s p / X s i = X t p / X t i) →
        (∀ s ∈ T, ∀ t ∈ T, X s p / X s i = X t p / X t i → X s q / X s i = X t q / X t i →
          s = t) → T.card ≤ δ := by
    intro p q hpq hpi hDisj T hT hconst hinj
    rcases T.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
    · simp
    rw [← Finset.card_image_of_injOn (f := fun s => X s q / X s i)
      (fun s hs t ht h => hinj s hs t ht (hconst s hs t ht) h)]
    refine card_coordinate_fibre_le_degree hPlaneSyzygies hδ hG hSmooth44 hpi.symm hDisj.symm hpq (X s0 p / X s0 i) _ ?_
    intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
    have hsi : X s i ≠ 0 := (hSSub (hT hs)).2
    refine Eq.trans (congrArg (fun x => eval x G) ?_) (hEvalZero s (hT hs))
    funext l
    by_cases hli : l = i
    · subst hli; simp [hsi]
    by_cases hlEqp : l = p
    · subst hlEqp; simp [hli, hconst s0 hs0 s hs]
    have hlq : l = q := by
      have h1 : l.val ≠ i.val := fun h => hli (Fin.ext h)
      have h2 : l.val ≠ p.val := fun h => hlEqp (Fin.ext h)
      have h3 : q.val ≠ i.val := fun h => hDisj (Fin.ext h)
      have h4 : p.val ≠ q.val := fun h => hpq (Fin.ext h)
      have h5 : p.val ≠ i.val := fun h => hpi (Fin.ext h)
      have := l.isLt; have := q.isLt; have := p.isLt; have := i.isLt
      exact Fin.ext (by omega)
    subst hlq; simp [hli, hlEqp]
  have hne1 : i + 1 ≠ i := by fin_cases i <;> decide
  have hne2 : i + 2 ≠ i := by fin_cases i <;> decide
  have hIdxNe : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have hbound : ∀ m : Fin 3, ∀ s ∈ S, ‖X s m / X s i‖ ≤ 1 := fun m s hs => by
    rw [norm_div]
    exact div_le_one_of_le₀ ((hSProp3 s hs).2 m) (norm_nonneg _)
  have hA := lintegral_deriv_sq_le_mul_pi hV (hRatioDiff (i + 1)) (hS) hSSub (hbound (i + 1))
    (fun T hT hc => hDistinctCoords (i + 1) (i + 2) hIdxNe hne1 hne2 T hT hc
      (fun s hs t ht ha hb => hRatioEq s (hT hs) t (hT ht) ha hb))
  have hB := lintegral_deriv_sq_le_mul_pi hV (hRatioDiff (i + 2)) (hS) hSSub (hbound (i + 2))
    (fun T hT hc => hDistinctCoords (i + 2) (i + 1) hIdxNe.symm hne2 hne1 T hT hc
      (fun s hs t ht hb ha => hRatioEq s (hT hs) t (hT ht) ha hb))
  have hCurvBound : ∀ s ∈ S, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) ≤
      2 * ENNReal.ofReal (‖deriv (fun t => X t (i + 1) / X t i) s‖ ^ 2) +
      2 * ENNReal.ofReal (‖deriv (fun t => X t (i + 2) / X t i) s‖ ^ 2) := by
    intro s hs
    rw [(hquot (i + 1) s (hSSub hs)).deriv, (hquot (i + 2) s (hSSub hs)).deriv,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (cross_norm_div_le_chart_derivs _ _ i (hSSub hs).2 (hSProp3 s hs).2)
  have hmeas : ∀ m : Fin 3, Measurable fun s =>
      ENNReal.ofReal (‖deriv (fun t => X t m / X t i) s‖ ^ 2) := fun m =>
    ((measurable_deriv _).norm.pow_const 2).ennreal_ofReal
  calc ∫⁻ s in S, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4)
      ≤ ∫⁻ s in S, (2 * ENNReal.ofReal (‖deriv (fun t => X t (i + 1) / X t i) s‖ ^ 2) +
          2 * ENNReal.ofReal (‖deriv (fun t => X t (i + 2) / X t i) s‖ ^ 2)) :=
        lintegral_mono_ae ((ae_restrict_iff' (hS)).2 (Filter.Eventually.of_forall hCurvBound))
    _ = 2 * (∫⁻ s in S, ENNReal.ofReal (‖deriv (fun t => X t (i + 1) / X t i) s‖ ^ 2)) +
          2 * ∫⁻ s in S, ENNReal.ofReal (‖deriv (fun t => X t (i + 2) / X t i) s‖ ^ 2) := by
        rw [lintegral_add_left ((hmeas (i + 1)).const_mul 2), lintegral_const_mul _ (hmeas _),
          lintegral_const_mul _ (hmeas _)]
    _ ≤ 2 * (δ * ENNReal.ofReal Real.pi) + 2 * (δ * ENNReal.ofReal Real.pi) := by
        gcongr
    _ = 4 * (δ * ENNReal.ofReal Real.pi) := by ring

theorem curve_area_bound_proof : CurveAreaBoundReduction := by
  intro hPlaneSyzygies δ G U X hδ hG hSmooth44 hU hX hCurveInj
  have hcont : ContinuousOn X U := hX.continuousOn
  let R : Fin 3 → Set ℂ := fun i => U \ (U ∩ X ⁻¹' {x | ∃ l, ‖x i‖ < ‖x l‖})
  have hMeasurableR : ∀ i, MeasurableSet (R i) := fun i =>
    hU.measurableSet.diff (hcont.isOpen_inter_preimage hU (by
      simp only [Set.ofPred_exists]
      exact isOpen_iUnion fun l => isOpen_lt (continuous_apply i).norm
        (continuous_apply l).norm)).measurableSet
  have hMemR : ∀ i s, s ∈ R i ↔ s ∈ U ∧ ∀ l, ‖X s l‖ ≤ ‖X s i‖ := by
    intro i s
    simp only [R, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_and,
      not_exists, not_lt]
    exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
  have hcover : U ⊆ ⋃ i, R i := fun s hs => by
    obtain ⟨i, hi⟩ := Finite.exists_max (fun l => ‖X s l‖)
    exact Set.mem_iUnion.2 ⟨i, (hMemR i s).2 ⟨hs, hi⟩⟩
  have hIntegralBound12 : ∀ i, ∫⁻ s in R i, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) ≤
      4 * (δ * ENNReal.ofReal Real.pi) := fun i =>
    lintegral_area_density_chart_le hPlaneSyzygies hδ hG hSmooth44 hU hX hCurveInj i (hMeasurableR i) fun s hs => (hMemR i s).1 hs
  have hpi : ENNReal.ofReal Real.pi ≤ 4 := by
    rw [show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num]
    exact ENNReal.ofReal_le_ofReal Real.pi_le_four
  calc ∫⁻ s in U, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4)
      ≤ ∫⁻ s in ⋃ i, R i, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) :=
        lintegral_mono_set hcover
    _ ≤ ∑' i, ∫⁻ s in R i, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) :=
        lintegral_iUnion_le _ _
    _ = ∑ i, ∫⁻ s in R i, ENNReal.ofReal (‖X s ⨯₃ deriv X s‖ ^ 2 / ‖X s‖ ^ 4) := tsum_fintype _
    _ ≤ ∑ _i : Fin 3, 4 * (δ * ENNReal.ofReal Real.pi) := Finset.sum_le_sum fun i _ => hIntegralBound12 i
    _ ≤ 3 * (4 * (δ * 4)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        gcongr
        norm_num
    _ ≤ 100 * δ := by
        rw [show (3 : ENNReal) * (4 * (δ * 4)) = 48 * δ by ring]
        gcongr
        norm_num

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
