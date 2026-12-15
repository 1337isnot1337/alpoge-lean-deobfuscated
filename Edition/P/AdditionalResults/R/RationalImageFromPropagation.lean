/- Reading edition
Builds local Eisenstein-type solutions and Möbius transfer of curves, then uses analytic
relation propagation to show two algebraically related differential j-solutions are
modularly related with level bounded by the degree.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveModularRelationAssembly
import P.AdditionalResults.A.AnalyticRelationPropagation
import P.AdditionalResults.E.EisensteinChainRuleIdentities
import P.AdditionalResults.M.ModularPolynomialExistence
import P.AdditionalResults.J.JFunctionAnalyticCurveRelations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations.A

open Filter Topology MvPolynomial ModularFiniteness

theorem exists_local_uniformization_of_ramanujan (y : Fin 4 → ℂ) (hQ : y 2 ≠ 0) (hR : y 3 ≠ 0) (h : y 2 ^ 3 ≠ y 3 ^ 2) :
    ∃ (z : ℂ → ℂ) (Y : ℂ → Fin 4 → ℂ) (a b c d : ℂ), Y (y 0) = y ∧ a * d - b * c ≠ 0 ∧ ∀ᶠ T in 𝓝 (y 0),
      0 < (z T).im ∧ DifferentiableAt ℂ z T ∧ (∀ e, HasDerivAt (fun u => Y u e) (ramanujanVectorField (Y T) e) T) ∧ Y T 0 = T ∧
      jComplex (z T) = 1728 * Y T 2 ^ 3 / (Y T 2 ^ 3 - Y T 3 ^ 2) ∧ c * z T + d ≠ 0 ∧ T * (c * z T + d) = a * z T + b := by
  obtain ⟨τ, hτ⟩ := ModularUnlikelyIntersections.J.siegel_action_properties (1728 * y 2 ^ 3 / (y 2 ^ 3 - y 3 ^ 2))
  have hp : 0 < (τ : ℂ).im := τ.im_pos
  obtain ⟨hDenomNonzero, hRatioEq⟩ := jInvariant_eq_eisenstein_ratio hp
  rw [show jComplex τ = _ from (dif_pos hp).trans hτ, div_eq_div_iff (sub_ne_zero.2 h) hDenomNonzero] at hRatioEq
  generalize (τ : ℂ) = p at hp hDenomNonzero hRatioEq
  have hCubeSquareEq : y 2 ^ 3 * conicParam p 3 ^ 2 = y 3 ^ 2 * conicParam p 2 ^ 3 := by linear_combination (-1 / 1728) * hRatioEq
  have hParamThreeNonzero : conicParam p 3 ≠ 0 := fun h0 => hDenomNonzero (by
    rw [h0, zero_pow two_ne_zero, mul_zero] at hCubeSquareEq
    rw [h0, (mul_eq_zero.1 hCubeSquareEq.symm).resolve_left (pow_ne_zero _ hR)]; simp)
  have h4 : conicParam p 2 ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 3 hQ) (pow_ne_zero 2 hParamThreeNonzero) (by rw [hCubeSquareEq, h0]; simp)
  obtain ⟨w, hWNonzero, hWSqParamTwo, hWCubeParamThree⟩ : ∃ w : ℂ, w ≠ 0 ∧ w ^ 2 * conicParam p 2 = y 2 ∧ w ^ 3 * conicParam p 3 = y 3 := by
    refine ⟨y 3 * conicParam p 2 / (y 2 * conicParam p 3), div_ne_zero (mul_ne_zero hR h4) (mul_ne_zero hQ hParamThreeNonzero), ?_, ?_⟩
    · field_simp
      linear_combination -hCubeSquareEq
    · field_simp
      linear_combination -hCubeSquareEq
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = 2 * Real.pi * Complex.I / 12 := ⟨_, rfl⟩
  have hKappaNonzero : κ ≠ 0 := by simp [hκ]
  obtain ⟨e, he⟩ : ∃ e, e = y 1 - w * conicParam p 1 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ → ℂ, ρ = fun T => (1 - e * (T - y 0))⁻¹ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ → ℂ, z = fun T => p + w / κ * ((T - y 0) * ρ T) := ⟨_, rfl⟩
  have hRhoAtYZero : ρ (y 0) = 1 := by simp [hρ]
  have z0 : z (y 0) = p := by simp [hz]
  have h1 : ∀ᶠ T in 𝓝 (y 0), ρ T * (1 - e * (T - y 0)) = 1 ∧ HasDerivAt ρ (e * ρ T ^ 2) T ∧
      HasDerivAt z (w / κ * ρ T ^ 2) T := by
    filter_upwards [(show ContinuousAt (fun T => 1 - e * (T - y 0)) (y 0) by fun_prop).eventually_ne
      (y := 0) (by simp)] with T hT
    have k1_2 : ρ T * (1 - e * (T - y 0)) = 1 := by rw [hρ]; exact inv_mul_cancel₀ hT
    have k2 : HasDerivAt ρ (e * ρ T ^ 2) T := by
      rw [hρ]
      refine (((((hasDerivAt_id' T).sub_const (y 0)).const_mul e).const_sub 1).fun_inv hT).congr_deriv ?_
      field_simp
    refine ⟨k1_2, k2, ?_⟩
    rw [hz]
    refine (((((hasDerivAt_id' T).sub_const (y 0)).fun_mul k2).const_mul (w / κ)).const_add p).congr_deriv ?_
    linear_combination (-(w / κ) * ρ T) * k1_2
  refine ⟨z, fun T => ![T, w * ρ T ^ 2 * conicParam (z T) 1 + e * ρ T, (w * ρ T ^ 2) ^ 2 * conicParam (z T) 2,
    (w * ρ T ^ 2) ^ 3 * conicParam (z T) 3], κ * (1 + e * y 0), y 0 * w - κ * p * (1 + e * y 0), e * κ, w - e * κ * p,
    funext fun i => by fin_cases i <;> simp [hRhoAtYZero, z0, he, hWSqParamTwo, hWCubeParamThree], fun h0 => mul_ne_zero hKappaNonzero hWNonzero (by
      linear_combination h0), ?_⟩
  filter_upwards [h1, h1.self_of_nhds.2.2.continuousAt.eventually
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (show 0 < (z _).im from z0 ▸ hp))] with T ⟨k1_2, k2, hEvalBound11⟩ hPowEq19
  have hParamDeriv : ∀ i, HasDerivAt (fun u => conicParam (z u) i) (ramanujanVectorField (conicParam (z T)) i * (w * ρ T ^ 2)) T := fun i =>
    ((hasDerivAt_eisensteinVector2 hPowEq19 i).comp T hEvalBound11).congr_deriv (by rw [← hκ]; field_simp)
  have hScaledRhoSqDeriv := (k2.fun_pow 2).const_mul w
  have hWRhoNonzero : w * ρ T ≠ 0 := mul_ne_zero hWNonzero (left_ne_zero_of_mul_eq_one k1_2)
  have hKappaMulDiff : κ * (z T - p) = w * ((T - y 0) * ρ T) := by rw [hz]; field_simp; ring
  refine ⟨hPowEq19, hEvalBound11.differentiableAt, fun i => ?_, rfl, ?_, fun h0 => hWRhoNonzero ?_, ?_⟩
  · fin_cases i
    · exact hasDerivAt_id' T
    · exact ((hScaledRhoSqDeriv.fun_mul (hParamDeriv 1)).fun_add (k2.const_mul e)).congr_deriv (by simp [ramanujanVectorField]; ring)
    · exact ((hScaledRhoSqDeriv.fun_pow 2).fun_mul (hParamDeriv 2)).congr_deriv (by simp [ramanujanVectorField]; ring)
    · exact ((hScaledRhoSqDeriv.fun_pow 3).fun_mul (hParamDeriv 3)).congr_deriv (by simp [ramanujanVectorField]; ring)
  · have hWRhoSqNonzero := mul_ne_zero hWRhoNonzero (left_ne_zero_of_mul_eq_one k1_2)
    rw [(jInvariant_eq_eisenstein_ratio hPowEq19).2, ← mul_div_mul_left _ _ (pow_ne_zero 6 hWRhoSqNonzero)]
    congr 1 <;> simp <;> ring
  · linear_combination h0 - e * hKappaMulDiff + w * k1_2
  · linear_combination (e * T - 1 - e * y 0) * hKappaMulDiff - w * (T - y 0) * k1_2

theorem mobius_action (a b c d : Fin 2 → ℂ) (h : ∀ i, a i * d i - b i * c i ≠ 0) (H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) :
    ∃ H' : MvPolynomial (Fin 2) ℂ, H' ≠ 0 ∧ ∀ z T : Fin 2 → ℂ, (∀ i, T i * (c i * z i + d i) = a i * z i + b i) →
      eval T H = 0 → eval z H' = 0 := by
  have key : ∀ H : MvPolynomial (Fin 2) ℂ, ∃ (n : ℕ) (H' : MvPolynomial (Fin 2) ℂ), ∀ z T : Fin 2 → ℂ,
      (∀ i, T i * (c i * z i + d i) = a i * z i + b i) → eval z H' = (∏ i, (c i * z i + d i)) ^ n * eval T H := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C u => exact ⟨0, C u, by simp⟩
    | add p q hp hq =>
      obtain ⟨n, p', hp⟩ := hp
      obtain ⟨m, q', hq⟩ := hq
      refine ⟨n + m, p' * (∏ i, (C (c i) * X i + C (d i))) ^ m + q' * (∏ i, (C (c i) * X i + C (d i))) ^ n,
        fun z T e => ?_⟩
      simp only [map_add, map_mul, map_pow, map_prod, eval_C, eval_X, hp z T e, hq z T e]
      ring
    | mul_X p k hp =>
      obtain ⟨n, p', hp⟩ := hp
      refine ⟨n + 1, p' * ((C (a k) * X k + C (b k)) * ∏ i ∈ Finset.univ.erase k, (C (c i) * X i + C (d i))),
        fun z T e => ?_⟩
      simp only [map_add, map_mul, map_prod, eval_C, eval_X, hp z T e, ← e k]
      rw [mul_assoc (T k), Finset.mul_prod_erase _ (fun i => c i * z i + d i) (Finset.mem_univ k)]
      ring
  obtain ⟨n, H', k⟩ := key H
  refine ⟨H', fun h0 => hH (funext_set (fun i => {a i / c i}ᶜ)
    (fun i => (Set.finite_singleton _).infinite_compl) fun T hT => ?_), fun z T e h0 => by rw [k z T e, h0, mul_zero]⟩
  have h1 : ∀ i, a i - c i * T i ≠ 0 := fun i h2 => by
    by_cases hc : c i = 0
    · exact h i (by linear_combination d i * h2 + (d i * T i - b i) * hc)
    · exact hT i trivial (by rw [Set.mem_singleton_iff, eq_div_iff hc]; linear_combination -h2)
  have h2 := k (fun i => (d i * T i - b i) / (a i - c i * T i)) T fun i => by
    linear_combination -div_mul_cancel₀ (d i * T i - b i) (h1 i)
  rw [h0, map_zero] at h2
  refine ((mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ h3 => h i ?_))).trans
    (map_zero _).symm
  linear_combination (a i - c i * T i) * h3 - c i * div_mul_cancel₀ (d i * T i - b i) (h1 i)

theorem exists_modular_relation_of_algebraic_dependence (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin 2 → ℂ) (H G : MvPolynomial (Fin 2) C)
    (h : ∀ i, D (t i) ≠ 0 ∧ SatisfiesRamanujanSystem D (t i) (P i) (Q i) (R i)) (h1 : D (t 0) = 1) (hH : H ≠ 0) (hG : G ≠ 0)
    (hHVanish : aeval t H = 0) (hGVanish2 : aeval (jInvariantFromQR Q R) G = 0) : ∃ N ≤ G.totalDegree, ModularUnlikelyIntersections.IsModularRelated N (jInvariantFromQR Q R 0) (jInvariantFromQR Q R 1) := by
  have ind : AlgebraicIndependent C fun i : ({0} : Finset (Fin 2)) => t i :=
    algebraicIndependent_of_pderiv_vanishing _ Empty.elim (fun a => a.elim) algebraicIndependent_empty_type fun F hF i _ => by
      have := derivation_aeval_chain3 D (fun i : ({0} : Finset (Fin 2)) => t i) F
      rw [hF, map_zero, Fintype.sum_subsingleton _ i] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (h i).1
  have dep : ¬ AlgebraicIndependent C t := fun hi => hH (algebraicIndependent_iff.1 hi H hHVanish)
  obtain ⟨F, hFEvalZero, hPDerivEvalNonzero⟩ : ∃ F : MvPolynomial (Fin 2) C, aeval t F = 0 ∧ aeval t (pderiv 1 F) ≠ 0 := by
    by_contra! hc
    refine dep (algebraicIndependent_of_pderiv_vanishing t _ Subtype.val_injective ind fun F hF i hi => ?_)
    fin_cases i
    · exact absurd ⟨⟨0, by simp⟩, rfl⟩ hi
    · exact hc F hF
  obtain ⟨θ, hThetaInit, hThetaCondition, hThetaRelation⟩ := exists_analytic_parametrization t {0} ind (fun i => by
    fin_cases i
    · exact isAlgebraic_algebraMap (⟨t 0, IntermediateField.subset_adjoin _ _ ⟨⟨0, by simp⟩, rfl⟩⟩ :
        IntermediateField.adjoin C (Set.range fun i : ({0} : Finset (Fin 2)) => t i))
    · refine IntermediateField.isAlgebraic_adjoin_iff.2 (by_contra fun ht => dep ?_)
      convert ((ind.option_iff_transcendental (t 1)).2 ht).comp ![some ⟨0, by simp⟩, none] (by decide) using 1
      exact funext fun k => by fin_cases k <;> rfl) (fun i u => t i + u) fun i => ⟨by fun_prop, by simp⟩
  have hQ : ∀ i, Q i ≠ 0 := fun i h0 => by
    obtain ⟨a, b, -, c, -⟩ := h i
    rw [h0] at b c
    rw [map_zero, zero_eq_mul, or_iff_right a] at c
    exact b (by rw [show R i = 0 by linear_combination (-1 / 4) * c]; simp)
  have hR : ∀ i, R i ≠ 0 := fun i h0 => by
    obtain ⟨a, -, -, -, c⟩ := h i
    rw [h0, map_zero, zero_eq_mul, or_iff_right a] at c
    exact pow_ne_zero 2 (hQ i) (by linear_combination (-1 / 6) * c)
  choose z Y a b c d s1 s2 hNbhd using fun i => exists_local_uniformization_of_ramanujan ![t i, P i, Q i, R i] (hQ i) (hR i) (h i).2.1
  have ev := fun i => (show Tendsto (θ i) (𝓝 0) (𝓝 (t i)) from (hThetaInit i).2 ▸ (hThetaInit i).1.continuousAt).eventually (hNbhd i)
  have hAnalytic2 := fun i => (hThetaInit i).1.eventually_analyticAt
  have hThetaZeroEqT : (fun i => θ i 0) = t := funext fun i => (hThetaInit i).2
  let f : Fin 2 × Fin 4 → ℂ → ℂ := fun p u => Y p.1 (θ p.1 u) p.2
  have hYThetaZero : ∀ i, Y i (θ i 0) = ![t i, P i, Q i, R i] := fun i => by rw [(hThetaInit i).2]; exact s1 i
  have fd : ∀ p, ∀ᶠ u in 𝓝 (0 : ℂ), HasDerivAt (f p) (ramanujanVectorField (Y p.1 (θ p.1 u)) p.2 * deriv (θ p.1) u) u := fun p => by
    filter_upwards [ev p.1, hAnalytic2 p.1] with u k1_2 k2 using (k1_2.2.2.1 p.2).comp u k2.differentiableAt.hasDerivAt
  have fa : ∀ p, AnalyticAt ℂ (f p) 0 := fun p =>
    Complex.analyticAt_iff_eventually_differentiableAt.2 ((fd p).mono fun _ k => k.differentiableAt)
  have hThetaSupported : ∀ i, Support2 C f (θ i) := fun i => (Support2.gen (i, 0)).congr ((ev i).mono fun _ k => k.2.2.2.1)
  have d0 : deriv (θ 0) =ᶠ[𝓝 0] fun _ => 1 := (hThetaCondition ⟨0, by simp⟩).deriv.mono fun u k => by simpa using k
  have hPDerivSupported := Support2.aeval hThetaSupported (pderiv 1 F)
  have d1 : ∀ᶠ u in 𝓝 (0 : ℂ), aeval (fun i => θ i u) (pderiv 0 F) + aeval (fun i => θ i u) (pderiv 1 F) *
      deriv (θ 1) u = 0 := by
    filter_upwards [d0, eventually_all.2 hAnalytic2, (hThetaRelation F hFEvalZero).eventually_nhds] with u k1_2 k2 hEvalBound11
    simpa [k1_2] using sum_pderiv_mul_deriv_eq_zero (fun i => (k2 i).differentiableAt.hasDerivAt) hEvalBound11
  have hDerivEqAndSupported : ∀ i, D (t i) = deriv (θ i) 0 ∧ Support2 C f (deriv (θ i)) := Fin.forall_fin_two.2
    ⟨⟨h1.trans d0.self_of_nhds.symm, (Support2.natCast2 1).congr (d0.mono fun u k => by simp [k])⟩, by
      have k1_2 := derivation_aeval_chain3 D t F
      have k2 := d1.self_of_nhds
      rw [hFEvalZero, map_zero, Fin.sum_univ_two, h1] at k1_2
      rw [hThetaZeroEqT] at k2
      exact mul_left_cancel₀ hPDerivEvalNonzero (by linear_combination -k1_2 - k2),
    ((Support2.aeval hThetaSupported (pderiv 0 F)).neg2.mul (hPDerivSupported.inv (hThetaZeroEqT ▸ hPDerivEvalNonzero))).congr (by
      filter_upwards [d1, (hPDerivSupported.hAnalytic2 fa).continuousAt.eventually_ne (hThetaZeroEqT ▸ hPDerivEvalNonzero)] with u k1_2 k2
      rw [mul_inv_eq_iff_eq_mul₀ k2]
      linear_combination -k1_2)⟩
  have hf : ∀ p, AnalyticAt ℂ (f p) 0 ∧ D (f p 0) = deriv (f p) 0 ∧ Support2 C f (deriv (f p)) := by
    rintro ⟨i, e⟩
    refine ⟨fa _, ?_, (Support2.mul (g := fun u => ramanujanVectorField (Y i (θ i u)) e) ?_ (hDerivEqAndSupported i).2).congr
      ((fd (i, e)).mono fun u k => k.deriv.symm)⟩
    · rw [(fd (i, e)).self_of_nhds.deriv, ← (hDerivEqAndSupported i).1]
      obtain ⟨-, -, r1, r2, hPowLe45⟩ := h i
      simp only [f, hYThetaZero]
      fin_cases e <;> simp [ramanujanVectorField, r1, r2, hPowLe45, mul_comm]
    · have g1 := Support2.gen (C := C) (f := f) (i, 1)
      have g2 := Support2.gen (C := C) (f := f) (i, 2)
      have hGeneratorSupported := Support2.gen (C := C) (f := f) (i, 3)
      fin_cases e
      · exact (Support2.natCast2 1).congr (Eventually.of_forall fun u => by simp [ramanujanVectorField])
      · exact (g1.pow 2).sub2 g2
      · exact (Support2.natCast2 4).mul ((g1.mul g2).sub2 hGeneratorSupported)
      · exact (Support2.natCast2 6).mul ((g1.mul hGeneratorSupported).sub2 (g2.pow 2))
  have x0 : ∀ i, jComplex (z i (θ i 0)) = jInvariantFromQR Q R i := fun i => by rw [(ev i).self_of_nhds.2.2.2.2.1, hYThetaZero]; rfl
  have hCompositeSupported : ∀ i, Support2 C f fun u => jComplex (z i (θ i u)) := fun i =>
    (((Support2.natCast2 1728).mul ((Support2.gen (i, 2)).pow 3)).mul ((((Support2.gen (i, 2)).pow 3).sub2 ((Support2.gen (i, 3)).pow 2)).inv
      (by simpa [f, hYThetaZero, sub_eq_zero] using (h i).2.1))).congr ((ev i).mono fun u k => k.2.2.2.2.1.symm)
  have hZThetaAnalyticAt : ∀ i, AnalyticAt ℂ (fun u => z i (θ i u)) 0 := fun i => Complex.analyticAt_iff_eventually_differentiableAt.2 (by
    filter_upwards [ev i, hAnalytic2 i] with u k1_2 k2 using k1_2.2.1.comp u k2.differentiableAt)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_all.2 fun i => (ev i).and
    ((hZThetaAnalyticAt i).eventually_analyticAt.and ((hCompositeSupported i).hAnalytic2 fa).eventually_analyticAt)).and ((hThetaRelation H hHVanish).and
      ((Support2.aeval hCompositeSupported G).topPath D hf (by simpa only [x0] using hGVanish2))))
  have hZThetaAnalyticOn : ∀ i, AnalyticOnNhd ℂ (fun u => z i (θ i u)) (Metric.ball 0 δ) := fun i u hu => ((hb u hu).1 i).2.1
  have inj := map_injective (σ := Fin 2) (algebraMap C ℂ) (algebraMap C ℂ).injective
  obtain ⟨H', k1_2, k2⟩ := mobius_action a b c d s2 (map (algebraMap C ℂ) H) ((map_ne_zero_iff _ inj).2 hH)
  have hMapsNonconstant : ∀ i, ∃ s s', (ModularZilberPink.LocalCharts.arithmetic_action_preserves_curve hδ _ (hZThetaAnalyticOn i)).1 s ≠ (ModularZilberPink.LocalCharts.arithmetic_action_preserves_curve hδ _ (hZThetaAnalyticOn i)).1 s' := fun i => by
    by_contra! hc
    obtain ⟨v, hEventuallyConstant⟩ : ∃ v, ∀ᶠ u in 𝓝 (0 : ℂ), z i (θ i u) = v :=
      ⟨_, (ModularZilberPink.LocalCharts.const_on_segment_iff_eventually_const hδ _ (hZThetaAnalyticOn i) (z i (θ i ((δ * (1 / 2 : ℝ) : ℝ) : ℂ)))).1 fun s => by
        simpa [ModularZilberPink.LocalCharts.arithmetic_action_preserves_curve] using hc s ⟨1 / 2, by norm_num⟩⟩
    refine (h i).1 ((hDerivEqAndSupported i).1.trans ((hasDerivAt_const 0 ((a i * v + b i) / (c i * v + d i))).congr_of_eventuallyEq
      ?_).deriv)
    filter_upwards [hEventuallyConstant, ev i] with u hEvalBound11 hPowEq19
    rw [← hEvalBound11]
    exact eq_div_of_mul_eq hPowEq19.2.2.2.2.2.1 hPowEq19.2.2.2.2.2.2
  have hm := fun s : Z.OpenUnitInterval => hb _ (ModularZilberPink.LocalCharts.ofReal_mul_mem_ball hδ s.2)
  have e2 : ∀ v : Fin 2 → ℂ, ![v 0, v 1] = v := fun v => funext fun k => by fin_cases k <;> rfl
  obtain ⟨N, n1, hNRelation⟩ := Z.modular_relation_of_countable_zeros Z.GermAnalyticFoundations.analytic_zeros_countable_holds _ _ (ModularZilberPink.LocalCharts.arithmetic_action_preserves_curve hδ _ (hZThetaAnalyticOn 0)).2 (ModularZilberPink.LocalCharts.arithmetic_action_preserves_curve hδ _ (hZThetaAnalyticOn 1)).2
    (fun s => ((hm s).1 0).1.1) (fun s => ((hm s).1 1).1.1) (hMapsNonconstant 0) (hMapsNonconstant 1) H' (map (algebraMap C ℂ) G) k1_2
    ((map_ne_zero_iff _ inj).2 hG) (fun s => (congrArg (eval · H') (e2 fun i => z i (θ i _))).trans
      (k2 _ _ (fun i => ((hm s).1 i).1.2.2.2.2.2.2) ((eval_map ..).trans (hm s).2.1)))
    fun s => (congrArg (eval · _) (e2 fun i => jComplex (z i (θ i _)))).trans ((eval_map ..).trans (hm s).2.2)
  obtain ⟨Φ, -, hΦ⟩ := modular_polynomial_exists N (Nat.pos_of_ne_zero fun h0 =>
    ModularUnlikelyIntersections.not_isModularRelated_zero _ _ (h0 ▸ hNRelation ⟨1 / 2, by norm_num⟩))
  refine ⟨N, n1.trans ((degreeOf_le_totalDegree _ _).trans (Finset.sup_mono (support_map_subset _ _))), (hΦ _ _).1 ?_⟩
  have hEvalBound11 := (ModularZilberPink.LocalCharts.const_on_segment_iff_eventually_const hδ (fun u => aeval (fun i => jComplex (z i (θ i u))) Φ) (fun u hu =>
    Z.GenericPoints.analyticAt_aeval _ u (fun i => ((hb u hu).1 i).2.2) Φ) 0).1 fun s =>
      (congrArg (aeval · Φ) (e2 _).symm).trans ((hΦ _ _).2 (hNRelation s))
  simpa only [x0, e2] using hEvalBound11.self_of_nhds

end EffectiveModularRelations.A

theorem EffectiveModularRelations.rationalImageBound_of_propagation : EffectiveModularRelations.AnalyticRelationPropagation → EffectiveModularRelations.RationalImageAndCanonicalHeightBound := by
  intro _ C D t P Q R H G h
  refine EffectiveModularRelations.A.exists_modular_relation_of_algebraic_dependence C ((D (t 0))⁻¹ • D) t P Q R H G (fun i => ?_) (inv_mul_cancel₀ (h 0).1)
  obtain ⟨a, b, r1, r2, hPowLe45⟩ := h i
  refine ⟨mul_ne_zero (inv_ne_zero (h 0).1) a, b, ?_, ?_, ?_⟩ <;>
    simp only [Derivation.smul_apply, smul_eq_mul, r1, r2, hPowLe45, mul_assoc]
