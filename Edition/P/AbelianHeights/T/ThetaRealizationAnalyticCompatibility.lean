/- Reading edition
Derives analytic product compatibility from a Siegel-space realization hypothesis, shows
algebraic relations of lifted elements hold eventually near the boundary, and assembles
these into a transfer theorem for level structures.
-/

module
public import P.AbelianHeights.C.ConstantFunctionsRationalityReduction
import P.AbelianHeights.T.ThetaFunctionFieldRealization
import P.AbelianHeights.A.AnalyticThetaPolynomialEvaluation
import P.AbelianHeights.T.ThetaSeriesAnalyticExpansion
import P.AbelianHeights.A.AnalyticZeroSetsAreNull

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory Filter ThetaFunctionField

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F}

private theorem productCompatible_of_siegel (hτ : sourceSiegel τ) (hρ : isThetaRealization L i τ M F ρ) :
    AnalyticThetaCone i τ ρ where
  cone := hρ
  differentiable c := differentiableOn_univ.1 (analyticOnNhd_theta_series2 g M τ hτ c).differentiableOn
  aeEvalNe Q hQ :=
    theta_poly_analytic_consequence analyticOnNhd_theta_series2 analytic_zero_set_null g M τ hτ L i Q hQ

private theorem analytic_on_nhd_theta_polynomial_eval (hτ : sourceSiegel τ) (P : MvPolynomial (ThetaCharacteristic g M) L) :
    AnalyticOnNhd ℂ (thetaPolynomialEval2 i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : thetaPolynomialEval2 i τ (C a : MvPolynomial (ThetaCharacteristic g M) L) = fun _ => i a :=
      funext fun z => thetaPolyFun_C a z
    rw [h]
    exact analyticOnNhd_const
  | add p q hp hq =>
    have h : thetaPolynomialEval2 i τ (p + q) = fun z => thetaPolynomialEval2 i τ p z + thetaPolynomialEval2 i τ q z :=
      funext fun z => thetaPolyFun_add p q z
    rw [h]
    exact fun z hz => (hp z hz).add (hq z hz)
  | mul_X p c hp =>
    have h : thetaPolynomialEval2 i τ (p * X c) = fun z => thetaPolynomialEval2 i τ p z * thetaSeries M τ z c := by
      funext z
      rw [thetaPolyFun_mul]
      simp [thetaPolynomialEval2, evalThetaPolynomial]
    rw [h]
    exact fun z hz => (hp z hz).mul (analyticOnNhd_theta_series2 g M τ hτ c z hz)

private theorem eventually_eval_eq_zero_of_aeval {hM : 0 < M} (hS : AnalyticThetaCone i τ ρ)
    (k : thetaFunctionField hM ρ) (p : Polynomial L) (hp : Polynomial.aeval k p = 0) :
    ∀ᶠ z in conullOpenFilter g, Polynomial.eval (realizeSubfieldElement i τ k z) (p.map i) = 0 := by
  set n := p.natDegree + 1
  have hEventually : ∀ᶠ z in conullOpenFilter g, ∀ j ∈ Finset.range n,
      realizeSubfieldElement i τ (p.coeff j • k ^ j) z = i (p.coeff j) * realizeSubfieldElement i τ k z ^ j := by
    refine (eventually_all_finset _).2 fun j _ => ?_
    filter_upwards [eventually_realize_mul hS (algebraMap L (thetaFunctionField hM ρ) (p.coeff j)) (k ^ j),
      eventually_realize_algebraMap hS (p.coeff j), eventually_realize_pow hS k j] with z h1 h2 h3
    rw [Algebra.smul_def, h1, h2, h3]
  filter_upwards [hEventually, eventually_realize_sum hS (Finset.range n) (fun j => p.coeff j • k ^ j),
    eventually_realize_algebraMap hS (0 : L)] with z hz hsum hZeroTerm
  have hk : ∑ j ∈ Finset.range n, p.coeff j • k ^ j = algebraMap L (thetaFunctionField hM ρ) 0 := by
    rw [map_zero, ← hp, Polynomial.aeval_eq_sum_range]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
  rw [hk, hZeroTerm, Finset.sum_congr rfl hz] at hsum
  rw [map_zero] at hsum
  simpa [Polynomial.coeff_map] using hsum.symm

theorem level_structure_transfer : rationalConstantsReduction := by
  intro g M hM hC τ hτ L _ _ i y hy hyAux hζ F _ _ ρ hρ k hk
  have hS : AnalyticThetaCone i τ ρ := productCompatible_of_siegel hτ hρ
  have hKer : RingHom.ker ρ = thetaRelationIdeal2 L i τ M (Equiv.refl _) (fun _ => 1) := by
    rw [show RingHom.ker ρ = thetaRelationIdeal L i τ M from hρ]
    simp [thetaRelationIdeal, thetaRelationIdeal2]
  refine hC τ hτ L i y hy hζ hyAux F ρ hρ i τ (Equiv.refl _) (fun _ => 1) hτ (fun _ => norm_one)
    hKer k ?_
  obtain ⟨p, hp0, hpk⟩ := hk
  obtain ⟨P, Q, hQ, hQProp⟩ := exists_fraction_repr2 k
  have hAeP := eventually_eval_eq_zero_of_aeval hS k p hpk
  have hAeQ := eventually_realize_eq_div hS hQ hQProp
  have hpi : p.map i ≠ 0 := (Polynomial.map_ne_zero_iff i.injective).2 hp0
  have hPAux7 := analytic_on_nhd_theta_polynomial_eval (i := i) hτ P
  have hQAux := analytic_on_nhd_theta_polynomial_eval (i := i) hτ Q
  set S := (p.map i).roots.toFinset
  have hex : ∃ c ∈ S, ∀ z, thetaPolynomialEval2 i τ P z = c * thetaPolynomialEval2 i τ Q z := by
    by_contra hNonzero
    push Not at hNonzero
    have hLevelNull : ∀ c ∈ S,
        volume {z | thetaPolynomialEval2 i τ P z - c * thetaPolynomialEval2 i τ Q z = 0} = 0 := fun c hc =>
      analytic_zero_set_null g _ (fun z hz => (hPAux7 z hz).sub (analyticAt_const.mul (hQAux z hz)))
        (let ⟨z, hz⟩ := hNonzero c hc; ⟨z, sub_ne_zero.2 hz⟩)
    set U := ⋃ c ∈ S, {z | thetaPolynomialEval2 i τ P z - c * thetaPolynomialEval2 i τ Q z = 0}
    have hAeU : ∀ᵐ z, z ∈ U := by
      filter_upwards [ae_of_eventually_conullOpen (hAeP.and hAeQ)] with z hz
      obtain ⟨hzMem16, hz2, hz3⟩ := hz
      refine Set.mem_biUnion (x := realizeSubfieldElement i τ k z) ?_ ?_
      · exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hpi).2 hzMem16)
      · change thetaPolynomialEval2 i τ P z - realizeFieldElement i τ ρ (k : F) z * thetaPolynomialEval2 i τ Q z = 0
        rw [hz3, div_mul_cancel₀ _ hz2, sub_self]
    have hU : volume U = 0 := (measure_biUnion_null_iff S.countable_toSet).2 hLevelNull
    rw [ae_iff] at hAeU
    have h0 : volume (Set.univ : Set (Fin g → ℂ)) = 0 :=
      measure_mono_null (fun z _ => em (z ∈ U)) (measure_union_null hU hAeU)
    exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty h0
  obtain ⟨c, -, hc⟩ := hex
  refine ⟨c, ?_⟩
  filter_upwards [ae_of_eventually_conullOpen hAeQ] with z hz
  obtain ⟨hzMem16, hz2⟩ := hz
  change realizeFieldElement i τ ρ (k : F) z = c
  rw [hz2, hc z, mul_div_cancel_right₀ _ hzMem16]

end ArithmeticCore.AbelianHeights2
