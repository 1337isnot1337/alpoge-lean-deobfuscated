/- Reading edition
Proves weight and degree lemmas for reductions, weighted binomials, and iterated twisted
derivatives. It also proves an evaluation formula for reduced polynomials. The main
theorem, auxiliary_polynomial_of_components, assumes fourteen component statements.
From them it proves NonvanishingAuxiliaryExistence. The constructed polynomial has the
required degree, weight, and divisible-expansion order. Its evaluation at the integer
Witt point is nonzero. Two names state false mathematics and stay unchanged.
upper_scale_le_nine_eighths binds i ≤ p - 1, with no nine-eighths bound. hVanishing8
is ExactExpansionOrderNonvanishing, which proves the evaluation is nonzero.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem reduce_polynomial_isWeightedHomogeneous {a b d : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) Φ d) :
    (reducePolynomial p Φ).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) d := by
  intro m hm
  apply hΦ
  intro h0
  apply hm
  rw [reducePolynomial, coeff_map, h0, map_zero]

theorem weighted_binomial_is_weighted_homogeneous (a b : ℕ) (x : Fin 2 → ℤ) :
    IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (weightedBinomial a b x) (a * b) := by
  have h1 : IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (C (x 1 ^ a) * X 0 ^ b : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (ArithmeticCore.Roth2.wt a b) (x 1 ^ a)).mul
      ((isWeightedHomogeneous_X ℤ (ArithmeticCore.Roth2.wt a b) (0 : Fin 2)).pow b)
    convert this using 1
    simp [ArithmeticCore.Roth2.wt, mul_comm]
  have h2 : IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (C (x 0 ^ b) * X 1 ^ a : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (ArithmeticCore.Roth2.wt a b) (x 0 ^ b)).mul
      ((isWeightedHomogeneous_X ℤ (ArithmeticCore.Roth2.wt a b) (1 : Fin 2)).pow a)
    convert this using 1
    simp [ArithmeticCore.Roth2.wt]
  rw [weightedBinomial, ← mem_weightedHomogeneousSubmodule] at *
  exact Submodule.sub_mem _ h1 h2

theorem weighted_coeffs_C_mul {a b E w : ℕ} {g : BivariatePolynomial p} {f : AuxiliaryPolynomial2 p}
    (hg : g.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) w) (hf : IsWeightedHomogeneousInAuxiliary p a b E f) :
    IsWeightedHomogeneousInAuxiliary p a b (E + w) (Polynomial.C g * f) := by
  intro j
  rw [Polynomial.coeff_C_mul]
  obtain ⟨h1, h2⟩ := hf j
  by_cases hj : E < p * (a + b) * j
  · rw [h2 hj, mul_zero]
    exact ⟨fun d hd => (hd (by simp)).elim, fun _ => rfl⟩
  · refine ⟨?_, fun h => by omega⟩
    have := hg.mul h1
    convert this using 1
    omega

theorem twisted_derivative_eq_zero_of_weight_lt {a b E : ℕ} (ha : 0 < a) {f : AuxiliaryPolynomial2 p} (hf : IsWeightedHomogeneousInAuxiliary p a b E f) (hE : E < a) :
    twistedDerivative p b f = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hc : ∀ j, j ≠ 0 → f.coeff j = 0 := by
    intro j hj
    apply (hf j).2
    have h1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
    have h2 : a + b ≤ p * (a + b) := Nat.le_mul_of_pos_left _ hp
    have h3 : p * (a + b) ≤ p * (a + b) * j := Nat.le_mul_of_pos_right _ h1
    omega
  have hfC : f = Polynomial.C (f.coeff 0) := by
    ext j : 1
    rw [Polynomial.coeff_C]
    split_ifs with h
    · subst h; rfl
    · exact hc j h
  have hq := (hf 0).1
  have hd : pderiv 0 (f.coeff 0) = 0 := by
    rw [(f.coeff 0).as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [pderiv_monomial]
    have hw := hq (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simp only [ArithmeticCore.Roth2.wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul,
      mul_zero, Nat.sub_zero] at hw
    have h0 : m 0 = 0 := by
      rcases Nat.eq_zero_or_pos (m 0) with h | h
      · exact h
      · exfalso
        have : a ≤ m 0 * a := Nat.le_mul_of_pos_left a h
        omega
    simp [h0]
  have key : ∀ q : BivariatePolynomial p, pderiv 0 q = 0 → twistedDerivative p b (Polynomial.C q) = 0 := by
    intro q hPderivZero
    rw [twistedDerivative, Polynomial.sum_C_index (by simp), hPderivZero, Polynomial.derivative_C, mul_zero, sub_zero,
      Polynomial.monomial_zero_right]
  rw [hfC]
  exact key _ hd

private theorem iterate_twisted_derivative_weight (hN : TwistedDerivativeLaws) {a b E : ℕ} {f : AuxiliaryPolynomial2 p} (hf : IsWeightedHomogeneousInAuxiliary p a b E f) (k : ℕ) :
    IsWeightedHomogeneousInAuxiliary p a b (E - k * a) ((twistedDerivative p b)^[k] f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have e : E - (k + 1) * a = E - k * a - a := by rw [add_mul, one_mul, Nat.sub_sub]
    rw [e]
    exact (hN p a b (E - k * a) _ 0).1 ih

theorem iterate_twisted_derivative_natDegree_le (hN : TwistedDerivativeLaws) (b : ℕ) (f : AuxiliaryPolynomial2 p) (k : ℕ) :
    ((twistedDerivative p b)^[k] f).natDegree ≤ f.natDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ((hN p 0 b 0 _ 0).2.1) ih

theorem iterate_divisible_expansion (hI : DivisibleExpansionDerivativeStep) {a b r : ℕ} {h : BivariatePolynomial p} {om Q : AuxiliaryPolynomial2 p} (hom : IsAdmissibleLinearPolynomial p a b h om)
    (hQ : HasDivisibleExpansion p a b h om r Q) (k : ℕ) : HasDivisibleExpansion p a b h om (r - k) ((twistedDerivative p b)^[k] Q) := by
  induction k with
  | zero => simpa using hQ
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← Nat.sub_sub]
    exact hI p a b (r - k) h om _ hom ih

theorem eval_reduce_polynomial_intCast (Φ : MvPolynomial (Fin 2) ℤ) (x : Fin 2 → ℤ) :
    eval (fun j => (x j : ResidueFieldClosure p)) (reducePolynomial p Φ) = ((eval x Φ : ℤ) : ResidueFieldClosure p) := by
  rw [reducePolynomial, eval_map]
  have := eval₂_comp_left (Int.castRingHom (ResidueFieldClosure p)) (RingHom.id ℤ) x Φ
  simpa [Function.comp_def] using this.symm

end

theorem auxiliary_polynomial_of_components (hWeightProductDividesDegree : WeightProductDividesDegree) (hGenerator3 : AuxiliaryParameterSelection) (hAuxPolynomial3 : DivisibleAuxiliaryExistence) (hConclusionInput : WeightedExpansionOrderBound)
    (hInitialInput3 : DivisibleExpansionOrderZero) (hDivisibleExpansionDerivativeStep : DivisibleExpansionDerivativeStep) (hCoeffRelation2 : DivisibleExpansionPowerShift) (hVanishing8 : ExactExpansionOrderNonvanishing) (hTwistedDerivativeLaws : TwistedDerivativeLaws)
    (hDirectional : DirectionalLinearAdmissibility) (hProductCriterion : PointBinomialLinearAdmissibility) (hPointCriterion : PointBinomialCoprimality) (hCertEval : CertificateEvaluationOnConstants) (hWittCoord : FirstWittCoordinateFormula) : NonvanishingAuxiliaryExistence := by
  intro p _ a b δ ν l m Φ x hΦ hGood hν hFifth hrel hdir hx
  have ha : 0 < a := hΦ.pos
  have hb : 0 < b := lt_of_lt_of_le hΦ.pos hΦ.le
  have hdvd : a * b ∣ δ := hWeightProductDividesDegree a b δ Φ hΦ
  have hDeltaLtP : δ < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have hBLtP : b < p := by have := hΦ.hundred_le_lam; omega
  have hMulLtP : a * b < p := lt_of_le_of_lt (Nat.le_of_dvd (by have := hΦ.hundred_le_lam; omega) hdvd) hDeltaLtP
  have hPNotDvdProduct : ¬ (p : ℤ) ∣ x 0 * x 1 := fun h => hx (h.mul_right _)
  have hReducePhiNe : reducePolynomial p Φ ≠ 0 := hGood.1.ne_zero
  obtain ⟨T, E, hDeltaAux, hCount, hAuxLeC⟩ := hGenerator3 a b δ ν p ha hΦ.le hΦ.wittAdditionPullback hΦ.hundred_le_lam hdvd hν hFifth
  obtain ⟨Q₁, hQ₁, hAuxSpec, hAuxDegree, hPhiDivisibleExpansion⟩ :=
    hAuxPolynomial3 p a b δ E T ν l m Φ ha hb hΦ.wittAdditionPullback hdvd hDeltaLtP hΦ.iso hReducePhiNe hrel hdir hCount
  have hDirection := hDirectional p a b δ Φ l m hΦ.iso hrel hdir
  have hProductSpec3 := hProductCriterion p a b x ha hb hΦ.wittAdditionPullback hMulLtP hPNotDvdProduct
  have hGoodPoint := hPointCriterion p a b δ Φ x hΦ hGood hDeltaLtP hx
  obtain ⟨i, upper_scale_le_nine_eighths, hPi, hIndexSpec6⟩ : ∃ i, i ≤ p - 1 ∧
      HasDivisibleExpansion p a b (reducePolynomial p (weightedBinomial a b x)) (firstAuxiliaryLinear p b (weightedBinomial a b x)) i Q₁ ∧
      ∀ k, i < k → k ≤ p - 1 → ¬ HasDivisibleExpansion p a b (reducePolynomial p (weightedBinomial a b x)) (firstAuxiliaryLinear p b (weightedBinomial a b x)) k Q₁ := by
    classical
    let P : ℕ → Prop := fun k => HasDivisibleExpansion p a b (reducePolynomial p (weightedBinomial a b x)) (firstAuxiliaryLinear p b (weightedBinomial a b x)) k Q₁
    exact ⟨Nat.findGreatest P (p - 1), Nat.findGreatest_le _,
      Nat.findGreatest_spec (P := P) (Nat.zero_le _) (hInitialInput3 p a b _ _ Q₁ hProductSpec3),
      fun k hk hKLePSubOne => Nat.findGreatest_is_greatest (P := P) hk hKLePSubOne⟩
  have hTLeCube : T ≤ (δ + ν + 2) ^ 3 := by
    have : T ≤ 2 * δ * T := Nat.le_mul_of_pos_left T (by have := hΦ.hundred_le_lam; omega)
    omega
  have hQDegreeLtP : Q₁.natDegree < p := by
    have : (δ + ν + 2) ^ 3 ≤ (δ + ν + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hReducedPair := hConclusionInput p a b E Q₁.natDegree 2 ![reducePolynomial p Φ, reducePolynomial p (weightedBinomial a b x)]
    ![directionalAuxiliaryLinear p a b l m Φ, firstAuxiliaryLinear p b (weightedBinomial a b x)] ![δ, a * b] ![p * ν, i] Q₁ ha hb hBLtP hQ₁ rfl hQDegreeLtP hAuxSpec
    (Fin.forall_fin_two.mpr ⟨⟨reduce_polynomial_isWeightedHomogeneous hΦ.iso, hDirection, hPhiDivisibleExpansion⟩,
      ⟨reduce_polynomial_isWeightedHomogeneous (weighted_binomial_is_weighted_homogeneous a b x), hProductSpec3, hPi⟩⟩)
    (by
      intro s t hst
      fin_cases s <;> fin_cases t
      · exact absurd rfl hst
      · exact hGoodPoint.symm
      · exact hGoodPoint
      · exact absurd rfl hst)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hReducedPair
  obtain ⟨hi1, hDegreeIndexBound⟩ := hAuxLeC Q₁.natDegree i hAuxDegree hReducedPair
  have hnot : ¬ HasDivisibleExpansion p a b (reducePolynomial p (weightedBinomial a b x)) (firstAuxiliaryLinear p b (weightedBinomial a b x)) (i + 1) Q₁ :=
    hIndexSpec6 (i + 1) (Nat.lt_succ_self i) (by omega)
  have hz := hVanishing8 p a b E i x Q₁ ha hb hΦ.wittAdditionPullback hMulLtP hPNotDvdProduct hAuxSpec hi1 hPi hnot
  have hZeroImage : ∀ f : AuxiliaryPolynomial2 p, f = 0 → evalAuxiliaryAtIntegerWittPoint p a b x f = 0 := by
    intro f hf
    have := hCertEval p a b x 0
    rw [map_zero, map_zero] at this
    rw [hf, this]
  have hiaLeE : i * a ≤ E := by
    by_contra hlt
    push_neg at hlt
    have hk : E / a < i := (Nat.div_lt_iff_lt_mul ha).mpr hlt
    have hRemainderLtA : E - E / a * a < a := by
      have h1 := Nat.div_add_mod E a
      have h2 := Nat.mod_lt E ha
      rw [mul_comm] at h1
      omega
    have h0 : (twistedDerivative p b)^[E / a + 1] Q₁ = 0 := by
      rw [Function.iterate_succ_apply']
      exact twisted_derivative_eq_zero_of_weight_lt ha (iterate_twisted_derivative_weight hTwistedDerivativeLaws hAuxSpec (E / a)) hRemainderLtA
    have hValueZero2 : twistedDerivative p b 0 = 0 := by
      have h := (hTwistedDerivativeLaws p a b 0 0 0).2.2.2
      simpa using h
    have : (twistedDerivative p b)^[i] Q₁ = 0 := by
      have e : i = (i - (E / a + 1)) + (E / a + 1) := by omega
      rw [e, Function.iterate_add_apply, h0]
      exact Function.iterate_fixed hValueZero2 _
    exact hz (hZeroImage _ this)
  refine ⟨Polynomial.C (reducePolynomial p Φ ^ i) * (twistedDerivative p b)^[i] Q₁, E - i * a + i * δ, T, ?_, hDeltaAux, ?_, ?_, ?_, ?_⟩
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _)
      (le_trans (iterate_twisted_derivative_natDegree_le hTwistedDerivativeLaws b Q₁ i) hAuxDegree)
  · have hw := (reduce_polynomial_isWeightedHomogeneous (p := p) hΦ.iso).pow i
    rw [smul_eq_mul] at hw
    exact weighted_coeffs_C_mul hw (iterate_twisted_derivative_weight hTwistedDerivativeLaws hAuxSpec i)
  · have e1 : i * (δ - a) + i * a = i * δ := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by have := hΦ.hundred_le_lam; omega)]
    have e : E - i * a + i * δ = E + i * (δ - a) := by omega
    rw [e]
    exact hDegreeIndexBound
  · have hip : i ≤ p * ν := le_trans (by omega) (Nat.le_mul_of_pos_right p hν)
    have h1 := iterate_divisible_expansion hDivisibleExpansionDerivativeStep hDirection hPhiDivisibleExpansion i
    have h2 := hCoeffRelation2 p a b (p * ν - i) i (reducePolynomial p Φ) 1 _ _ h1
    rwa [mul_one, Nat.sub_add_cancel hip] at h2
  · have hC : evalAuxiliaryAtIntegerWittPoint p a b x (Polynomial.C (reducePolynomial p Φ ^ i)) ≠ 0 := by
      rw [hCertEval, map_pow, eval_reduce_polynomial_intCast]
      refine pow_ne_zero _ ?_
      rw [Ne, CharP.intCast_eq_zero_iff (ResidueFieldClosure p) p]
      exact fun h => hx (Dvd.dvd.mul_left h _)
    have hmul : evalAuxiliaryAtIntegerWittPoint p a b x (Polynomial.C (reducePolynomial p Φ ^ i) * (twistedDerivative p b)^[i] Q₁) =
        evalAuxiliaryAtIntegerWittPoint p a b x (Polynomial.C (reducePolynomial p Φ ^ i)) * evalAuxiliaryAtIntegerWittPoint p a b x ((twistedDerivative p b)^[i] Q₁) := by
      simp only [evalAuxiliaryAtIntegerWittPoint, map_mul]
    rw [hmul]
    exact mul_ne_zero hC hz

end ArithmeticCore.Roth2.MonicPolynomialData
