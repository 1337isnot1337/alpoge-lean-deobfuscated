/- Reading edition
Combines fibrewise atlas data, linear descent, branch conditions, and weight bounds to
construct global numerators satisfying divisibility identities modulo the base equation.
-/

module
public import P.Arithmetic.P.PluricanonicalAtlasLinearDescent
public import P.Arithmetic.B.BranchFibreFactorizationAndBezout

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, hasGraphSizeBound (k o) (K o)] {σ : RectangleRepresentation}
  [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.coefficientSpace → B[X][Y]}

namespace BranchSetup

structure BranchWeightBounds (β : BranchSetup σ) : Prop where
  hRDLeM : β.r * β.d ≤ β.m
  le_top : ∀ i e, 4 * β.d + 2 ≤ σ.wt (β.top i e)
  hInnerWeight : ∀ i e, 4 * β.d + 4 ≤ σ.wt (β.inner2 i e)

def IsFibrewiseUnramifiedOffBranch {r : ℕ} (ev : ∀ o, B →+* k o) (ξ : ∀ o, K o) (π : B[X]) (a : Fin r → B) : Prop :=
  ∀ o, (Function.Injective fun i => ev o (a i)) ∧ ∀ P : Place2 (k o) (K o), P.1 (ξ o) ≤ 1 →
    (∀ i, P.ev (aeval (ξ o) (π.map (ev o))) ≠ ev o (a i)) →
      P.ord2 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (P.ev (aeval (ξ o) (π.map (ev o))))) = 1

section Helpers

omit [∀ o, CharZero (k o)]

variable (h : σ.FibrewiseAtlas ev ξ υ G N) (o : Ω)
include h

omit [∀ o, IsAlgClosed (k o)] [∀ o, hasGraphSizeBound (k o) (K o)] in
private theorem base_derivative_eval_ne_zero :
    aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ≠ 0 :=
  (h o).to_chart_system.base_chart_properties.2.2

omit [∀ o, IsAlgClosed (k o)] [∀ o, hasGraphSizeBound (k o) (K o)] in
private theorem eval_eq_zero_of_base_dvd {p : B[X][Y]} (hp : G σ.baseChart ∣ p) :
    aevalAeval (ξ o) (υ o) (p.map (mapRingHom (ev o))) = 0 := by
  obtain ⟨q, rfl⟩ := hp
  rw [Polynomial.map_mul, map_mul, (h o).to_chart_system.base_chart_properties.1.aeval_eq_zero, zero_mul]

omit [∀ o, IsAlgClosed (k o)] [∀ o, hasGraphSizeBound (k o) (K o)] in
private theorem eval_eq_fibreSection_mul_derivative (w : ℕ) (u : B[X][Y]) :
    aevalAeval (ξ o) (υ o) (u.map (mapRingHom (ev o))) = σ.fibreSection ev ξ υ G o w u *
      (aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ σ.chartDegree2) ^ w := by
  rw [RectangleRepresentation.fibreSection, RectangleRepresentation.baseSectionEval, normalizedEval, ← pow_mul',
    div_mul_cancel₀ _ (pow_ne_zero _ (base_derivative_eval_ne_zero h o))]

private theorem branched_projection_of_fibre_conditions {β : BranchSetup σ} {π : B[X]} (hπ : π.coeff β.d = 1) (hd : π.natDegree ≤ β.d)
    {a : Fin β.r → B} (ha : IsFibrewiseUnramifiedOffBranch ev ξ π a) :
    IsBranchedProjectionData (ξ o) (σ.fibreSection ev ξ υ G o 4 (N (σ.s σ.baseChart 0))) (π.map (ev o)) β.d
      (fun i => ev o (a i)) := by
  have hA := h o
  have hc : (π.map (ev o)).coeff β.d = 1 := by rw [coeff_map, hπ, map_one]
  have heq : (π.map (ev o)).natDegree = β.d :=
    le_antisymm (natDegree_map_le.trans hd) (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  have hAdmissible := (hA.chart2 σ.baseChart).chart_x_pole_divisor_eq
  have hx : chartX (σ.chartTriple (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o)))
      (fun s => (N s).map (mapRingHom (ev o))) σ.baseChart) = ξ o := hA.xEq
  rw [hx] at hAdmissible
  exact { two_le_genus := hA.genusEq ▸ σ.two_le
          is_separating_parameter2 := hA.to_chart_system.base_chart_properties.2.1
          ne_zero := (hA.chart2 σ.baseChart).ne_zero_of_ne_zero.1
          chart_x_pole_divisor_eq := hAdmissible
          degreeEq2 := hA.degreeEq2
          monic := by rw [Monic, leadingCoeff, heq, hc]
          natDegree_eq := heq
          pos := β.d_pos
          injective := (ha o).1
          branch := (ha o).2 }

end Helpers

theorem exists_branch_identity_witnesses (β : BranchSetup σ) (hβ : β.BranchWeightBounds) (h : σ.FibrewiseAtlas ev ξ υ G N) (hB : LinearDescent ev)
    {π : B[X]} (hπ : π.coeff β.d = 1) (hd : π.natDegree ≤ β.d) {a : Fin β.r → B} (ha : IsFibrewiseUnramifiedOffBranch ev ξ π a) :
    ∃ (η : B[X][Y]) (T D E : Fin β.r → Fin (σ.chartDegree2 * β.d) → B[X][Y]) (A : Fin β.r → B[X][Y]),
      σ.IsGlobalNumerator ev ξ υ G (σ.wt β.eta) η ∧
      (∀ i e, σ.IsGlobalNumerator ev ξ υ G (σ.wt (β.top i e)) (T i e)) ∧
      (∀ i e, σ.IsGlobalNumerator ev ξ υ G (σ.wt (β.bot i e)) (D i e)) ∧
      (∀ i e, σ.IsGlobalNumerator ev ξ υ G (σ.wt (β.inner2 i e)) (E i e)) ∧
      (∀ i, σ.IsGlobalNumerator ev ξ υ G (σ.wt (β.mid2 i)) (A i)) ∧
      G σ.baseChart ∣ (∏ i, C (π - C (a i))) * N (σ.s σ.baseChart 0) ^ β.m -
        η * (C (derivative π) * derivative (G σ.baseChart) ^ σ.chartDegree2) ∧
      (∀ i e, G σ.baseChart ∣ C (π - C (a i)) * D i e - T i e * η ^ (e.val + 1)) ∧
      ∀ i, G σ.baseChart ∣ N (σ.s σ.baseChart 0) ^ β.M -
        (C (π - C (a i)) * A i + ∑ e, E i e * (T i e * D i e)) := by
  classical
  have hy := fun o => base_derivative_eval_ne_zero h o
  have hz : ∀ o, aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ σ.chartDegree2 ≠ 0 :=
    fun o => pow_ne_zero _ (hy o)
  have hS := fun o => branched_projection_of_fibre_conditions h o (β := β) hπ hd ha
  have hBound := fun o w u => eval_eq_fibreSection_mul_derivative h o w u
  have hDerivPow : ∀ o (w : ℕ), aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^
      (w * σ.chartDegree2) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^
        σ.chartDegree2) ^ w := fun o w => pow_mul' _ _ _
  have hEvalSub : ∀ o i, aevalAeval (ξ o) (υ o) ((C (π - C (a i))).map (mapRingHom (ev o))) =
      aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)) := by
    intro o i
    simp [Polynomial.map_C]
  have hEvalDeriv : ∀ o, aevalAeval (ξ o) (υ o) ((C (derivative π)).map (mapRingHom (ev o))) =
      aeval (ξ o) (derivative (π.map (ev o))) := by
    intro o
    simp [Polynomial.map_C, Polynomial.derivative_map]
  have hEvalDerivPow : ∀ o, aevalAeval (ξ o) (υ o) ((derivative (G σ.baseChart) ^ σ.chartDegree2).map (mapRingHom (ev o))) =
      aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ σ.chartDegree2 := by
    intro o
    rw [Polynomial.map_pow, map_pow, Polynomial.derivative_map]
  have hP : ∀ o, aevalAeval (ξ o) (υ o) ((∏ i, C (π - C (a i))).map (mapRingHom (ev o))) =
      ∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) := by
    intro o
    rw [Polynomial.map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => hEvalSub o i
  obtain ⟨hEtaNondeg, hEtaSecond, hEtaThird⟩ := h.exists_global_numerators_of_fibrewise_solve hB (J := Unit) (w := fun _ => σ.wt β.eta) (fun _ => σ.hWeightPos10 _)
    ((∏ i, C (π - C (a i))) * N (σ.s σ.baseChart 0) ^ β.m)
    (fun _ => C (derivative π) * derivative (G σ.baseChart) ^ σ.chartDegree2) (fun o => by
      have hSo := (hS o).aeval_derivative_ne_zero2
      have he := div_mul_cancel₀ ((∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) *
        σ.fibreSection ev ξ υ G o 4 (N (σ.s σ.baseChart 0)) ^ β.m) hSo
      refine ⟨fun _ => (∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) *
        σ.fibreSection ev ξ υ G o 4 (N (σ.s σ.baseChart 0)) ^ β.m / aeval (ξ o) (derivative (π.map (ev o))),
        fun _ => ((hS o).section_ne_zero_mem_pluricanonical hβ.hRDLeM β.wtEta he).2.1, ?_⟩
      have e1 := β.wtEta
      have hPowEq : (aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ σ.chartDegree2) ^
          (4 * β.m) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^
            σ.chartDegree2) ^ σ.wt β.eta * aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^
            σ.chartDegree2 := by rw [← e1, pow_succ]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
      rw [Polynomial.map_mul, map_mul, hP, Polynomial.map_pow, map_pow, hBound o 4, Polynomial.map_mul, map_mul, hEvalDeriv,
        hEvalDerivPow, hDerivPow, mul_pow, ← pow_mul, hPowEq]
      linear_combination (-((aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ σ.chartDegree2) ^ σ.wt β.eta * (aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ σ.chartDegree2))) * he)
  have hProdEq : ∀ o, σ.fibreSection ev ξ υ G o (σ.wt β.eta) (hEtaNondeg ()) * aeval (ξ o) (derivative (π.map (ev o))) = (∏ i, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i)))) * σ.fibreSection ev ξ υ G o 4 (N (σ.s σ.baseChart 0)) ^ β.m := by
    intro o
    have h0 := eval_eq_zero_of_base_dvd h o hEtaThird
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at h0
    rw [Polynomial.map_sub, map_sub, Polynomial.map_mul, map_mul, hP, Polynomial.map_pow, map_pow, hBound o 4,
      Polynomial.map_mul, map_mul, Polynomial.map_mul, map_mul, hEvalDeriv, hEvalDerivPow, hBound o (σ.wt β.eta), mul_pow, ← pow_mul,
      ← β.wtEta, pow_succ] at h0
    have hNonzero : (aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ σ.chartDegree2) ^ σ.wt β.eta * (aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ σ.chartDegree2) ≠ 0 := mul_ne_zero (pow_ne_zero _ (hz o)) (hz o)
    refine mul_right_cancel₀ hNonzero ?_
    linear_combination -h0
  have hE := fun o => (hS o).section_ne_zero_mem_pluricanonical hβ.hRDLeM β.wtEta (hProdEq o)
  have hfac : ∀ i (e : Fin (σ.chartDegree2 * β.d)), ∃ u : Bool → B[X][Y],
      (∀ j, σ.IsGlobalNumerator ev ξ υ G (bif j then σ.wt (β.top i e) else σ.wt (β.bot i e)) (u j)) ∧
      G σ.baseChart ∣ ∑ j, (bif j then -hEtaNondeg () ^ (e.val + 1) else C (π - C (a i))) * u j ∧
      ∀ o, ∀ Q ∈ {Q : Place2 (k o) (K o) | Q.ord2 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1},
        AttainsDivisorBound ((σ.wt (β.top i e) : ℤ) • differentialDivisor (k o) (ξ o)) (σ.fibreSection ev ξ υ G o (σ.wt (β.top i e)) (u true))
          Q := by
    intro i e
    refine h.exists_relation_nonvanishing hB (J := Bool)
      (w := fun j => bif j then σ.wt (β.top i e) else σ.wt (β.bot i e)) (fun j => by cases j <;> exact σ.hWeightPos10 _)
      (fun j => bif j then -hEtaNondeg () ^ (e.val + 1) else C (π - C (a i))) true (σ.chartDegree2 * β.d)
      (fun o => {Q : Place2 (k o) (K o) | Q.ord2 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1}) (fun o => ?_) (fun o Q hQ => ?_)
    · obtain ⟨hNonzero, -, -, hfin, hcard⟩ := (hS o).fibre_degree_and_order_bounds (ev o (a i))
      rw [(h o).genusEq] at hcard
      let f : {Q : Place2 (k o) (K o) | Q.ord2 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = e.val + 1} →
          {P : Place2 (k o) (K o) // P.1 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) < 1} :=
        fun Q => ⟨Q.1, (Place2.order_pos_iff_valuation_lt_one _ hNonzero).1 (by rw [Q.2]; positivity)⟩
      have hf : Function.Injective f := fun Q Q' hEq => Subtype.ext (by have := congrArg Subtype.val hEq; exact this)
      exact ⟨Finite.of_injective f hf, (Nat.card_le_card_of_injective f hf).trans hcard⟩
    · have hQ' : Q.ord2 (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) = ((e.val + 1 : ℕ) : ℤ) := by push_cast; exact hQ
      obtain ⟨T, hT, D, hD, hTD, hTDRest⟩ := (hS o).exists_nonvanishing_fibre_quotient (hE o).1 (hE o).2.1 i
        (fun P hP => (hE o).2.2 P i hP) (hβ.le_top i e) hQ' (Nat.succ_pos _)
      refine ⟨fun j => bif j then T else D, fun j => ?_, ?_, hTDRest⟩
      · cases j
        · simp only [Bool.cond_false]
          rw [β.wtRelation]
          exact hD
        · exact hT
      · rw [Fintype.sum_bool]
        simp only [Bool.cond_true, Bool.cond_false]
        rw [Polynomial.map_neg, map_neg, Polynomial.map_pow, map_pow, hBound o (σ.wt β.eta), hEvalSub, hDerivPow, hDerivPow,
          β.wtRelation]
        linear_combination ((aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ σ.chartDegree2)        ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ σ.chartDegree2) ^ σ.wt β.eta) ^ (e.val + 1)) * hTD
  choose sectionMem huF hFactor51 hWeightAux11 using hfac
  have hWeightIdentity2 : ∀ o i e, (aeval (ξ o) (π.map (ev o)) - algebraMap (k o) (K o) (ev o (a i))) * σ.fibreSection ev ξ υ G o (σ.wt (β.bot i e)) (sectionMem i e false) = σ.fibreSection ev ξ υ G o (σ.wt (β.top i e)) (sectionMem i e true) * σ.fibreSection ev ξ υ G o (σ.wt β.eta) (hEtaNondeg ()) ^ (e.val + 1) := by
    intro o i e
    have h0 := eval_eq_zero_of_base_dvd h o (hFactor51 i e)
    rw [Fintype.sum_bool] at h0
    simp only [Bool.cond_true, Bool.cond_false, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_neg,
      Polynomial.map_pow, map_add, map_mul, map_neg, map_pow] at h0
    rw [hBound o (σ.wt β.eta) (hEtaNondeg ()), hBound o (σ.wt (β.top i e)) (sectionMem i e true),
      hBound o (σ.wt (β.bot i e)) (sectionMem i e false), hEvalSub] at h0
    have hb' : (aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ σ.chartDegree2) ^ σ.wt (β.bot i e) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ σ.chartDegree2) ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ σ.chartDegree2) ^ σ.wt β.eta) ^ (e.val + 1) := by
      rw [β.wtRelation]
      ring
    rw [hb'] at h0
    have hK : (aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ σ.chartDegree2) ^ σ.wt (β.top i e) * ((aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ σ.chartDegree2) ^ σ.wt β.eta) ^ (e.val + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (hz o)) (pow_ne_zero _ (pow_ne_zero _ (hz o)))
    refine mul_right_cancel₀ hK ?_
    linear_combination h0
  have hExistsU : ∀ i, ∃ u : Option (Fin (σ.chartDegree2 * β.d)) → B[X][Y],
      (∀ j, σ.IsGlobalNumerator ev ξ υ G (Option.elim j (σ.wt (β.mid2 i)) fun e => σ.wt (β.inner2 i e)) (u j)) ∧
      G σ.baseChart ∣ N (σ.s σ.baseChart 0) ^ β.M -
        ∑ j, (Option.elim j (C (π - C (a i))) fun e => sectionMem i e true * sectionMem i e false) * u j := by
    intro i
    refine h.exists_global_numerators_of_fibrewise_solve hB (w := fun j => Option.elim j (σ.wt (β.mid2 i)) fun e => σ.wt (β.inner2 i e))
      (fun j => by cases j <;> exact σ.hWeightPos10 _) _ _ (fun o => ?_)
    obtain ⟨α, hα, b, hb, hbz⟩ := (hS o).exists_fibre_power_decomposition (hE o).1 i (fun P hP => (hE o).2.2 P i hP)
      (c := σ.chartDegree2 * β.d) (M := β.M) (by rw [(h o).genusEq]; rfl)
      (v := fun e => σ.wt (β.top i e)) (b := fun e => σ.wt (β.inner2 i e))
      (T := fun e => σ.fibreSection ev ξ υ G o (σ.wt (β.top i e)) (sectionMem i e true)) (D := fun e => σ.fibreSection ev ξ υ G o (σ.wt (β.bot i e)) (sectionMem i e false))
      (fun e => (huF i e true).2 o) (fun e => by rw [← β.wtRelation]; exact (huF i e false).2 o)
      (fun e => hWeightIdentity2 o i e) (fun e Q hQ => hWeightAux11 i e o Q hQ) (fun e => hβ.hInnerWeight i e)
      (fun e => by rw [← β.wtRelation]; exact β.wtSum i e)
    refine ⟨fun j => Option.elim j α b, fun j => ?_, ?_⟩
    · cases j
      · simp only [Option.elim]
        rw [β.wtMid]
        exact hα
      · exact hb _
    · have hsum : ∀ e : Fin (σ.chartDegree2 * β.d),
          aevalAeval (ξ o) (υ o) ((sectionMem i e true * sectionMem i e false).map (mapRingHom (ev o))) *
            (b e * aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^
              (σ.wt (β.inner2 i e) * σ.chartDegree2)) = (aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ σ.chartDegree2) ^ (4 * β.M) * (b e * (σ.fibreSection ev ξ υ G o (σ.wt (β.top i e)) (sectionMem i e true) * σ.fibreSection ev ξ υ G o (σ.wt (β.bot i e)) (sectionMem i e false))) := by
        intro e
        rw [Polynomial.map_mul, map_mul, hBound o (σ.wt (β.top i e)), hBound o (σ.wt (β.bot i e)), hDerivPow,
          ← β.wtSum i e]
        ring
      rw [Fintype.sum_option]
      simp only [Option.elim]
      rw [Finset.sum_congr rfl fun e _ => hsum e, ← Finset.mul_sum, Polynomial.map_pow, map_pow,
        hBound o 4, hEvalSub, hDerivPow, β.wtMid]
      linear_combination (aevalAeval (ξ o) (υ o) (derivative ((G σ.baseChart).map (mapRingHom (ev o)))) ^ σ.chartDegree2) ^ (4 * β.M) * hbz
  choose basisMem huB hSum27 using hExistsU
  refine ⟨hEtaNondeg (), fun i e => sectionMem i e true, fun i e => sectionMem i e false, fun i e => basisMem i (some e), fun i => basisMem i none,
    hEtaSecond (), fun i e => huF i e true, fun i e => huF i e false, fun i e => huB i (some e), fun i => huB i none,
    ?_, fun i e => ?_, fun i => ?_⟩
  · convert hEtaThird using 2
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    ring
  · convert hFactor51 i e using 1
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    ring
  · have h1 := hSum27 i
    rw [Fintype.sum_option] at h1
    simp only [Option.elim] at h1
    convert h1 using 3
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _

end BranchSetup

end ArithmeticCore.FrobeniusProjectiveFiltration
