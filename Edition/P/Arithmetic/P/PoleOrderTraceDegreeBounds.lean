/- Reading edition
Relates valuations of polynomial values at a pole to degree, expresses the pole divisor as
a maximum, and bounds the degree of trace polynomials by the allowed pole multiple.
-/

import P.Arithmetic.H.HypothesisBundleChainFirstHalf

noncomputable section
namespace ArithmeticCore.Pipeline.PolynomialTraceGeneration
open coordinateData.V Polynomial IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem val_aeval_of_pole (Q : Place2 K L) {f : L} (hf : 1 < Q.1 f) {p : K[X]} (hp : p ≠ 0) :
    Q.1 (aeval f p) = Q.1 f ^ p.natDegree := by
  have hc : ∀ a : K, a ≠ 0 → Q.1 (algebraMap K L a) = 1 := fun a ha => Q.2.2 a ha
  rw [aeval_eq_sum_range, Finset.sum_range_succ]
  have hlead : Q.1 (p.coeff p.natDegree • f ^ p.natDegree) = Q.1 f ^ p.natDegree := by
    rw [Algebra.smul_def, map_mul, map_pow, hc _ (by simpa using hp), one_mul]
  rw [Valuation.map_add_eq_of_lt_right _ ?_, hlead]
  rw [hlead]
  by_cases h0 : p.natDegree = 0
  · simp [h0]
  refine Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hf))) fun i hi => ?_
  have hi' : i < p.natDegree := Finset.mem_range.1 hi
  rw [Algebra.smul_def, map_mul, map_pow]
  by_cases hci : p.coeff i = 0
  · simp only [hci, map_zero, zero_mul]; exact pow_pos (lt_trans zero_lt_one hf) _
  · rw [hc _ hci, one_mul]; exact pow_lt_pow_right₀ hf hi'

theorem trace_congr_intermediateField {E E' : IntermediateField K L} (h : E = E') (y : L) :
    (Algebra.trace E L y : L) = (Algebra.trace E' L y : L) := by subst h; rfl

theorem adjoin_inv_eq_adjoin (f : L) : K⟮f⁻¹⟯ = K⟮f⟯ := le_antisymm
  (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K f)))
  (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K f⁻¹)))

theorem apply_le_degree_of_nonneg {X : Type} {D : X →₀ ℤ} (h : 0 ≤ D) (P : X) : D P ≤ D.degree := by
  classical
  by_cases hP : P ∈ D.support
  · rw [Finsupp.degree]; exact Finset.single_le_sum (fun i _ => h i) hP
  · rw [Finsupp.notMem_support_iff.1 hP]; exact coordinateData.V.DivisorTheory.degree_nonneg2 h

variable [IsAlgClosed K] [hasGraphSizeBound K L]

theorem exp_pole_divisor_eq_max {f : L} (hf : f ≠ 0) (Q : Place2 K L) : WithZero.exp ((principalDivisorOfFunction K f)⁻ Q) = max 1 (Q.1 f) :=
  pole_divisor_spec hf Q

theorem exists_multiple_pole_bound {f : L} (hf : f ≠ 0) {x : L} (hx : ∀ Q : Place2 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) :
    ∃ n : ℕ, x ∈ combinedStageValue (n • (principalDivisorOfFunction K f)⁻) := by
  by_cases x0 : x = 0
  · exact ⟨0, x0 ▸ Submodule.zero_mem _⟩
  refine ⟨((principalDivisorOfFunction K x)⁻).degree.toNat, mem_riemann_roch_iff_valuation_le.2 fun P => ?_⟩
  have hfNegPartNonneg : 0 ≤ (principalDivisorOfFunction K f)⁻ := (pole_divisor_spec hf).nonneg2
  have hx0 : 0 ≤ (principalDivisorOfFunction K x)⁻ := (pole_divisor_spec x0).nonneg2
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  have hP0 : 0 ≤ (principalDivisorOfFunction K f)⁻ P := hfNegPartNonneg P
  rcases hP0.lt_or_eq with hP | hP
  · calc P.1 x ≤ max 1 (P.1 x) := le_max_right _ _
      _ = WithZero.exp ((principalDivisorOfFunction K x)⁻ P) := (exp_pole_divisor_eq_max x0 P).symm
      _ ≤ WithZero.exp (((principalDivisorOfFunction K x)⁻).degree.toNat * (principalDivisorOfFunction K f)⁻ P) := by
        refine WithZero.exp_le_exp.2 ((apply_le_degree_of_nonneg hx0 P).trans ?_)
        have h1 := coordinateData.V.DivisorTheory.degree_nonneg2 hx0
        have h2 : (1 : ℤ) ≤ (principalDivisorOfFunction K f)⁻ P := hP
        have h3 := Int.self_le_toNat ((principalDivisorOfFunction K x)⁻).degree
        have h4 : (((principalDivisorOfFunction K x)⁻).degree.toNat : ℤ) * 1 ≤ ((principalDivisorOfFunction K x)⁻).degree.toNat * (principalDivisorOfFunction K f)⁻ P :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
  · rw [← hP, mul_zero]
    refine hx P ?_
    have := exp_pole_divisor_eq_max hf P
    rw [← hP, WithZero.exp_zero] at this
    exact (le_max_right _ _).trans this.ge

theorem trace_poly_degree_le {f : L} (hf : Transcendental K f)
    (hIntClosureIff : ∀ x, x ∈ hScaleBound10 (⊤ : Subring K) f⁻¹ ↔ ∀ Q : Place2 K L, Q.1 f⁻¹ ≤ 1 → Q.1 x ≤ 1)
    (hTraceExists : ∀ x ∈ hScaleBound10 (⊤ : Subring K) f⁻¹, ∃ q : K[X], HasPolynomialTrace f⁻¹ x q)
    {m : ℕ} {x : L} (hx : x ∈ combinedStageValue (m • (principalDivisorOfFunction K f)⁻)) {p : K[X]} (hp : HasPolynomialTrace f x p) : p.natDegree ≤ m := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have p0 : p ≠ 0 := by rintro rfl; simp at hlt
  have hfNe : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨Q, hQ⟩ := (coordinateData.V.DivisorTheory.IsTranscendentalParameter.mk hf).inv2.exists_place_valuation_sub_constant_lt_one 0
  rw [map_zero, sub_zero] at hQ
  have hQf : 1 < Q.1 f := by rwa [map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 hfNe)] at hQ
  set y := (f ^ m)⁻¹ * x with hy
  have hyc : y ∈ hScaleBound10 (⊤ : Subring K) f⁻¹ := by
    refine (hIntClosureIff y).2 fun Q' hQ' => ?_
    have h1 : 1 ≤ Q'.1 f := by
      rw [map_inv₀] at hQ'
      exact (inv_le_one₀ ((Valuation.pos_iff _).2 hfNe)).1 hQ'
    have h2 : Q'.1 x ≤ Q'.1 f ^ m := by
      have := (mem_riemann_roch_iff_valuation_le.1 hx) Q'
      rwa [Finsupp.smul_apply, WithZero.exp_nsmul, exp_pole_divisor_eq_max hfNe, max_eq_right h1] at this
    rw [hy, map_mul, map_inv₀, map_pow]
    exact inv_mul_le_one_of_le₀ h2 zero_le'
  obtain ⟨q, hq⟩ := hTraceExists y hyc
  have e1 : (Algebra.trace K⟮f⟯ L y : L) = (f ^ m)⁻¹ * aeval f p := by
    have : y = ((AdjoinSimple.gen K f) ^ m)⁻¹ • x := by
      rw [hy, Algebra.smul_def]; simp
    rw [this, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, hp]
    simp
  rw [HasPolynomialTrace, trace_congr_intermediateField (adjoin_inv_eq_adjoin f), e1] at hq
  have hQMapEq := congrArg Q.1 hq
  rw [map_mul, map_inv₀, map_pow, val_aeval_of_pole Q hQf p0] at hQMapEq
  have hle : Q.1 (aeval f⁻¹ q) ≤ 1 := coordinateData.V.DivisorTheory.valuation_aeval_le_one5 Q hQ.le q
  rw [← hQMapEq] at hle
  have : Q.1 f ^ m < Q.1 f ^ p.natDegree := pow_lt_pow_right₀ hQf hlt
  rw [inv_mul_le_one₀ (pow_pos (lt_trans zero_lt_one hQf) _)] at hle
  exact absurd this (not_lt.2 hle)

end ArithmeticCore.Pipeline.PolynomialTraceGeneration
