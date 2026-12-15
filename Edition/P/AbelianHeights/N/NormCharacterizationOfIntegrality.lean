/- Reading edition
Proves that over a Henselian discrete valuation base, an element of a finite intermediate
extension is integral exactly when its norm is, using integrality of minimal polynomial
coefficients.
-/

module
public import P.AbelianHeights.T.TameExtensionDerivationBounds

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem valuation_lt_one_of_inv_not_mem2 (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).1 h


private theorem FieldExtension2.eq_of_dvr_le_ne_top {F' : Type} [Field F']
    {A W : ValuationSubring F'} [IsDiscreteValuationRing A] (h : A ≤ W) (hW : W ≠ ⊤) :
    W = A := by
  by_contra hNonzero
  obtain ⟨x, hxW, hxA⟩ := SetLike.exists_of_lt (lt_of_le_of_ne h (Ne.symm hNonzero))
  apply hW
  rw [eq_top_iff]
  intro y _
  by_cases hyA : y ∈ A
  · exact h hyA
  have hx0 : x ≠ 0 := fun e => hxA (e ▸ A.zero_mem)
  have hy0 : y ≠ 0 := fun e => hyA (e ▸ A.zero_mem)
  have ha : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hxA
  have hb : y⁻¹ ∈ A := (A.mem_or_inv_mem y).resolve_left hyA
  have hamax : (⟨x⁻¹, ha⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨v, hMulInv⟩ := isUnit_iff_exists_inv.1 hu
    apply hxA
    have hv' : x⁻¹ * (v : F') = 1 := congrArg Subtype.val hMulInv
    have : x = v := by
      field_simp at hv'
      exact hv'.symm
    rw [this]
    exact v.2
  have hyInvNeZero : (⟨y⁻¹, hb⟩ : A) ≠ 0 := fun e => inv_ne_zero hy0 (congrArg Subtype.val e)
  have hxInvMemRadical : (⟨x⁻¹, ha⟩ : A) ∈ (Ideal.span {(⟨y⁻¹, hb⟩ : A)}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hPb, hP⟩
    have hP0 : P ≠ ⊥ := fun e => hyInvNeZero (by
      have := hPb (Ideal.mem_span_singleton_self _)
      rwa [e, Ideal.mem_bot] at this)
    rw [IsLocalRing.eq_maximalIdeal (hP.isMaximal hP0)]
    exact hamax
  obtain ⟨n, hn⟩ := hxInvMemRadical
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hn
  have hc' : (c : F') * y⁻¹ = x⁻¹ ^ n := congrArg Subtype.val hc
  have hy : y = c * x ^ n := by
    rw [inv_pow] at hc'
    field_simp at hc'
    linear_combination (exp := 1) -hc'
  rw [hy]
  exact W.mul_mem _ _ (h c.2) (W.pow_mem hxW n)


private theorem inv_not_mem_of_valuation_lt_one (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : O.valuation x < 1) : x⁻¹ ∉ O := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le]
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).2 h

open Polynomial IntermediateField in
private theorem norm_mem_of_minpoly_coeffs_mem (F M : IntermediateField L' K)
    (O : ValuationSubring K) (hLe24 : F ≤ M) [FiniteDimensional F (extendScalars hLe24)]
    (z : extendScalars hLe24) (hI : ∀ i, ((minpoly F z).coeff i : K) ∈ O) (hz : (z : K) ∈ O) :
    ((Algebra.norm F z : F) : K) ∈ O ∧
      ((z : K)⁻¹ ∉ O → ((Algebra.norm F z : F) : K)⁻¹ ∉ O) := by
  have hint : IsIntegral F z := .of_finite F z
  set g := minpoly F z with hgDef
  have hN : Algebra.norm F z = ((-1) ^ g.natDegree * g.coeff 0) ^
      Module.finrank F⟮z⟯ (extendScalars hLe24) := by
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hint,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen,
      minpoly_gen, adjoin.powerBasis_dim]
  set k := Module.finrank F⟮z⟯ (extendScalars hLe24) with hkDef2
  have hcoe : ((Algebra.norm F z : F) : K) = ((-1) ^ g.natDegree * (g.coeff 0 : K)) ^ k := by
    rw [hN]
    push_cast
    rfl
  have hm1 : (-1 : K) ^ g.natDegree ∈ O := pow_mem (neg_mem (one_mem O)) _
  refine ⟨?_, fun hz' => ?_⟩
  · rw [hcoe]
    exact pow_mem (O.mul_mem _ _ hm1 (hI 0)) k
  have hNonzero51 : (z : K) ≠ 0 := fun h => hz' (by rw [h, inv_zero]; exact O.zero_mem)
  have hzProp := valuation_lt_one_of_inv_not_mem2 O hNonzero51 hz'
  have hg : aeval (z : K) g = 0 := by
    have h2 := congrArg (IntermediateField.val (extendScalars hLe24)) (minpoly.aeval F z)
    rwa [← Polynomial.aeval_algHom_apply, map_zero] at h2
  have hq : aeval (z : K) g.divX ∈ O := by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact O.mul_mem _ _ (by rw [coeff_divX]; exact hI (i + 1)) (pow_mem hz i)
  have hg0 : (g.coeff 0 : K) = -(aeval (z : K) g.divX * z) := by
    have h3 := congrArg (aeval (z : K)) (divX_mul_X_add g)
    rw [map_add, map_mul, aeval_X, aeval_C, hg] at h3
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h3
  have hValCoeffZeroLtOne : O.valuation (g.coeff 0 : K) < 1 := by
    rw [hg0, Valuation.map_neg, map_mul]
    calc _ ≤ 1 * O.valuation (z : K) := mul_le_mul' ((O.valuation_le_one_iff _).2 hq) le_rfl
      _ < 1 := by rwa [one_mul]
  have hk : k ≠ 0 := Module.finrank_pos.ne'
  have hzNeZero : z ≠ 0 := fun h => hNonzero51 (by rw [h]; rfl)
  have : Module.Free F (extendScalars hLe24) := Module.Free.of_divisionRing _ _
  have hNormNeZero : ((Algebra.norm F z : F) : K) ≠ 0 := fun h =>
    (Algebra.norm_ne_zero_iff.2 hzNeZero) (Subtype.val_injective (h.trans rfl))
  refine inv_not_mem_of_valuation_lt_one O hNormNeZero ?_
  rw [hcoe, map_pow, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
  exact pow_lt_one₀ zero_le hValCoeffZeroLtOne hk


open IntermediateField in
private theorem minpoly_coeff_mem_valuation_subring (hU : HenselianValuationUnique)
    (F M : IntermediateField L' K) (O : ValuationSubring K) (hLe24 : F ≤ M)
    [IsDiscreteValuationRing (O.comap (algebraMap F K))]
    (hValuationAux : HenselianLocalRing (O.comap (algebraMap F K)))
    [FiniteDimensional F (extendScalars hLe24)] (z : extendScalars hLe24) (hz : (z : K) ∈ O)
    (i : ℕ) :
    ((minpoly F z).coeff i : K) ∈ O := by
  set A := O.comap (algebraMap F K) with hADef
  let : Algebra A (extendScalars hLe24) :=
    ((algebraMap F (extendScalars hLe24)).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F (extendScalars hLe24) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set W₁ := O.comap (algebraMap (extendScalars hLe24) K) with hW₁
  have hComapEq4 : W₁.comap (algebraMap F (extendScalars hLe24)) = A := by
    ext x
    rfl
  have hzi : IsIntegral A z := by
    by_contra hni
    have hIntClosureClosed : IsIntegrallyClosedIn (integralClosure A (extendScalars hLe24)).toSubring
        (extendScalars hLe24) :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure A (extendScalars hLe24)) _)
    obtain ⟨V, hLeV, hzV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := (integralClosure A (extendScalars hLe24)).toSubring) (x := z) hni
    have hALeVComap : A ≤ V.comap (algebraMap F (extendScalars hLe24)) := fun a ha =>
      hLeV (isIntegral_algebraMap (x := (⟨a, ha⟩ : A)))
    have hVComapNeTop : V.comap (algebraMap F (extendScalars hLe24)) ≠ ⊤ := by
      intro htop
      apply hzV
      have hFMemV : ∀ x : F, algebraMap F (extendScalars hLe24) x ∈ V := fun x => by
        have : x ∈ V.comap (algebraMap F (extendScalars hLe24)) := htop ▸ trivial
        exact this
      let φ : F →+* V := (algebraMap F (extendScalars hLe24)).codRestrict V.toSubring hFMemV
      have hint : IsIntegral F z := .of_finite F z
      have hzIntegralV : IsIntegral V z := by
        refine ⟨(minpoly F z).map φ, (minpoly.monic hint).map φ, ?_⟩
        rw [Polynomial.eval₂_map]
        exact minpoly.aeval F z
      obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V)
        (K := extendScalars hLe24)).1 hzIntegralV
      rw [← hy]
      exact y.2
    have hSpec := FieldExtension2.eq_of_dvr_le_ne_top hALeVComap hVComapNeTop
    have halg : Algebra.IsAlgebraic F (extendScalars hLe24) := Algebra.IsAlgebraic.of_finite _ _
    have hHenselian : HenselianLocalRing (W₁.comap (algebraMap F (extendScalars hLe24))) := by
      rw [hComapEq4]
      exact hValuationAux
    have hWV := hU F (extendScalars hLe24) halg W₁ V hHenselian (hComapEq4.trans hSpec.symm)
    apply hzV
    rw [← hWV]
    exact hz
  have hMinpolyMapEq := minpoly.isIntegrallyClosed_eq_field_fractions' F hzi
  rw [hMinpolyMapEq, Polynomial.coeff_map]
  exact ((minpoly A z).coeff i).2


theorem integral_iff_norm_integral : uniformizerImpliesNormCriterion := by
  unfold uniformizerImpliesNormCriterion normIntegralityCriterion
  intro hU L' K _ _ _ F M O hLe24 hCond hValuationAux hfd z
  have hI : ∀ w : IntermediateField.extendScalars hLe24, (w : K) ∈ O →
      ∀ i, ((minpoly F w).coeff i : K) ∈ O := fun w hw i =>
    minpoly_coeff_mem_valuation_subring hU F M O hLe24 hValuationAux w hw i
  constructor
  · intro hz
    exact (norm_mem_of_minpoly_coeffs_mem F M O hLe24 z (hI z hz) hz).1
  · intro hN
    by_contra hz
    have hNonzero51 : z ≠ 0 := fun e => hz (by rw [e]; exact O.zero_mem)
    have hw : ((z⁻¹ : IntermediateField.extendScalars hLe24) : K) ∈ O := by
      rw [IntermediateField.coe_inv]
      exact (O.mem_or_inv_mem _).resolve_left hz
    have hw' : ((z⁻¹ : IntermediateField.extendScalars hLe24) : K)⁻¹ ∉ O := by
      rw [IntermediateField.coe_inv, inv_inv]
      exact hz
    have h2 := (norm_mem_of_minpoly_coeffs_mem F M O hLe24 z⁻¹ (hI _ hw) hw).2 hw'
    apply h2
    have hNormInv : Algebra.norm F z⁻¹ = (Algebra.norm F z)⁻¹ := by
      have : Algebra.norm F z⁻¹ * Algebra.norm F z = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hNonzero51, map_one]
      exact eq_inv_of_mul_eq_one_left this
    rw [hNormInv, IntermediateField.coe_inv, inv_inv]
    exact hN


end ArithmeticCore.AbelianHeights2
