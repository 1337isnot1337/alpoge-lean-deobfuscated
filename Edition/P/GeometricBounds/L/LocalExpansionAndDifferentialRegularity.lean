/- Reading edition
Computes the constant and negative Laurent coefficients of p(x)/y at a specified branch
and combines differential and valuation inputs to establish regularity.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

theorem ofPowerSeries_coeff_neg3 {k : Type} [Field k] (q : PowerSeries k) (n : ℤ) (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ k q).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨m, rfl⟩
  simp at hn
  omega

theorem constantCoeff_aeval_add_X {k : Type} [Field k] (p : k[X]) (a : k) :
    PowerSeries.constantCoeff (aeval (PowerSeries.C a + PowerSeries.X) p) = p.eval a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp

theorem branch_quotient_coefficients {k K : Type} [Field k] [Field K] [Algebra k K] (p : k[X]) (x y : K)
    (a b : k) (j : K →ₐ[k] k⸨X⸩) (h : IsLocalExpansionAt j x y a b) :
    (∀ n < 0, (j (aeval x p / y)).coeff n = 0) ∧ (j (aeval x p / y)).coeff 0 = p.eval a / b := by
  obtain ⟨hx, hy0, hyb, hb⟩ := h
  set w := (j y).powerSeriesPart with hw
  have hwy : HahnSeries.ofPowerSeries ℤ k w = j y := by
    rw [hw, LaurentSeries.ofPowerSeries_powerSeriesPart, hy0, neg_zero, HahnSeries.single_zero_one,
      one_mul]
  have hw0 : PowerSeries.constantCoeff w = b := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hw, LaurentSeries.powerSeriesPart_coeff,
      hy0]
    simpa using hyb
  have hxs : j x = HahnSeries.ofPowerSeries ℤ k (PowerSeries.C a + PowerSeries.X) := by
    rw [hx, map_add, HahnSeries.ofPowerSeries_X]
    rfl
  have hpx : j (aeval x p) =
      HahnSeries.ofPowerSeries ℤ k (aeval (PowerSeries.C a + PowerSeries.X) p) := by
    rw [← Polynomial.aeval_algHom_apply, hxs]
    generalize PowerSeries.C a + PowerSeries.X = q0
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, aeval_monomial, map_mul, map_pow]
      congr 1
  have hb' : PowerSeries.constantCoeff w ≠ 0 := hw0 ▸ hb
  have hQuotientSeries : j (aeval x p / y) = HahnSeries.ofPowerSeries ℤ k
      (aeval (PowerSeries.C a + PowerSeries.X) p * w⁻¹) := by
    rw [map_div₀, hpx, map_mul, div_eq_mul_inv]
    congr 1
    rw [← hwy]
    symm
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, PowerSeries.mul_inv_cancel _ hb', map_one]
  refine ⟨fun n hn => hQuotientSeries ▸ ofPowerSeries_coeff_neg3 _ n hn, ?_⟩
  rw [hQuotientSeries]
  have h0 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ)
    (aeval (PowerSeries.C a + PowerSeries.X) p * w⁻¹) 0
  simp only [Nat.cast_zero] at h0
  rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
    hw0, constantCoeff_aeval_add_X, div_eq_mul_inv]

theorem laurent_derivative_const_add_X {k : Type} [Field k] (derivX : Derivation k k⸨X⸩ k⸨X⸩)
    (hD0 : ∀ f, derivX f = LaurentSeries.derivative k f) (a : k) :
    LaurentSeries.derivative k (algebraMap k k⸨X⸩ a + HahnSeries.single 1 1) = 1 := by
  rw [← hD0, map_add, derivX.map_algebraMap, zero_add, hD0]
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : n + 1 ≠ 1 := by omega
    simp [h1, hn, HahnSeries.coeff_one]

theorem mul_deriv_mem_differential_span {k : Type} [Field k] (A : Subalgebra k k⸨X⸩) {α β : k⸨X⸩} (hα : α ∈ A)
    (hβ : β ∈ A) : α * LaurentSeries.derivative k β ∈ Submodule.span A
      (Set.range fun a : Fin 1 → A => ∏ i, LaurentSeries.derivative k (a i).1) := by
  have h : LaurentSeries.derivative k β =
      ∏ i : Fin 1, LaurentSeries.derivative k ((fun _ => (⟨β, hβ⟩ : A)) i).1 := by simp
  rw [h]
  exact Submodule.smul_mem _ (⟨α, hα⟩ : A) (Submodule.subset_span ⟨_, rfl⟩)

theorem exists_valuation_at_maximal_ideal {K : Type} [Field K] (B : Subring K) [IsDedekindDomain B]
    (hfr : ∀ f : K, ∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) (m : Ideal B) [m.IsMaximal] :
    ∃ O : ValuationSubring K, B ≤ O.toSubring ∧ ∀ f ∈ O, ∃ s : B, s ∉ m ∧ f * s ∈ B := by
  by_cases hm : m = ⊥
  · refine ⟨⊤, fun _ _ => trivial, fun f _ => ?_⟩
    obtain ⟨c, hc, hc0, hcf⟩ := hfr f
    refine ⟨⟨c, hc⟩, ?_, by rwa [mul_comm]⟩
    rw [hm, Ideal.mem_bot]
    intro h
    exact hc0 (congrArg Subtype.val h)
  · set L := (LocalSubring.ofPrime B m).toSubring
    have : IsDiscreteValuationRing L :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hm L
    have : IsFractionRing L K := by
      refine IsFractionRing.of_field L K fun z => ?_
      obtain ⟨c, hc, hc0, hcz⟩ := hfr z
      refine ⟨⟨c * z, LocalSubring.le_ofPrime B m hcz⟩, ⟨c, LocalSubring.le_ofPrime B m hc⟩, ?_⟩
      change z = c * z / c
      field_simp
    let O : ValuationSubring K :=
      { toSubring := L
        mem_or_inv_mem' := fun f => (ValuationRing.isInteger_or_isInteger L f).imp
          (fun ⟨y, hy⟩ => hy ▸ y.2) (fun ⟨y, hy⟩ => hy ▸ y.2) }
    refine ⟨O, LocalSubring.le_ofPrime B m, fun f hf => ?_⟩
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.mk'_surjective m.primeCompl (⟨f, hf⟩ : L)
    have hs := IsLocalization.mk'_spec L r s
    simp only at h
    rw [h] at hs
    have hs' : f * ((s : B) : K) = (r : K) := congrArg Subtype.val hs
    exact ⟨s, s.2, hs' ▸ r.2⟩

theorem regularity_from_differential_inputs : RegularityFromDifferentialInputs := by
  intro e hSeriesData rev res k K _ _ _ _ g G p x y a b j hG hH hgen hExpansion hp
  obtain ⟨derivX, hD0⟩ := hSeriesData k
  have hSeriesProps := branch_quotient_coefficients p x y a b j hExpansion
  refine ⟨⟨hSeriesProps.1, ?_⟩, hSeriesProps.2⟩
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap k K a, by
    rw [map_sub, hExpansion.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨φ, hPhiSupport, hPhiBound⟩ := e.closureBound k K g j hgen ht
  have hPhiNonconstant : φ ∉ (algebraMap k K).range := by
    rintro ⟨c, rfl⟩
    rw [AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq,
      HahnSeries.ofPowerSeries_C, HahnSeries.order_C] at hPhiBound
    exact lt_irrefl _ hPhiBound
  obtain ⟨fieldData, hfd, -⟩ := hgen.2 φ hPhiNonconstant
  obtain ⟨-, hClosure, hRatioBound, -⟩ := e.closure k K φ fieldData hfd
  set B : Subring K := (integralClosure (Algebra.adjoin k {φ}) K).toSubring with hBDef
  have : IsDedekindDomain B := hClosure
  have hBRegular : ∀ f ∈ B, IsRegularAwayFromCenter j f := by
    intro f hf P hk hP
    have hPhiMemP : φ ∈ P := hPhiSupport P hk hP
    have hsub : ∀ r ∈ Algebra.adjoin k {φ}, r ∈ P := by
      intro r hr
      refine Algebra.adjoin_induction (fun z hz => ?_) (fun c => hk c)
        (fun _ _ _ _ h1 h2 => P.add_mem _ _ h1 h2) (fun _ _ _ _ h1 h2 => P.mul_mem _ _ h1 h2) hr
      rw [Set.mem_singleton_iff.mp hz]
      exact hPhiMemP
    obtain ⟨q, hqm, hEvalQZero⟩ := (hf : IsIntegral (Algebra.adjoin k {φ}) f)
    let ι := (algebraMap (Algebra.adjoin k {φ}) K).codRestrict P.toSubring fun r => hsub r.1 r.2
    have hcomp : (algebraMap P K).comp ι = algebraMap (Algebra.adjoin k {φ}) K :=
      RingHom.ext fun _ => rfl
    have hint : IsIntegral P f :=
      ⟨q.map ι, hqm.map ι, by rw [Polynomial.eval₂_map, hcomp]; exact hEvalQZero⟩
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hw]
    exact w.2
  have hBA : ∀ f ∈ B, j f ∈ regularOff2 j := fun f hf =>
    ((e.place_properties k K g j hgen ht).1 (j f)).2 ⟨f, hBRegular f hf, rfl⟩
  have hk : ∀ c : k, algebraMap k K c ∈ B := fun c =>
    (isIntegral_algebraMap : IsIntegral (Algebra.adjoin k {φ})
      (algebraMap (Algebra.adjoin k {φ}) K (algebraMap k _ c)))
  have hfr : ∀ f : K, ∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B := by
    intro f
    obtain ⟨c, hc, hc0, hcf⟩ := hRatioBound f
    exact ⟨c, (isIntegral_algebraMap : IsIntegral (Algebra.adjoin k {φ})
      (algebraMap (Algebra.adjoin k {φ}) K ⟨c, hc⟩)), hc0, hcf⟩
  set A := regularOff2 j
  set S := Submodule.span A
    (Set.range fun a : Fin 1 → A => ∏ i, LaurentSeries.derivative k (a i).1) with hS
  set η := j (aeval x p / y) with hη
  let I : Ideal B :=
    { carrier := {c | j c * η ∈ S}
      add_mem' := fun {c d} hc hd => by
        simp only [Set.mem_ofPred_eq, Subring.coe_add, map_add, add_mul] at hc hd ⊢
        exact S.add_mem hc hd
      zero_mem' := by simp
      smul_mem' := fun c d hd => by
        show j ((c * d : B) : K) * η ∈ S
        rw [Subring.coe_mul, map_mul, mul_assoc]
        exact S.smul_mem (⟨j c, hBA c c.2⟩ : A) hd }
  suffices h1 : (1 : B) ∈ I by
    have hOneMulEtaMem : j ((1 : B) : K) * η ∈ S := h1
    simpa using hOneMulEtaMem
  by_contra h1
  obtain ⟨m, hm, hIm⟩ := I.exists_le_maximal ((Ideal.ne_top_iff_one I).mpr h1)
  obtain ⟨O, hValuation, hClearDenom⟩ := exists_valuation_at_maximal_ideal B hfr m
  have hAlgebraMapMul : ∀ (c : k) (w : k⸨X⸩), algebraMap k k⸨X⸩ c * w = c • w := by
    intro c w
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_mul_eq_smul]
  let _ : Module K k⸨X⸩ := Module.compHom k⸨X⸩ j.toRingHom
  have : IsScalarTower k K k⸨X⸩ := ⟨fun c f z => by
    show j (c • f) * z = c • (j f * z)
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_assoc, hAlgebraMapMul]⟩
  let D : Derivation k K k⸨X⸩ := Derivation.mk' (derivX.toLinearMap.comp j.toLinearMap)
    fun f h => by
      show derivX (j (f * h)) = j f * derivX (j h) + j h * derivX (j f)
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hD : ∀ f, D f = LaurentSeries.derivative k (j f) := fun f => by rw [← hD0]; rfl
  have hSeparableAtOne : ∀ H : k[X], H.Separable → ConstantInDerivativeIdeal (1 : k) H := by
    intro H hH
    obtain ⟨u, v, huv⟩ := hH
    exact Ideal.mem_span_pair.mpr ⟨u, v, by rw [huv, map_one]⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hExpansion.2.2.2
    rw [← hExpansion.2.2.1, map_zero, HahnSeries.coeff_zero]
  obtain ⟨α, hα, β, hβ, u, hu, v, hv, -, -, heq⟩ := res k K k⸨X⸩ D O g G p 1 x y
    (fun c => hValuation (hk c)) hG.2.2.1.le hp (hSeparableAtOne G hG.2.1) (hSeparableAtOne _ (rev k K g G hG).1) hy0 hH.2.1
  have heq' : η = j α * LaurentSeries.derivative k (j u) +
      j β * LaurentSeries.derivative k (j v) := by
    have h2 : j (algebraMap k K 1 * aeval x p / y) * D x = j α * D u + j β * D v := heq
    rw [hD, hD, hD, hExpansion.1, laurent_derivative_const_add_X derivX hD0, map_one, one_mul, mul_one] at h2
    exact h2
  obtain ⟨denAlpha, hsa, hAlphaMulMemB⟩ := hClearDenom α hα
  obtain ⟨denBeta, hDenBetaMem, hBetaMulMemB⟩ := hClearDenom β hβ
  obtain ⟨denU, hDenUMem, huB⟩ := hClearDenom u hu
  obtain ⟨denV, hDenVMem, hVMulMemB⟩ := hClearDenom v hv
  have hc : denAlpha * denBeta * denU ^ 2 * denV ^ 2 ∈ m.primeCompl :=
    mul_mem (mul_mem (mul_mem hsa hDenBetaMem) (pow_mem hDenUMem 2)) (pow_mem hDenVMem 2)
  apply hc
  apply hIm
  show j ((denAlpha * denBeta * denU ^ 2 * denV ^ 2 : B) : K) * η ∈ S
  have hDerivativeUMul : LaurentSeries.derivative k (j u * j denU) =
      j u * LaurentSeries.derivative k (j denU) + j denU * LaurentSeries.derivative k (j u) := by
    rw [← hD0, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD0, hD0]
  have hDerivativeVMul : LaurentSeries.derivative k (j v * j denV) =
      j v * LaurentSeries.derivative k (j denV) + j denV * LaurentSeries.derivative k (j v) := by
    rw [← hD0, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD0, hD0]
  have key : j ((denAlpha * denBeta * denU ^ 2 * denV ^ 2 : B) : K) * η =
      j denBeta * j denV ^ 2 * j (α * denAlpha) * j denU * LaurentSeries.derivative k (j (u * denU)) -
        j denBeta * j denV ^ 2 * j (α * denAlpha) * j (u * denU) * LaurentSeries.derivative k (j denU) +
      (j denAlpha * j denU ^ 2 * j (β * denBeta) * j denV * LaurentSeries.derivative k (j (v * denV)) -
        j denAlpha * j denU ^ 2 * j (β * denBeta) * j (v * denV) * LaurentSeries.derivative k (j denV)) := by
    rw [heq']
    simp only [Subring.coe_mul, Subring.coe_pow, map_mul, map_pow, hDerivativeUMul, hDerivativeVMul]
    ring
  rw [key]
  refine S.add_mem (S.sub_mem ?_ ?_) (S.sub_mem ?_ ?_) <;> apply mul_deriv_mem_differential_span <;>
    repeat (first | apply Subalgebra.mul_mem | apply pow_mem)
  all_goals first | exact hBA _ (SetLike.coe_mem _) | exact hBA _ ‹_› |
    exact pow_mem (hBA _ (SetLike.coe_mem _)) 2

end ArithmeticCore.MilnorWood2.Algebra3
