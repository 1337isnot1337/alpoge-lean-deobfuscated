/- Reading edition
Relates valuation subrings to height one primes of k[t], characterizes the trace dual via
integrality, and concludes that a polynomial vanishes at the residue of t at suitable
places.
-/

module

public import P.Consequences.H.HyperellipticSquareProductReduction

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open IsDedekindDomain WithZero Polynomial IntermediateField
open IntermediateField.algebraAdjoinAdjoin

private theorem le_exp_neg_one_of_lt_one {x : ℤᵐ⁰} (hx : x < 1) : x ≤ exp (-1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_le
  rw [← exp_log h0, ← exp_zero, exp_lt_exp] at hx
  rw [← exp_log h0, exp_le_exp]
  omega

section ValuationSubring

variable {k K : Type} [Field k] [Field K] [Algebra k K] (O : ValuationSubring K)

private theorem aeval_mem_valuationSubring (hk : ∀ x : k, algebraMap k K x ∈ O) {t : K}
    (ht : t ∈ O) (q : k[X]) : aeval t q ∈ O := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a => rw [aeval_monomial]; exact mul_mem (hk a) (pow_mem ht n)

private theorem eq_zero_of_valuation_const_lt_one (hk : ∀ x : k, algebraMap k K x ∈ O) {a : k}
    (ha : O.valuation (algebraMap k K a) < 1) : a = 0 := by
  by_contra h
  have hinv := (O.valuation_le_one_iff _).2 (hk a⁻¹)
  have h1 : O.valuation (algebraMap k K a) * O.valuation (algebraMap k K a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ h, map_one, map_one]
  exact ((mul_le_of_le_one_right' hinv).trans_lt ha).ne h1

private theorem eval_eq_zero_of_residue_near (hk : ∀ x : k, algebraMap k K x ∈ O) {t : K}
    {c : k} (htc : O.valuation (t - algebraMap k K c) < 1) {q : k[X]}
    (hq : O.valuation (aeval t q) < 1) : q.eval c = 0 := by
  have ht : t ∈ O := by
    simpa using add_mem ((O.valuation_le_one_iff _).1 htc.le) (hk c)
  have hr := (O.valuation_le_one_iff _).2 (aeval_mem_valuationSubring O hk ht (q /ₘ (X - C c)))
  have h := congrArg (aeval t) (modByMonic_add_div q (X - C c))
  rw [modByMonic_X_sub_C_eq_C_eval, map_add, map_mul, map_sub, aeval_X, aeval_C, aeval_C] at h
  apply eq_zero_of_valuation_const_lt_one O hk
  rw [show algebraMap k K (q.eval c) =
      aeval t q - (t - algebraMap k K c) * aeval t (q /ₘ (X - C c)) by linear_combination h]
  refine (O.valuation.map_sub _ _).trans_lt (max_lt hq ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_right' hr).trans_lt htc

variable {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra B K] [IsFractionRing B K]

private theorem exists_span_eq_pow_mul_coprime (P : HeightOneSpectrum B) {b : B} {m : ℕ}
    (hm : P.intValuation b = exp (-(m : ℤ))) :
    ∃ Q : Ideal B, Ideal.span {b} = P.asIdeal ^ m * Q ∧ ¬ Q ≤ P.asIdeal := by
  have hb : b ∈ P.asIdeal ^ m := (P.intValuation_le_pow_iff_mem b m).1 hm.le
  obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hb)
  refine ⟨Q, hQ, fun hQP => ?_⟩
  have h1 : b ∈ P.asIdeal ^ (m + 1) := by
    have h1 : b ∈ Ideal.span {b} := Ideal.mem_span_singleton_self b
    rw [hQ] at h1
    rw [pow_succ]
    exact Ideal.mul_mono_right hQP h1
  have h2 := (P.intValuation_le_pow_iff_mem b (m + 1)).2 h1
  rw [hm, exp_le_exp] at h2
  push_cast at h2
  omega

private theorem exists_denominator_outside_prime (P : HeightOneSpectrum B) {x : K}
    (hx : P.valuation K x ≤ 1) :
    ∃ a : B, a ∉ P.asIdeal ∧ ∃ z : B, algebraMap B K a * x = algebraMap B K z := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) x
  have hNonneg6 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hKAux : algebraMap B K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨m, hm⟩ : ∃ m : ℕ, P.intValuation b = exp (-(m : ℤ)) :=
    ⟨_, P.intValuation_eq_exp_neg_multiplicity hNonneg6⟩
  obtain ⟨Q, hQ, hQP⟩ := exists_span_eq_pow_mul_coprime P hm
  obtain ⟨w, hValLtOne7, hwP⟩ := Set.not_subset.1 hQP
  have hvb : 0 < P.valuation K (algebraMap B K b) := by
    rw [P.valuation_of_algebraMap, hm]; exact exp_pos
  have ha : a ∈ P.asIdeal ^ m := by
    rw [← P.intValuation_le_pow_iff_mem, ← hm, ← P.valuation_of_algebraMap (K := K),
      ← P.valuation_of_algebraMap (K := K)]
    rw [map_div₀] at hx
    exact (div_le_one₀ hvb).1 hx
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (hQ ▸ Ideal.mul_mem_mul ha hValLtOne7)
  refine ⟨w, hwP, z, ?_⟩
  have hz' := congrArg (algebraMap B K) hz
  simp only [map_mul] at hz'
  field_simp
  linear_combination hz'.symm

private theorem exists_height_one_prime_of_valuation (hB : ∀ b : B, algebraMap B K b ∈ O) {y : K}
    (hy0 : y ≠ 0) (hy : O.valuation y < 1) :
    ∃ P : HeightOneSpectrum B, (∀ b, b ∈ P.asIdeal ↔ O.valuation (algebraMap B K b) < 1) ∧
      ∀ x : K, P.valuation K x ≤ 1 → x ∈ O := by
  have hle : ∀ b : B, O.valuation (algebraMap B K b) ≤ 1 := fun b =>
    (O.valuation_le_one_iff _).2 (hB b)
  let I : Ideal B :=
    { carrier := {b | O.valuation (algebraMap B K b) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        exact lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c b hb => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at hb ⊢
        exact (mul_le_of_le_one_left' (hle c)).trans_lt hb }
  have hMemIdeal : ∀ b, b ∈ I ↔ O.valuation (algebraMap B K b) < 1 := fun _ => Iff.rfl
  have hinv : ∀ b, b ∉ I → (algebraMap B K b)⁻¹ ∈ O := fun b hb => by
    rw [hMemIdeal, not_lt] at hb
    rw [← O.valuation_le_one_iff, map_inv₀, le_antisymm (hle b) hb, inv_one]
  have hI : I ≠ ⊥ := by
    intro hI
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := B) y⁻¹
    have hB7 : b ∉ I := by
      rw [hI]; exact fun h => nonZeroDivisors.ne_zero hb ((Submodule.mem_bot B).1 h)
    have hY5 : y⁻¹ ∈ O := by
      rw [← hab, div_eq_mul_inv]
      exact mul_mem (hB a) (hinv b hB7)
    have h1 : O.valuation y * O.valuation y⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hy0, map_one]
    exact ((mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hY5)).trans_lt hy).ne h1
  have hprime : I.IsPrime := by
    refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
    · have h1 : (1 : B) ∈ I := h ▸ Submodule.mem_top
      rw [hMemIdeal, map_one, map_one] at h1
      exact lt_irrefl _ h1
    · rw [hMemIdeal, map_mul, map_mul] at hxy
      by_contra hNonzero
      push Not at hNonzero
      rw [hMemIdeal, hMemIdeal, not_lt, not_lt] at hNonzero
      rw [le_antisymm (hle x) hNonzero.1, le_antisymm (hle y) hNonzero.2, mul_one] at hxy
      exact lt_irrefl _ hxy
  refine ⟨⟨I, hprime, hI⟩, hMemIdeal, fun x hx => ?_⟩
  obtain ⟨a, ha, z, hz⟩ := exists_denominator_outside_prime ⟨I, hprime, hI⟩ hx
  have ha0 : algebraMap B K a ≠ 0 := fun h0 => ha (by
    rw [(IsFractionRing.injective B K).eq_iff.1 (h0.trans (map_zero _).symm)]; exact I.zero_mem)
  have : x = algebraMap B K z * (algebraMap B K a)⁻¹ := by
    rw [← hz]; field_simp
  rw [this]
  exact mul_mem (hB z) (hinv a ha)

private theorem valuation_lt_one_of_dominated (P : HeightOneSpectrum B)
    (hP : ∀ x : K, P.valuation K x ≤ 1 → x ∈ O) {x : K} (hx : O.valuation x < 1) :
    P.valuation K x < 1 := by
  by_contra h
  rw [not_lt] at h
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at h
  have hinv : O.valuation x⁻¹ ≤ 1 := (O.valuation_le_one_iff _).2
    (hP _ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h))
  have h1 : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  exact ((mul_le_of_le_one_right' hinv).trans_lt hx).ne h1

end ValuationSubring

section Different

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable {A F L B : Type*} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F] [Field L] [Algebra F L] [Algebra A L] [IsScalarTower A F L]
  [Algebra.IsSeparable F L] [CommRing B] [Algebra B L]
  [Algebra A B] [IsScalarTower A B L] [IsDedekindDomain B] [IsFractionRing B L]
  [Module.IsTorsionFree A B]

include F L in
private theorem isSeparable_fraction_rings :
    Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
  have H : RingHom.comp (algebraMap (FractionRing A) (FractionRing B))
      ↑(FractionRing.algEquiv A F).symm.toRingEquiv =
        RingHom.comp ↑(FractionRing.algEquiv B L).symm.toRingEquiv (algebraMap F L) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext
    simp only [RingHom.coe_comp, RingHom.coe_coe,
      AlgEquiv.coe_ringEquiv, Function.comp_apply, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply A B L, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  exact Algebra.IsSeparable.of_equiv_equiv _ _ H

include F in
private theorem mem_differentIdeal_of_dual_mul [FiniteDimensional F L] [IsIntegralClosure B A L]
    (x : B) (h : ∀ s ∈ FractionalIdeal.dual A F (1 : FractionalIdeal (nonZeroDivisors B) L),
      ∃ b : B, algebraMap B L b = algebraMap B L x * s) :
    x ∈ differentIdeal A B := by
  have hD0 : FractionalIdeal.dual A F (1 : FractionalIdeal (nonZeroDivisors B) L) ≠ 0 :=
    FractionalIdeal.dual_ne_zero A F one_ne_zero
  have hmem : algebraMap B L x ∈
      ((differentIdeal A B : Ideal B) : FractionalIdeal (nonZeroDivisors B) L) := by
    rw [coeIdeal_differentIdeal A F L B, FractionalIdeal.mem_inv_iff hD0]
    exact fun s hs => (FractionalIdeal.mem_one_iff _).2 (h s hs)
  obtain ⟨x', hx', hxe⟩ := (FractionalIdeal.mem_coeIdeal _).1 hmem
  rwa [IsFractionRing.injective B L hxe] at hx'

end Different

section Adjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K] {t : K}

private theorem adjoin_singleton_isPrincipalIdealRing : IsPrincipalIdealRing (Algebra.adjoin k {t}) := by
  refine IsPrincipalIdealRing.of_surjective
    (aeval (R := k) (⟨t, Algebra.self_mem_adjoin_singleton k t⟩ : Algebra.adjoin k {t})) ?_
  rintro ⟨a, ha⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨p, rfl⟩ := ha
  exact ⟨p, Subtype.ext (by simp)⟩

private theorem exists_poly_of_mem_adjoin {a : K} (ha : a ∈ Algebra.adjoin k {t}) :
    ∃ p : k[X], aeval t p = a := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  exact ha

private theorem trace_integral_iff_mem_dual [FiniteDimensional k⟮t⟯ K] [Algebra.IsSeparable k⟮t⟯ K]
    [IsDedekindDomain (Algebra.adjoin k {t})]
    [IsDedekindDomain (integralClosure (Algebra.adjoin k {t}) K)]
    [IsFractionRing (integralClosure (Algebra.adjoin k {t}) K) K] (s : K) :
    (∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
        (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t}) ↔
      s ∈ FractionalIdeal.dual (Algebra.adjoin k {t}) k⟮t⟯
        (1 : FractionalIdeal (nonZeroDivisors (integralClosure (Algebra.adjoin k {t}) K)) K) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  constructor
  · intro h a ha
    obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
    rw [Algebra.traceForm_apply]
    exact ⟨⟨_, h _ b.2⟩, rfl⟩
  · intro h f hf
    obtain ⟨a, ha⟩ := h (algebraMap (integralClosure (Algebra.adjoin k {t}) K) K ⟨f, hf⟩)
      ((FractionalIdeal.mem_one_iff _).2 ⟨_, rfl⟩)
    rw [Algebra.traceForm_apply] at ha
    rw [show Algebra.trace k⟮t⟯ K (s * f) = algebraMap _ _ a from ha.symm]
    exact a.2

end Adjoin

theorem eval_eq_zero_of_dual_place : ConductorVanishesAtBranch := by
  intro k K _ _ _ _ t p ht hfin hDual c O y hConstantsIntegral hy hScaledY
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsSeparable k⟮t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) := adjoin_singleton_isPrincipalIdealRing
  have : IsDedekindDomain (integralClosure (Algebra.adjoin k {t}) K) :=
    integralClosure.isDedekindDomain (Algebra.adjoin k {t}) k⟮t⟯ K
  have : IsFractionRing (integralClosure (Algebra.adjoin k {t}) K) K :=
    IsIntegralClosure.isFractionRing_of_finite_extension (Algebra.adjoin k {t}) k⟮t⟯ K _
  have : Module.Finite (Algebra.adjoin k {t}) (integralClosure (Algebra.adjoin k {t}) K) :=
    IsIntegralClosure.finite (Algebra.adjoin k {t}) k⟮t⟯ K _
  have := isSeparable_fraction_rings (A := Algebra.adjoin k {t}) (F := k⟮t⟯) (L := K)
    (B := integralClosure (Algebra.adjoin k {t}) K)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hScaledY
    exact not_lt_zero hScaledY
  have htc : O.valuation (t - algebraMap k K c) < 1 := hScaledY.trans hy
  have htMemO : t ∈ O := by simpa using add_mem ((O.valuation_le_one_iff _).1 htc.le) (hConstantsIntegral c)
  have hint : O.valuation.Integers O := ⟨Subtype.val_injective, fun x => O.valuation_le_one x,
    fun r hr => ⟨⟨r, (O.valuation_le_one_iff r).1 hr⟩, rfl⟩⟩
  have hBSubset : ∀ b : integralClosure (Algebra.adjoin k {t}) K,
      algebraMap (integralClosure (Algebra.adjoin k {t}) K) K b ∈ O := by
    intro b
    obtain ⟨h, hMon, hh⟩ := (b.2 : IsIntegral (Algebra.adjoin k {t}) (b : K))
    let φ : Algebra.adjoin k {t} →+* O :=
      { toFun := fun a => ⟨a, by
          obtain ⟨q, hq⟩ := exists_poly_of_mem_adjoin a.2
          rw [← hq]
          exact aeval_mem_valuationSubring O hConstantsIntegral htMemO q⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hbO : IsIntegral O (b : K) := ⟨h.map φ, hMon.map φ, by rw [eval₂_map]; exact hh⟩
    exact (O.valuation_le_one_iff _).1 (hint.mem_of_integral hbO)
  obtain ⟨P, hPMem, hProdMem2⟩ := exists_height_one_prime_of_valuation O hBSubset hy0 hy
  let τ : Algebra.adjoin k {t} := ⟨t - algebraMap k K c,
    Subalgebra.sub_mem _ (Algebra.self_mem_adjoin_singleton k t) (Subalgebra.algebraMap_mem _ c)⟩
  have hτ : algebraMap _ (integralClosure (Algebra.adjoin k {t}) K) τ ∈ P.asIdeal ^ 2 := by
    rw [← P.intValuation_le_pow_iff_mem, ← P.valuation_of_algebraMap (K := K)]
    change P.valuation K (t - algebraMap k K c) ≤ _
    have h1 := le_exp_neg_one_of_lt_one (valuation_lt_one_of_dominated O P hProdMem2 hy)
    have h2 := le_exp_neg_one_of_lt_one (valuation_lt_one_of_dominated O P hProdMem2
      (x := (t - algebraMap k K c) / y) (by
        rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 hy0)]
        exact hScaledY))
    calc P.valuation K (t - algebraMap k K c)
        = P.valuation K y * P.valuation K ((t - algebraMap k K c) / y) := by
          rw [← map_mul, mul_div_cancel₀ _ hy0]
      _ ≤ exp (-1) * exp (-1) := mul_le_mul' h1 h2
      _ = exp (-((2 : ℕ) : ℤ)) := by rw [← exp_add]; norm_num
  have : (P.asIdeal.comap
      (algebraMap (Algebra.adjoin k {t}) (integralClosure (Algebra.adjoin k {t}) K))).IsMaximal :=
    have : Algebra.IsIntegral (Algebra.adjoin k {t}) (integralClosure (Algebra.adjoin k {t}) K) :=
      IsIntegralClosure.isIntegral_algebra _ K
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
      (algebraMap (Algebra.adjoin k {t}) (integralClosure (Algebra.adjoin k {t}) K))
      Algebra.IsIntegral.isIntegral P.asIdeal
  have hp0 : P.asIdeal.comap
      (algebraMap (Algebra.adjoin k {t}) (integralClosure (Algebra.adjoin k {t}) K)) ≠ ⊥ := by
    intro h
    have hTauMem3 : τ ∈ P.asIdeal.comap (algebraMap _ _) :=
      Ideal.mem_comap.2 (Ideal.pow_le_self two_ne_zero hτ)
    rw [h, Submodule.mem_bot] at hTauMem3
    apply ht
    rw [sub_eq_zero.1 (congrArg Subtype.val hTauMem3)]
    exact isAlgebraic_algebraMap c
  have hdvd : P.asIdeal ^ 2 ∣ (P.asIdeal.comap
      (algebraMap (Algebra.adjoin k {t}) (integralClosure (Algebra.adjoin k {t}) K))).map
        (algebraMap _ _) := by
    rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
    rintro ⟨a, ha⟩ haAux4
    obtain ⟨q, rfl⟩ := exists_poly_of_mem_adjoin ha
    have hq := eval_eq_zero_of_residue_near O hConstantsIntegral htc ((hPMem _).1 haAux4)
    have h := congrArg (aeval t) (mul_divByMonic_eq_iff_isRoot.2 hq)
    rw [map_mul, map_sub, aeval_X, aeval_C] at h
    have hfac : (⟨aeval t q, ha⟩ : Algebra.adjoin k {t}) =
        τ * ⟨aeval t (q /ₘ (X - C c)), aeval_mem_adjoin_singleton k t⟩ := Subtype.ext h.symm
    rw [Ideal.mem_comap, hfac, map_mul]
    exact Ideal.mul_mem_right _ _ hτ
  have hdiff : differentIdeal (Algebra.adjoin k {t}) (integralClosure (Algebra.adjoin k {t}) K) ≤
      P.asIdeal := by
    simpa using Ideal.dvd_iff_le.1
      (pow_sub_one_dvd_differentIdeal (Algebra.adjoin k {t}) P.asIdeal 2 hp0 hdvd)
  let π : Algebra.adjoin k {t} := ⟨aeval t p, aeval_mem_adjoin_singleton k t⟩
  have hpAux : algebraMap _ (integralClosure (Algebra.adjoin k {t}) K) π ∈
      differentIdeal (Algebra.adjoin k {t}) (integralClosure (Algebra.adjoin k {t}) K) :=
    mem_differentIdeal_of_dual_mul (F := k⟮t⟯) (L := K) _ fun s hs =>
      ⟨⟨_, hDual s ((trace_integral_iff_mem_dual (k := k) (t := t) s).2 hs)⟩, rfl⟩
  exact eval_eq_zero_of_residue_near O hConstantsIntegral htc ((hPMem _).1 (hdiff hpAux))

end ArithmeticResults.HyperellipticHeights
