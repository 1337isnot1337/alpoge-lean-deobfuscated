/- Reading edition
Combines Fricke expansion and valuation estimates for primes p ≥ 37 to find two nonzero
torsion indices whose Fricke difference has order (p − 1)/p times the order of j.
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisDataPart2
public import P.Consequences.F.FrickeFunctionStatementsDuplicate
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart2
public import P.Consequences.F.FrickeLocalParametersFromPrimeThirtySeven
public import P.Consequences.I.InertiaLiftToAlgebraicallyClosedFieldPart2
import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private theorem valuation_unit_mul_add_higher_terms {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {x u E R : Ω} {t Λ : ℝ} (ht : 0 < t) (hx : ν x = t) (hu : ν u = 0)
    (hR : ((2 * t : ℝ) : WithTop ℝ) ≤ ν R) (hE : ((Λ : ℝ) : WithTop ℝ) ≤ ν E) (hΛ : t < Λ) :
    ν (u * x + (E + R)) = t := by
  have hValMulEqT : ν (u * x) = t := by rw [ν.map_mul, hu, hx, zero_add]
  have h1 : ((t : ℝ) : WithTop ℝ) < Λ := WithTop.coe_lt_coe.2 hΛ
  have h2 : ((t : ℝ) : WithTop ℝ) < ((2 * t : ℝ) : WithTop ℝ) := WithTop.coe_lt_coe.2 (by linarith)
  rw [ν.map_add_eq_of_lt_left, hValMulEqT]
  rw [hValMulEqT]
  exact lt_of_lt_of_le (lt_min (lt_of_lt_of_le h1 hE) (lt_of_lt_of_le h2 hR)) (ν.map_add E R)

private theorem add_valuation_natCast_nonneg {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) (n : ℕ) :
    0 ≤ ν (n : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (le_min ih (by simp)) (ν.map_add _ _)

private theorem add_valuation_intCast_nonneg {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) (n : ℤ) :
    0 ≤ ν (n : K) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using add_valuation_natCast_nonneg ν m
  · simpa [ν.map_neg] using add_valuation_natCast_nonneg ν m

private theorem add_valuation_eq_zero_of_mul_eq_zero {K : Type} [Field K] (ν : AddValuation K (WithTop ℝ)) {a b : K}
    (ha : 0 ≤ ν a) (hb : 0 ≤ ν b) (h : ν (a * b) = 0) : ν a = 0 := by
  rw [ν.map_mul] at h
  exact le_antisymm (calc ν a ≤ ν a + ν b := le_add_of_nonneg_right hb
    _ = 0 := h) ha

private theorem exists_integral_cyclotomic_lift {L : Type} [Field L] {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (ν : AddValuation L (WithTop ℝ)) :
    ∃ κ : cyclotomicIntegers p →+* L, (∀ z, ι (κ z) = z) ∧ ∀ z, 0 ≤ ν (κ z) := by
  have hpp : p.Prime := Fact.out
  have hCharPow2 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one hCharPow2
  have hle : cyclotomicIntegers p ≤ ι.range := by
    refine (Subring.closure_le).2 ?_
    rintro _ rfl
    exact ⟨ζ ^ i, by rw [map_pow, hi]⟩
  let e : L ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b h => ι.injective (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  have hEmbeddingSymm : ∀ y : ι.range, ι (e.symm y) = y := fun y => by
    have h := congrArg Subtype.val (e.apply_symm_apply y)
    exact h
  refine ⟨e.symm.toRingHom.comp (Subring.inclusion hle), fun z => hEmbeddingSymm _, fun z => ?_⟩
  have key : ∀ c (hc : c ∈ cyclotomicIntegers p), ∀ y : L, ι y = c → 0 ≤ ν y := by
    intro c hc
    induction hc using Subring.closure_induction with
    | mem c hc =>
      intro y hy
      rw [Set.mem_singleton_iff] at hc
      have hyp : y ^ p = 1 := ι.injective (by rw [map_pow, hy, hc, hCharPow2, map_one])
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [zero_pow hpp.ne_zero] at hyp
        exact zero_ne_one hyp
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 ((ν.ne_top_iff).2 hy0)
      have h := ν.map_pow y p
      rw [hyp, ν.map_one, ← hr, ← WithTop.coe_nsmul] at h
      have hr0 : p • r = 0 := by exact_mod_cast h.symm
      rw [nsmul_eq_mul, mul_eq_zero] at hr0
      rcases hr0 with h0 | h0
      · exact absurd (by exact_mod_cast h0) hpp.ne_zero
      · rw [← hr, h0]
        rfl
    | zero =>
      intro y hy
      rw [ι.injective (by rw [hy, map_zero] : ι y = ι 0), ν.map_zero]
      exact le_top
    | one =>
      intro y hy
      rw [ι.injective (by rw [hy, map_one] : ι y = ι 1), ν.map_one]
    | add c₁ c₂ hc₁ hc₂ ih₁ ih₂ =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc₁
      obtain ⟨y₂, hy₂⟩ := hle hc₂
      rw [ι.injective (by rw [hy, map_add, hy₁, hy₂] : ι y = ι (y₁ + y₂))]
      exact le_trans (le_min (ih₁ y₁ hy₁) (ih₂ y₂ hy₂)) (ν.map_add _ _)
    | neg c hc ih =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc
      rw [ι.injective (by rw [hy, map_neg, hy₁] : ι y = ι (-y₁)), ν.map_neg]
      exact ih y₁ hy₁
    | mul c₁ c₂ hc₁ hc₂ ih₁ ih₂ =>
      intro y hy
      obtain ⟨y₁, hy₁⟩ := hle hc₁
      obtain ⟨y₂, hy₂⟩ := hle hc₂
      rw [ι.injective (by rw [hy, map_mul, hy₁, hy₂] : ι y = ι (y₁ * y₂)), ν.map_mul]
      exact add_nonneg (ih₁ y₁ hy₁) (ih₂ y₂ hy₂)
  exact key z z.2 _ (hEmbeddingSymm _)

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private theorem vanishing_order_algebra_map {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v) (x : F) :
    projectiveVanishingOrder w (algebraMap F L x) = relativeRamificationIndex (F := F) w * projectiveVanishingOrder v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  have h := HeightOneSpectrum.valuation_liesOver L v w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at h
  unfold projectiveVanishingOrder relativeRamificationIndex
  rw [← h, WithZero.log_pow]
  rw [nsmul_eq_mul]
  ring

theorem exists_fricke_difference_order_eq
    (hFrickeInv : frickeInvariance) (hFrickeExp : frickeIntegralExpansion) (hFrickeAux : frickeGaloisAction) (hFricke3 : frickeRelations)
    (hWpUnits : wpDifferenceUnits) (hOrbitPoly : orbitPolynomialIntegral) (hRigidity7 : matrixAgreementRigidity) (hSurjective7 : jSurjectiveOrbits)
    (hJRamification : jRamificationOrder) (hIndexJ : latticeJEqJ) (hExistsC2 : frickeFirstCoeffDifference) (hPuiseux : puiseuxRootBound)
    (hQExpPoly : QExpansionPolynomialInJ) (hSymmPoly : SymmetricFunctionsPolynomialInJ) (hTwoVarQExp : TwoVariableQExpansionPolynomialInJ)
    [FiniteDimensional F L] [IsGalois F L] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : CompatibleTorsionBasis F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v)
    (hOrdZero3 : projectiveVanishingOrder v (6 * p : F) = 0) (hWitness : 0 < -projectiveVanishingOrder v (jInv2 W) ∧ -projectiveVanishingOrder v (jInv2 W) < p) :
    ∃ a b : Fin 2 → ZMod p, a ≠ 0 ∧ b ≠ 0 ∧
      (p : ℤ) * projectiveVanishingOrder w (algebraicFrickeValue2 P.e 0 a - algebraicFrickeValue2 P.e 0 b) =
        (p - 1) * projectiveVanishingOrder w (algebraMap F L (jInv2 W)) := by
  have hpp : p.Prime := Fact.out
  have : Fact (1 < p) := ⟨hpp.one_lt⟩
  have hN : 0 < relativeRamificationIndex (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have h1 : IsInertiaAt2 w (1 : L ≃ₐ[F] L) := fun x _ => by
    simp only [AlgEquiv.one_apply, sub_self, map_zero]
    exact zero_lt_one
  obtain ⟨Ω, _, _, _, ν, -, hν, -⟩ := exists_alg_closed_inertia_lift h1
  set ν' : AddValuation L (WithTop ℝ) := ν.comap (algebraMap L Ω) with hν'
  have hValRestriction : ∀ y, ν' y = ν (algebraMap L Ω y) := fun y => rfl
  have hOrderSixPZero : projectiveVanishingOrder w (6 * p : L) = 0 := by
    have h := vanishing_order_algebra_map hwv (6 * p : F)
    rw [map_mul, map_ofNat, map_natCast, hOrdZero3, mul_zero] at h
    exact h
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have hValSixPZero : ν' (6 * p : L) = 0 := by
    rw [hValRestriction, hν _ (mul_ne_zero (by norm_num) hpL), hOrderSixPZero]
    simp
  have h2 : ν' (2 : L) = 0 := by
    refine add_valuation_eq_zero_of_mul_eq_zero ν' (by exact_mod_cast add_valuation_natCast_nonneg ν' 2)
      (by exact_mod_cast add_valuation_natCast_nonneg ν' (3 * p)) ?_
    rw [← hValSixPZero]
    congr 1
    push_cast
    ring
  have hValPZero : ν' (p : L) = 0 := by
    refine add_valuation_eq_zero_of_mul_eq_zero ν' (add_valuation_natCast_nonneg ν' p) (by exact_mod_cast add_valuation_natCast_nonneg ν' 6) ?_
    rw [← hValSixPZero]
    congr 1
    ring
  have hValTwelvePZero : ν' (12 * p : L) = 0 := by
    rw [show (12 * p : L) = 2 * (6 * p) by ring, ν'.map_mul, h2, hValSixPZero, zero_add]
  obtain ⟨κ, hκ, hκν⟩ := exists_integral_cyclotomic_lift (ι := ι) hζ ν'
  set zeta : ℂ := ZMod.stdAddChar (1 : ZMod p) with hCharPow2
  have hZetaMem : zeta ∈ cyclotomicIntegers p := Subring.subset_closure (Set.mem_singleton _)
  set z₁ : cyclotomicIntegers p := ⟨zeta, hZetaMem⟩ with hz₁
  set η : L := κ z₁ with hη
  have hEtaMapsToZeta : ι η = zeta := hκ z₁
  have hZetaPowP : zeta ^ p = 1 := by
    rw [hCharPow2, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hZetaNeOne : zeta ≠ 1 := by
    rw [hCharPow2, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))]
    exact fun h => one_ne_zero (ZMod.injective_stdAddChar h)
  have hEtaPowP : η ^ p = 1 := ι.injective (by rw [map_pow, hEtaMapsToZeta, hZetaPowP, map_one])
  have hOneSubEtaNe : 1 - η ≠ 0 := fun h => hZetaNeOne (by rw [← hEtaMapsToZeta, ← sub_eq_zero.1 h, map_one])
  have hsum : ∑ k ∈ Finset.range p, η ^ k = 0 := by
    have h := mul_neg_geom_sum η p
    rw [hEtaPowP, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_left hOneSubEtaNe
  have hOneSubEtaMulSum : (1 - η) * ∑ k ∈ Finset.range p, ∑ j ∈ Finset.range k, η ^ j = p := by
    rw [Finset.mul_sum]
    simp_rw [mul_neg_geom_sum]
    rw [Finset.sum_sub_distrib, hsum]
    simp
  have hValEtaNonneg : 0 ≤ ν' η := hκν z₁
  have hValOneSubEtaZero : ν' (1 - η) = 0 := by
    refine add_valuation_eq_zero_of_mul_eq_zero ν' (le_trans (le_min (by simp) hValEtaNonneg) (ν'.map_sub _ _))
      ?_ (by rw [hOneSubEtaMulSum, hValPZero])
    refine ν'.map_le_sum fun k _ => ν'.map_le_sum fun j _ => ?_
    rw [ν'.map_pow]
    exact nsmul_nonneg hValEtaNonneg j
  obtain ⟨c, hc0, hcd, hL⟩ := hExistsC2 p (by omega)
  have hValCZero : ν' (c : L) = 0 := by
    obtain ⟨d₀, hd₀⟩ := hcd
    refine add_valuation_eq_zero_of_mul_eq_zero ν' (add_valuation_intCast_nonneg ν' c) (add_valuation_intCast_nonneg ν' d₀) ?_
    rw [← Int.cast_mul, ← hd₀]
    push_cast
    exact hValTwelvePZero
  set t : ℝ := (relativeRamificationIndex (F := F) w : ℝ) * ((-projectiveVanishingOrder v (jInv2 W) : ℤ) : ℝ) / p with ht
  have hTPos : 0 < t := div_pos (mul_pos (by exact_mod_cast hN) (Int.cast_pos.2 hWitness.1))
    (by exact_mod_cast hpp.pos)
  obtain ⟨-, x, g, -, -, hGSpec, hM⟩ := exists_cusp_parameter_and_root hFrickeInv hFrickeExp hFrickeAux hFricke3 hWpUnits hOrbitPoly hRigidity7 hSurjective7 hJRamification hIndexJ
    hPuiseux hQExpPoly hSymmPoly hTwoVarQExp hΔ hp hζ P hwv hOrdZero3 hWitness.1 ν hν κ hκ (t + 1)
  have hMapCastEqMapMatrix : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      M.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix M := fun M => rfl
  have hMapMulInv : (g.1.map ((↑) : ℤ → ZMod p)) * ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)) = 1 := by
    rw [hMapCastEqMapMatrix, hMapCastEqMapMatrix, ← map_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, map_one]
  have hMulVecComposition : ∀ a₀ : Fin 2 → ZMod p, (g.1.map ((↑) : ℤ → ZMod p)).mulVec
      (((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a₀) = a₀ := fun a₀ => by
    rw [Matrix.mulVec_mulVec, hMapMulInv, Matrix.one_mulVec]
  have hInvMulVecNe : ∀ s : ZMod p, (((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![s, -1]) ≠ 0 := by
    intro s h
    have h' := hMulVecComposition ![s, -1]
    rw [h, Matrix.mulVec_zero] at h'
    exact (neg_ne_zero.2 (one_ne_zero : (1 : ZMod p) ≠ 0)) (by simpa using (congrFun h' 1).symm)
  have hne' : ∀ s : ZMod p, (![s, -1] : Fin 2 → ZMod p) ≠ 0 := fun s h => by
    simpa using congrFun h 1
  set a := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![0, -1] with ha
  set b := ((g⁻¹ : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec ![1, -1] with hb
  obtain ⟨β, hβ, hBetaSpec⟩ := hFrickeExp 0 p ![0, -1] (hne' 0)
  obtain ⟨β', hβ', hBetaPrimeSpec⟩ := hFrickeExp 0 p ![1, -1] (hne' 1)
  obtain ⟨hBetaRelation, hBetaPrimeRelation⟩ := hL 0 1 β β' hBetaSpec hBetaPrimeSpec
  set B : ℕ → cyclotomicIntegers p := fun i => ⟨β i, hβ i⟩ with hB
  set B' : ℕ → cyclotomicIntegers p := fun i => ⟨β' i, hβ' i⟩ with hB'
  obtain ⟨D₁, hDSpec⟩ := hM 0 a B (hInvMulVecNe 0) (by rw [hMulVecComposition]; exact hBetaSpec)
  obtain ⟨D₂, hDPrimeSpec⟩ := hM 0 b B' (hInvMulVecNe 1) (by rw [hMulVecComposition]; exact hBetaPrimeSpec)
  set m := max D₁ D₂ with hm
  have hFirstSuccBound := hDSpec (m + 1) (by omega)
  have hSecondSuccBound := hDPrimeSpec (m + 1) (by omega)
  have hB0 : B 0 - B' 0 = 0 := by
    rw [sub_eq_zero]
    exact Subtype.ext hBetaRelation
  have hB1 : B 1 - B' 1 = (c : cyclotomicIntegers p) * (1 - z₁) := by
    apply Subtype.ext
    simp only [B, B', z₁, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, OneMemClass.coe_one,
      SubringClass.coe_intCast]
    rw [hBetaPrimeRelation, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one]
    rfl
  set f : ℕ → Ω := fun i => algebraMap L Ω (κ (B i - B' i)) * x ^ i with hf
  set u : Ω := algebraMap L Ω (κ (B 1 - B' 1)) with hu
  set R : Ω := ∑ i ∈ Finset.range m, f (i + 1 + 1) with hR
  have hsplit : ∑ i ∈ Finset.range (m + 1 + 1), f i = u * x + R := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [f, hB0, map_zero, zero_mul, add_zero, zero_add, pow_one]
    ring
  set d : L := algebraicFrickeValue2 P.e 0 a - algebraicFrickeValue2 P.e 0 b with hd
  have hFrickeScaleZero : (frickeScale 0 p : L) = 12 * p := by simp [frickeScale]
  have hScaledDMulXPow : algebraMap L Ω ((frickeScale 0 p : L) * d) * x ^ p =
      u * x + ((algebraMap L Ω ((frickeScale 0 p : L) * algebraicFrickeValue2 P.e 0 a) * x ^ p -
        ∑ i ∈ Finset.range (m + 1 + 1), algebraMap L Ω (κ (B i)) * x ^ i) -
        (algebraMap L Ω ((frickeScale 0 p : L) * algebraicFrickeValue2 P.e 0 b) * x ^ p -
        ∑ i ∈ Finset.range (m + 1 + 1), algebraMap L Ω (κ (B' i)) * x ^ i) + R) := by
    rw [← add_assoc, add_comm (u * x), add_assoc, ← hsplit]
    simp only [f, map_sub, sub_mul, Finset.sum_sub_distrib, hd, mul_sub]
    ring
  have hTwiceTLeValR : ((2 * t : ℝ) : WithTop ℝ) ≤ ν R := by
    refine ν.map_le_sum fun i _ => ?_
    simp only [f]
    rw [ν.map_mul, ν.map_pow, hGSpec, ← WithTop.coe_nsmul, nsmul_eq_mul]
    calc ((2 * t : ℝ) : WithTop ℝ) ≤ (((i + 1 + 1 : ℕ) : ℝ) * t : ℝ) := by
          refine WithTop.coe_le_coe.2 ?_
          push_cast
          nlinarith
      _ ≤ _ := le_add_of_nonneg_left (hκν _)
  have hValSubLower := ν.map_le_sub hFirstSuccBound hSecondSuccBound
  have hValUZero : ν u = 0 := by
    rw [hu, ← hValRestriction, hB1, map_mul, map_intCast, map_sub, map_one, ν'.map_mul, hValCZero, zero_add]
    exact hValOneSubEtaZero
  have hValComparison := valuation_unit_mul_add_higher_terms ν hTPos hGSpec hValUZero hTwiceTLeValR hValSubLower (by linarith : t < t + 1)
  rw [← hScaledDMulXPow, ν.map_mul, ν.map_pow, hGSpec, ← hValRestriction, ν'.map_mul, hFrickeScaleZero, hValTwelvePZero, zero_add] at hValComparison
  have hDNe : d ≠ 0 := by
    rintro h0
    rw [h0, ν'.map_zero, WithTop.top_add] at hValComparison
    exact WithTop.top_ne_coe hValComparison
  rw [hValRestriction, hν d hDNe, ← WithTop.coe_nsmul, ← WithTop.coe_add] at hValComparison
  have hOrderDAddPT : (projectiveVanishingOrder w d : ℝ) + p * t = t := by
    have := WithTop.coe_inj.1 hValComparison
    rwa [nsmul_eq_mul] at this
  refine ⟨a, b, hInvMulVecNe 0, hInvMulVecNe 1, ?_⟩
  rw [vanishing_order_algebra_map hwv]
  have hPCastNe : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpp.ne_zero
  have h3 : t * p = (relativeRamificationIndex (F := F) w : ℝ) * ((-projectiveVanishingOrder v (jInv2 W) : ℤ) : ℝ) := by
    rw [ht]
    field_simp
  have key : (p : ℝ) * (projectiveVanishingOrder w d : ℝ) =
      ((p : ℝ) - 1) * ((relativeRamificationIndex (F := F) w : ℝ) * (projectiveVanishingOrder v (jInv2 W) : ℝ)) := by
    push_cast at h3
    linear_combination (p : ℝ) * hOrderDAddPT - ((p : ℝ) - 1) * h3
  exact_mod_cast key

end ArithmeticResults
