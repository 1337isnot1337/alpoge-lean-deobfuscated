/- Reading edition
Combines division polynomial criteria and power series congruences to control the local
truncation error of the quotient j-expression near 0 or 1728.
-/

module
public import P.Consequences.L.LocalTorsionSeriesApproximation
public import P.Consequences.P.PowerSeriesRootLiftingAndApproximation
public import P.Consequences.T.TruncatedEvaluationModuloPowers

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

private theorem familyCurve_map2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (specialJFamily j₀ t).map f = specialJFamily j₀ (f t) := by
  unfold specialJFamily
  split_ifs <;> ext <;> simp [WeierstrassCurve.map, map_ofNat]

private theorem map_special_prePsi {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (j₀ : ℤ) (t : R) (n : ℤ) :
    ((specialJFamily j₀ t).preΨ n).map f = (specialJFamily j₀ (f t)).preΨ n := by
  rw [← WeierstrassCurve.map_preΨ, familyCurve_map2]

private def specialJDenominator {R : Type} [CommRing R] (j₀ : ℤ) (t : R) : R :=
  if j₀ = 1728 then 1 - t ^ 2 else t ^ 3 - 1

private def specialJExponent (j₀ : ℤ) : ℕ := if j₀ = 1728 then 2 else 3

private theorem map_special_j_denominator {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (j₀ : ℤ) (t : R) : f (specialJDenominator j₀ t) = specialJDenominator j₀ (f t) := by
  unfold specialJDenominator
  split_ifs <;> simp

private theorem special_j_discriminant {R : Type} [CommRing R] (j₀ : ℤ) (t : R) :
    (specialJFamily j₀ t).Δ = 1259712 * specialJDenominator j₀ t := by
  unfold specialJFamily specialJDenominator
  split_ifs <;> simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

private theorem special_j_c4 {R : Type} [CommRing R] (j₀ : ℤ) (t : R) :
    (specialJFamily j₀ t).c₄ = if j₀ = 1728 then 1296 else 1296 * t := by
  unfold specialJFamily
  split_ifs <;> simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] <;> ring

private theorem special_j_difference {K : Type} [Field K] (j₀ : ℤ) (t : K)
    (hj : j₀ = 0 ∨ j₀ = 1728) (hd : specialJDenominator j₀ t ≠ 0) (hΔ : (specialJFamily j₀ t).Δ ≠ 0) :
    jInv2 (specialJFamily j₀ t) - j₀ = 1728 * t ^ specialJExponent j₀ / specialJDenominator j₀ t := by
  rw [jInv2, div_sub' hΔ, div_eq_div_iff hΔ hd, special_j_discriminant, special_j_c4]
  rcases hj with rfl | rfl <;> simp [specialJExponent, specialJDenominator] <;> ring

private def quotientJNumerator {R : Type} [CommRing R] (W : WeierstrassCurve R) (p : ℕ)
    (x : ℕ → R) : R :=
  (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) ^ 3 *
    (∏ k ∈ Finset.Ico 1 p, importedTwoCubic W (x k)) ^ 2

private theorem map_quotient_j_numerator {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve R) (p : ℕ) (x : ℕ → R) :
    f (quotientJNumerator W p x) = quotientJNumerator (W.map f) p (fun k => f (x k)) := by
  simp [quotientJNumerator, importedTwoCubic, map_sum, map_prod, map_ofNat]

private theorem quotient_j_numerator_congr {R : Type} [CommRing R] (W : WeierstrassCurve R) (p : ℕ)
    {x y : ℕ → R} (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) :
    quotientJNumerator W p x = quotientJNumerator W p y := by
  unfold quotientJNumerator
  rw [Finset.sum_congr rfl fun k hk => by rw [h k hk],
    Finset.prod_congr rfl fun k hk => by rw [h k hk]]

private theorem quotient_j_eq_numerator_div {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (hp : 1 ≤ p) (T : W.toAffine.Point) :
    torsionInvariant W p T = quotientJNumerator W p (fun k => (k • T).xRep 0) / W.Δ ^ p := by
  unfold torsionInvariant normalizedTorsionProduct quotientJNumerator
  rw [mul_div_assoc', div_div, ← pow_succ, Nat.sub_add_cancel hp]

private theorem special_j_series_units {R : Type} [CommRing R] (j₀ : ℤ) (hSix9 : IsUnit (6 : R)) :
    IsUnit (specialJDenominator j₀ (X : R⟦X⟧)) ∧ IsUnit (specialJFamily j₀ (X : R⟦X⟧)).Δ := by
  have h2 : IsUnit (2 : R) :=
    isUnit_of_mul_isUnit_left (by norm_num; exact hSix9 : IsUnit ((2 : R) * 3))
  have h3 : IsUnit (3 : R) :=
    isUnit_of_mul_isUnit_right (by norm_num; exact hSix9 : IsUnit ((2 : R) * 3))
  have hc : IsUnit (1259712 : R) := by
    rw [show (1259712 : R) = 2 ^ 6 * 3 ^ 9 by norm_num]; exact (h2.pow 6).mul (h3.pow 9)
  have hDenomUnit : IsUnit (specialJDenominator j₀ (X : R⟦X⟧)) := by
    rw [isUnit_iff_constantCoeff, map_special_j_denominator, constantCoeff_X]
    unfold specialJDenominator
    split_ifs <;> simp
  exact ⟨hDenomUnit, by rw [special_j_discriminant]; exact (hc.map (PowerSeries.C (R := R))).mul hDenomUnit⟩

private theorem mem_maximalIdeal_of_valuation_lt_one {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (a : v.valuationSubring) (h : v a < 1) :
    a ∈ IsLocalRing.maximalIdeal v.valuationSubring := by
  rintro ⟨u, rfl⟩
  have h1 : v ((u : v.valuationSubring) : L) *
      v (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) = 1 := by
    have e : ((u : v.valuationSubring) : L) *
        (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) = 1 :=
      congrArg (fun x : v.valuationSubring => (x : L)) u.mul_inv
    rw [← map_mul, e, map_one]
  have h2 : v (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring) : L) ≤ 1 :=
    (((u⁻¹ : (v.valuationSubring)ˣ) : v.valuationSubring)).2
  exact absurd h1 (lt_of_le_of_lt (mul_le_of_le_one_right' h2) h).ne

private theorem isUnit_of_valuation_eq_one {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (a : v.valuationSubring)
    (h : v a = 1) : IsUnit a := by
  have ha : (a : L) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
  have hinv : (a : L)⁻¹ ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, h, inv_one]
  refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
  simp [ha]

private noncomputable def integralSeriesToLaurent2 {L : Type} [Field L] (A : ValuationSubring L) :
    A⟦X⟧ →+* LaurentSeries L :=
  (HahnSeries.ofPowerSeries ℤ L).comp (PowerSeries.map (algebraMap A L))

private theorem integral_series_to_laurent_injective {L : Type} [Field L] (A : ValuationSubring L) :
    Function.Injective (integralSeriesToLaurent2 A) := by
  intro a b h
  unfold integralSeriesToLaurent2 at h
  rw [RingHom.comp_apply, RingHom.comp_apply] at h
  exact PowerSeries.map_injective _ (fun x y hxy => Subtype.ext hxy)
    (HahnSeries.ofPowerSeries_injective h)

private theorem integral_series_to_laurent_X {L : Type} [Field L] (A : ValuationSubring L) :
    integralSeriesToLaurent2 A X = HahnSeries.single 1 1 := by
  simp [integralSeriesToLaurent2, HahnSeries.ofPowerSeries_X]

private theorem smul_ne_zero_and_order_smul_eq_zero {G : Type} [AddCommGroup G] {P : G} {p k : ℕ} (hP : addOrderOf P = p)
    (hk : 0 < k) (hkp : k < p) : k • P ≠ 0 ∧ p • (k • P) = 0 := by
  refine ⟨nsmul_ne_zero_of_lt_addOrderOf hk.ne' (hP ▸ hkp), ?_⟩
  rw [← mul_nsmul, mul_comm, mul_nsmul, ← hP, addOrderOf_nsmul_eq_zero, nsmul_zero]

private theorem torsion_x_truncation_congruence {L : Type} [Field L] [CharZero L]
    (A : ValuationSubring L) (hDiv : OddDivisionPolynomialCriterion)
    (j₀ : ℤ) (p : ℕ) (hp : p.Prime) (hFiveLe9 : 5 ≤ p) (t₀ : A)
    (ht₀ : t₀ ∈ IsLocalRing.maximalIdeal A)
    (hDeltaNe25 : (specialJFamily j₀ (t₀ : L)).Δ ≠ 0)
    (hDeltaMap : (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0)
    (genericPoint6 : (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (hGenOrder : addOrderOf genericPoint6 = p) (T : (specialJFamily j₀ (t₀ : L)).toAffine.Point)
    (hT : addOrderOf T = p) (k : ℕ) (hk : 0 < k) (hkp : k < p) (ξ : A⟦X⟧)
    (hξ : (k • genericPoint6).xRep 0 = integralSeriesToLaurent2 A ξ) (y : A)
    (hy : (k • T).xRep 0 = y)
    (hya : y - constantCoeff ξ ∈ IsLocalRing.maximalIdeal A)
    (hDerivUnit5 : IsUnit (((specialJFamily j₀ (0 : A)).preΨ p).derivative.eval
      (constantCoeff ξ))) (n : ℕ) :
    t₀ ^ n ∣ y - (trunc n ξ).eval t₀ := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨witness13, hWitnessSpec13⟩ := smul_ne_zero_and_order_smul_eq_zero hGenOrder hk hkp
  obtain ⟨hkTors, hpT⟩ := smul_ne_zero_and_order_smul_eq_zero hT hk hkp
  set f := (specialJFamily j₀ (Polynomial.X : Polynomial A)).preΨ p with hf
  refine pow_dvd_sub_trunc_eval_of_root f (constantCoeff ξ) ?_ rfl ?_ ht₀ hya ?_ n
  · rw [hf, map_special_prePsi, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    exact hDerivUnit5
  · apply integral_series_to_laurent_injective
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hf, map_special_prePsi]
    have hX : ((integralSeriesToLaurent2 A).comp Polynomial.coeToPowerSeries.ringHom)
        Polynomial.X = HahnSeries.single 1 1 := by
      rw [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
        integral_series_to_laurent_X]
    rw [hX, ← hξ]
    have hpf : ((p : ℕ) : LaurentSeries L) ≠ 0 := by
      rw [← map_natCast (HahnSeries.C : L →+* LaurentSeries L)]
      exact (map_ne_zero_iff _ HahnSeries.C_injective).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
    exact (hDiv _ _ (k • genericPoint6) p hDeltaMap hodd hpf witness13).mp hWitnessSpec13
  · apply (fun a b (h : algebraMap A L a = algebraMap A L b) =>
      Subtype.ext h)
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hf, map_special_prePsi]
    have hX : ((algebraMap A L).comp (Polynomial.evalRingHom t₀))
        Polynomial.X = (t₀ : L) := by simp
    rw [hX, show algebraMap A L y = (k • T).xRep 0 from hy.symm]
    exact (hDiv _ _ (k • T) p hDeltaNe25 hodd (Nat.cast_ne_zero.mpr hp.ne_zero) hkTors).mp hpT

private theorem quotient_j_remainder_coeff_zero {L : Type} [Field L] (A : ValuationSubring L)
    (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) (hp : p.Prime)
    (hSix9 : IsUnit (6 : A))
    (genericPoint6 : (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (ξ : ℕ → A⟦X⟧) (hξ : ∀ k, 0 < k → k < p → (k • genericPoint6).xRep 0 = integralSeriesToLaurent2 A (ξ k))
    (numFactor : A⟦X⟧) (hDA : numFactor * specialJDenominator j₀ (X : A⟦X⟧) = 1728 * X ^ specialJExponent j₀)
    (ψ : A⟦X⟧) (μ : ℕ) (g : L⟦X⟧)
    (hg : torsionInvariant (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p genericPoint6 - j₀ -
        Polynomial.aeval (jInv2 (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀)
          (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      (jInv2 (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L g) :
    ∀ i < specialJExponent j₀ * μ, coeff i (quotientJNumerator (specialJFamily j₀ (X : A⟦X⟧)) p ξ -
      (specialJFamily j₀ (X : A⟦X⟧)).Δ ^ p * ((j₀ : A⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C numFactor)) =
        0 := by
  intro i hi
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hinj : Function.Injective (algebraMap A L) := fun a b h => Subtype.ext h
  obtain ⟨hDenomUnit, hUnitAux10⟩ := special_j_series_units j₀ hSix9
  obtain ⟨specialCurve, hCurveEq⟩ : ∃ W : WeierstrassCurve A⟦X⟧, W = specialJFamily j₀ (X : A⟦X⟧) := ⟨_, rfl⟩
  rw [← hCurveEq]
  rw [← hCurveEq] at hUnitAux10
  have hCurveMap : specialCurve.map (integralSeriesToLaurent2 A) = specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L) := by
    rw [hCurveEq, familyCurve_map2, integral_series_to_laurent_X]
  have hDeltaMap : (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ = integralSeriesToLaurent2 A specialCurve.Δ := by
    rw [← WeierstrassCurve.map_Δ, hCurveMap]
  have hDeltaSeriesNe : (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0 := by
    rw [hDeltaMap]; exact (map_ne_zero_iff _ (integral_series_to_laurent_injective A)).mpr hUnitAux10.ne_zero
  have hsF : specialJDenominator j₀ (HahnSeries.single 1 1 : LaurentSeries L) =
      integralSeriesToLaurent2 A (specialJDenominator j₀ (X : A⟦X⟧)) := by
    rw [map_special_j_denominator, integral_series_to_laurent_X]
  have hDenomNe : specialJDenominator j₀ (HahnSeries.single 1 1 : LaurentSeries L) ≠ 0 := by
    rw [hsF]; exact (map_ne_zero_iff _ (integral_series_to_laurent_injective A)).mpr hDenomUnit.ne_zero
  have hJDiff : jInv2 (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀ =
      integralSeriesToLaurent2 A numFactor := by
    rw [special_j_difference j₀ _ hj hDenomNe hDeltaSeriesNe, div_eq_iff hDenomNe, hsF, ← map_mul, hDA, map_mul,
      map_pow, integral_series_to_laurent_X, map_ofNat]
  have hQ : torsionInvariant (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p genericPoint6 *
      (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ^ p =
        integralSeriesToLaurent2 A (quotientJNumerator specialCurve p ξ) := by
    rw [quotient_j_eq_numerator_div _ p hp1, div_mul_cancel₀ _ (pow_ne_zero _ hDeltaSeriesNe), map_quotient_j_numerator,
      hCurveMap]
    exact quotient_j_numerator_congr _ p fun k hk => by
      rw [Finset.mem_Ico] at hk; exact hξ k (by omega) hk.2
  have hE : Polynomial.aeval (integralSeriesToLaurent2 A numFactor) (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      integralSeriesToLaurent2 A ((trunc μ ψ).eval₂ PowerSeries.C numFactor) := by
    rw [trunc_map, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
    congr 1
    refine RingHom.ext fun a => ?_
    simp only [integralSeriesToLaurent2, RingHom.comp_apply, PowerSeries.map_C, HahnSeries.ofPowerSeries_C]
    simp [HahnSeries.algebraMap_apply', HahnSeries.ofPowerSeries_C]
  rw [hJDiff, hE] at hg
  obtain ⟨denomUnit2, hdU⟩ := hDenomUnit
  have hWeightEq : numFactor = 1728 * X ^ specialJExponent j₀ * ((denomUnit2⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧) := by
    rw [← hDA, ← hdU, mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨V, hV⟩ : ∃ V : A⟦X⟧, V = (1728 * ((denomUnit2⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧)) ^ μ * specialCurve.Δ ^ p :=
    ⟨_, rfl⟩
  have hPowerFactor : numFactor ^ μ * specialCurve.Δ ^ p = X ^ (specialJExponent j₀ * μ) * V := by
    rw [hV, hWeightEq, pow_mul]; ring
  obtain ⟨B, hBDef⟩ : ∃ B : A⟦X⟧, B = quotientJNumerator specialCurve p ξ -
      specialCurve.Δ ^ p * ((j₀ : A⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C numFactor) := ⟨_, rfl⟩
  rw [← hBDef]
  have hB : integralSeriesToLaurent2 A B = integralSeriesToLaurent2 A (numFactor ^ μ * specialCurve.Δ ^ p) * HahnSeries.ofPowerSeries ℤ L g := by
    rw [hBDef, map_sub, map_mul, map_pow, map_add, map_intCast, ← hQ, ← hDeltaMap, map_mul, map_pow,
      map_pow, ← hDeltaMap]
    linear_combination ((specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ^ p) * hg
  have hMapB : PowerSeries.map (algebraMap A L) B =
      X ^ (specialJExponent j₀ * μ) * (PowerSeries.map (algebraMap A L) V * g) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [hPowerFactor] at hB
    change HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap A L) B) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.map (algebraMap A L) (X ^ (specialJExponent j₀ * μ) * V)) *
        HahnSeries.ofPowerSeries ℤ L g at hB
    rw [hB, ← map_mul]
    congr 1
    rw [map_mul, map_pow, PowerSeries.map_X, mul_assoc]
  have hdvd : (X : L⟦X⟧) ^ (specialJExponent j₀ * μ) ∣ PowerSeries.map (algebraMap A L) B := ⟨_, hMapB⟩
  have h0 := PowerSeries.X_pow_dvd_iff.mp hdvd i hi
  rw [coeff_map] at h0
  exact hinj (by rw [h0, map_zero])

private theorem specialized_remainder_dvd {R : Type} [CommRing R] (j₀ : ℤ) (p : ℕ) (t₀ : R)
    (ξ : ℕ → R⟦X⟧) (y : ℕ → R)
    (hy : ∀ k, 0 < k → k < p → ∀ n, t₀ ^ n ∣ y k - (trunc n (ξ k)).eval t₀)
    (numFactor : R⟦X⟧) (hDA : numFactor * specialJDenominator j₀ (X : R⟦X⟧) = 1728 * X ^ specialJExponent j₀)
    (D₀ : R) (hDZeroSpec2 : D₀ * specialJDenominator j₀ t₀ = 1728 * t₀ ^ specialJExponent j₀)
    (hd₀ : IsUnit (specialJDenominator j₀ t₀)) (ψ : R⟦X⟧) (μ : ℕ)
    (hB : ∀ i < specialJExponent j₀ * μ, coeff i (quotientJNumerator (specialJFamily j₀ (X : R⟦X⟧)) p ξ -
      (specialJFamily j₀ (X : R⟦X⟧)).Δ ^ p * ((j₀ : R⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C numFactor)) = 0) :
    t₀ ^ (specialJExponent j₀ * μ) ∣ quotientJNumerator (specialJFamily j₀ t₀) p y -
      (specialJFamily j₀ t₀).Δ ^ p * ((j₀ : R) + (trunc μ ψ).eval D₀) := by
  obtain ⟨n, hn⟩ : ∃ n, n = specialJExponent j₀ * μ := ⟨_, rfl⟩
  rw [← hn] at hB ⊢
  obtain ⟨B, hBDef⟩ : ∃ B, B = quotientJNumerator (specialJFamily j₀ (X : R⟦X⟧)) p ξ -
      (specialJFamily j₀ (X : R⟦X⟧)).Δ ^ p * ((j₀ : R⟦X⟧) + (trunc μ ψ).eval₂ PowerSeries.C numFactor) :=
    ⟨_, rfl⟩
  rw [← hBDef] at hB
  have hB0 : truncEvalHom t₀ n B = 0 := by
    have hTruncB : trunc n B = 0 := by
      ext i
      rw [coeff_trunc, Polynomial.coeff_zero]
      split_ifs with hi
      · exact hB i hi
      · rfl
    rw [trunc_tower_eval_hom_apply, hTruncB, Polynomial.eval_zero, map_zero]
  have hMapCurve : (specialJFamily j₀ (X : R⟦X⟧)).map (truncEvalHom t₀ n) =
      (specialJFamily j₀ t₀).map (Ideal.Quotient.mk (Ideal.span {t₀ ^ n})) := by
    rw [familyCurve_map2, familyCurve_map2, trunc_tower_eval_hom_X]
  have hEvalCurve : truncEvalHom t₀ n (quotientJNumerator (specialJFamily j₀ (X : R⟦X⟧)) p ξ) =
      Ideal.Quotient.mk _ (quotientJNumerator (specialJFamily j₀ t₀) p y) := by
    rw [map_quotient_j_numerator, hMapCurve, map_quotient_j_numerator]
    refine quotient_j_numerator_congr _ _ fun k hk => ?_
    obtain ⟨hkLower, hkp⟩ := Finset.mem_Ico.mp hk
    rw [trunc_tower_eval_hom_apply]
    exact quotient_eq_of_pow_dvd_sub (dvd_sub_comm.mp (hy k hkLower hkp n))
  have hΔ : truncEvalHom t₀ n (specialJFamily j₀ (X : R⟦X⟧)).Δ =
      Ideal.Quotient.mk _ (specialJFamily j₀ t₀).Δ := by
    rw [← WeierstrassCurve.map_Δ, hMapCurve, WeierstrassCurve.map_Δ]
  have hden : truncEvalHom t₀ n (specialJDenominator j₀ (X : R⟦X⟧)) =
      Ideal.Quotient.mk _ (specialJDenominator j₀ t₀) := by
    rw [map_special_j_denominator, map_special_j_denominator, trunc_tower_eval_hom_X]
  have hEvalD3 : truncEvalHom t₀ n numFactor = Ideal.Quotient.mk _ D₀ := by
    have h1 : truncEvalHom t₀ n numFactor * truncEvalHom t₀ n (specialJDenominator j₀ (X : R⟦X⟧)) =
        Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) D₀ *
          Ideal.Quotient.mk _ (specialJDenominator j₀ t₀) := by
      rw [← map_mul, hDA, ← map_mul, hDZeroSpec2, map_mul, map_mul, map_pow, map_pow,
        trunc_tower_eval_hom_X, map_ofNat, map_ofNat]
    rw [hden] at h1
    exact (hd₀.map _).mul_left_inj.mp h1
  have hC : (truncEvalHom t₀ n).comp (PowerSeries.C (R := R)) =
      Ideal.Quotient.mk (Ideal.span {t₀ ^ n}) := RingHom.ext (trunc_tower_eval_hom_C t₀ n)
  have hEvalTrunc : truncEvalHom t₀ n ((trunc μ ψ).eval₂ PowerSeries.C numFactor) =
      Ideal.Quotient.mk _ ((trunc μ ψ).eval D₀) := by
    rw [Polynomial.hom_eval₂, hEvalD3, hC, Polynomial.eval₂_at_apply]
  rw [hBDef, map_sub, map_mul, map_pow, map_add, map_intCast, hEvalCurve, hΔ, hEvalTrunc] at hB0
  apply pow_dvd_sub_of_quotient_eq
  rw [map_mul, map_pow, map_add, map_intCast]
  exact sub_eq_zero.mp hB0

private theorem quotient_j_error_factorization {L : Type} [Field L] [CharZero L] (A : ValuationSubring L)
    (hDiv : OddDivisionPolynomialCriterion) (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (p : ℕ) (hp : p.Prime)
    (hFiveLe9 : 5 ≤ p) (hSix9 : IsUnit (6 : A)) (t₀ : A) (ht₀ : t₀ ∈ IsLocalRing.maximalIdeal A)
    (genericPoint6 : (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L)).toAffine.Point)
    (hGenOrder : addOrderOf genericPoint6 = p) (T : (specialJFamily j₀ (t₀ : L)).toAffine.Point)
    (hT : addOrderOf T = p) (ξ : ℕ → A⟦X⟧) (y : ℕ → A)
    (hξ : ∀ k, 0 < k → k < p → (k • genericPoint6).xRep 0 = integralSeriesToLaurent2 A (ξ k))
    (hy : ∀ k, 0 < k → k < p → (k • T).xRep 0 = y k)
    (hya : ∀ k, 0 < k → k < p → y k - constantCoeff (ξ k) ∈ IsLocalRing.maximalIdeal A)
    (hDerivUnit5 : ∀ k, 0 < k → k < p → IsUnit (((specialJFamily j₀ (0 : A)).preΨ p).derivative.eval
      (constantCoeff (ξ k))))
    (ψ : A⟦X⟧) (μ : ℕ) (g : L⟦X⟧)
    (hg : torsionInvariant (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L)) p genericPoint6 - j₀ -
        Polynomial.aeval (jInv2 (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀)
          (trunc μ (PowerSeries.map (algebraMap A L) ψ)) =
      (jInv2 (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L)) - j₀) ^ μ *
        HahnSeries.ofPowerSeries ℤ L g) :
    ∃ c : A, (specialJFamily j₀ (t₀ : L)).Δ ^ p * (torsionInvariant (specialJFamily j₀ (t₀ : L)) p T - j₀ -
      (trunc μ (PowerSeries.map (algebraMap A L) ψ)).eval (jInv2 (specialJFamily j₀ (t₀ : L)) - j₀)) =
      (t₀ : L) ^ (specialJExponent j₀ * μ) * c := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hinj : Function.Injective (algebraMap A L) := fun a b h => Subtype.ext h
  obtain ⟨hDenomUnit, hUnitAux10⟩ := special_j_series_units j₀ hSix9
  obtain ⟨denomUnit2, hdU⟩ := hDenomUnit
  have hd₀ : IsUnit (specialJDenominator j₀ t₀) := by
    have hm : ∀ n : ℕ, 0 < n → t₀ ^ n ∈ nonunits A := fun n hn =>
      (IsLocalRing.mem_maximalIdeal _).mp (Ideal.pow_mem_of_mem _ ht₀ n hn)
    unfold specialJDenominator
    split_ifs
    · exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (hm 2 two_pos)
    · rw [← neg_sub]
      exact (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (hm 3 three_pos)).neg
  obtain ⟨denomUnit, hUnitSpec6⟩ := id hd₀
  obtain ⟨numFactor, hDA⟩ : ∃ D : A⟦X⟧,
      D = (1728 : A⟦X⟧) * X ^ specialJExponent j₀ * ((denomUnit2⁻¹ : (A⟦X⟧)ˣ) : A⟦X⟧) := ⟨_, rfl⟩
  have hDMul2 : numFactor * specialJDenominator j₀ (X : A⟦X⟧) = 1728 * X ^ specialJExponent j₀ := by
    rw [hDA, ← hdU, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨D₀, hDZeroSpec2⟩ : ∃ D : A, D = (1728 : A) * t₀ ^ specialJExponent j₀ * ((denomUnit⁻¹ : Aˣ) : A) :=
    ⟨_, rfl⟩
  have hDZeroMul : D₀ * specialJDenominator j₀ t₀ = 1728 * t₀ ^ specialJExponent j₀ := by
    rw [hDZeroSpec2, ← hUnitSpec6, mul_assoc, Units.inv_mul, mul_one]
  have hB := quotient_j_remainder_coeff_zero A j₀ hj p hp hSix9 genericPoint6 ξ hξ numFactor hDMul2 ψ μ g hg
  have hDenomMap : specialJDenominator j₀ (t₀ : L) = algebraMap A L (specialJDenominator j₀ t₀) :=
    (map_special_j_denominator (algebraMap A L) j₀ t₀).symm
  have hDenomNeL : specialJDenominator j₀ (t₀ : L) ≠ 0 := by
    rw [hDenomMap]; exact (map_ne_zero_iff _ hinj).mpr hd₀.ne_zero
  have hDeltaNe25 : (specialJFamily j₀ (t₀ : L)).Δ ≠ 0 := by
    rw [special_j_discriminant]; exact mul_ne_zero (by norm_num) hDenomNeL
  have hDeltaSeriesNe : (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries L)).Δ ≠ 0 := by
    rw [← integral_series_to_laurent_X, ← familyCurve_map2, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (integral_series_to_laurent_injective A)).mpr hUnitAux10.ne_zero
  have hy' : ∀ k, 0 < k → k < p → ∀ n, t₀ ^ n ∣ y k - (trunc n (ξ k)).eval t₀ :=
    fun k hk hkp n => torsion_x_truncation_congruence A hDiv j₀ p hp hFiveLe9 t₀ ht₀ hDeltaNe25 hDeltaSeriesNe genericPoint6 hGenOrder T hT k hk
      hkp (ξ k) (hξ k hk hkp) (y k) (hy k hk hkp) (hya k hk hkp) (hDerivUnit5 k hk hkp) n
  obtain ⟨c, hc'⟩ := specialized_remainder_dvd j₀ p t₀ ξ y hy' numFactor hDMul2 D₀ hDZeroMul hd₀ ψ μ hB
  refine ⟨c, ?_⟩
  have hcMap := congrArg (algebraMap A L) hc'
  rw [map_sub, map_mul, map_pow, map_add, map_intCast, map_quotient_j_numerator, familyCurve_map2,
    ← WeierstrassCurve.map_Δ, familyCurve_map2, ← Polynomial.eval_map_apply, map_mul, map_pow]
    at hcMap
  have hDivPolyMap : quotientJNumerator (specialJFamily j₀ (algebraMap A L t₀)) p (fun k => algebraMap A L (y k)) =
      torsionInvariant (specialJFamily j₀ (t₀ : L)) p T * (specialJFamily j₀ (t₀ : L)).Δ ^ p := by
    rw [quotient_j_eq_numerator_div _ p hp1, div_mul_cancel₀ _ (pow_ne_zero _ hDeltaNe25)]
    exact quotient_j_numerator_congr _ p fun k hk => by
      rw [Finset.mem_Ico] at hk; exact (hy k (by omega) hk.2).symm
  have hMapDZero : algebraMap A L D₀ = jInv2 (specialJFamily j₀ (t₀ : L)) - j₀ := by
    rw [special_j_difference j₀ _ hj hDenomNeL hDeltaNe25, eq_div_iff hDenomNeL, hDenomMap, ← map_mul, hDZeroMul, map_mul,
      map_pow, map_ofNat]
    rfl
  rw [trunc_map, ← hMapDZero]
  simp only [ValuationSubring.algebraMap_apply] at hcMap hDivPolyMap ⊢
  linear_combination hcMap - hDivPolyMap

private theorem eq_one_of_mul_eq_one_of_le_one {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ 1 * b := by gcongr
      _ = b := one_mul b

private theorem valuation_natCast_le_one3 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private theorem special_j_constants_valuation_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 6 = 1 ∧ w.valuation L 1728 = 1 ∧ w.valuation L 1259712 = 1 := by
  have hSix9 := valuation_natCast_le_one3 w 6
  push_cast at hSix9
  have hValOne := (eq_one_of_mul_eq_one_of_le_one hSix9 (valuation_natCast_le_one3 w p) (by rw [← map_mul, h])).1
  have h2 := valuation_natCast_le_one3 w 2
  have h3 := valuation_natCast_le_one3 w 3
  push_cast at h2 h3
  obtain ⟨e2, hThree⟩ := eq_one_of_mul_eq_one_of_le_one h2 h3 (by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, hValOne])
  refine ⟨hValOne, ?_, ?_⟩
  · rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, e2, hThree]; simp
  · rw [show (1259712 : L) = 2 ^ 6 * 3 ^ 9 by norm_num, map_mul, map_pow, map_pow, e2, hThree]; simp

private theorem special_j_denominator_valuation_one {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (ht : w.valuation L t₀ < 1) :
    w.valuation L (specialJDenominator j₀ t₀) = 1 := by
  unfold specialJDenominator
  split_ifs
  · exact Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num))
  · rw [← neg_sub, Valuation.map_neg]
    exact Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num))

private theorem exists_integral_power_series_lift {L : Type} [Field L] {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) (φ : L⟦X⟧)
    (h : ∀ n, v (coeff n φ) ≤ 1) :
    ∃ ψ : v.valuationSubring⟦X⟧, PowerSeries.map (algebraMap v.valuationSubring L) ψ = φ := by
  refine ⟨PowerSeries.mk fun n => ⟨coeff n φ, h n⟩, ?_⟩
  ext n
  simp [coeff_map]

theorem special_j_local_approximation : LocalApproximationOfTorsionInputs := by
  intro hDiv hNormBound hExpansionLemma hInt L _ _ w j₀ a b l θ t₀ p T P₀ hp hFiveLe9 hprime hSixP ht₀ hT hP₀ hMeasure
    hP0Spec2 hDerivUnit5
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨hSix9, h1728, hPrimeVal⟩ := special_j_constants_valuation_one w p hSixP
  obtain ⟨genericPoint6, x, hGenOrder, hx⟩ := hNormBound L j₀ p P₀ hj hp hFiveLe9 hP₀
  have hpNotDvdL : ¬ (p : ℤ) ∣ (l : ℤ) := by
    intro hdvd
    have hp1 : (p : ℤ) ∣ 1 := by
      rcases hprime.1 with h | h
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_pow hdvd two_ne_zero))] at this
      · have := h.2.2.2
        rwa [(Int.dvd_add_right (dvd_add (dvd_pow hdvd two_ne_zero) hdvd))] at this
    have := Int.eq_one_of_dvd_one (by positivity) hp1
    exact hp.one_lt.ne' (by exact_mod_cast this)
  obtain ⟨m, hm⟩ : ∃ m, m = l % p := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by
    intro h
    rw [hm] at h
    exact hpNotDvdL (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h))
  have hmp : m < p := hm ▸ Nat.mod_lt _ hp.pos
  have hSmulEq8 : l • genericPoint6 = m • genericPoint6 := by rw [hm, ← hGenOrder, mod_addOrderOf_nsmul]
  have hSmulPointEq : l • P₀ = m • P₀ := by rw [hm, ← hP₀, mod_addOrderOf_nsmul]
  obtain ⟨hx1, hc1, -⟩ := hx 1 one_pos hp.one_lt
  obtain ⟨hxm, hxmCoeff, -⟩ := hx m (Nat.pos_of_ne_zero hm0) hmp
  obtain ⟨u, φ, hu, hφ, hg⟩ := hExpansionLemma L p j₀ a b l θ genericPoint6 (x 1) (x m) hp hFiveLe9 hprime hGenOrder
    (by rw [← hx1, one_nsmul]) (by rw [hSmulEq8, hxm]) (by rw [hxmCoeff, hc1, ← hSmulPointEq, hMeasure, one_nsmul])
  have hIntApplied := hInt L w p j₀ u φ hp hFiveLe9 hSixP hu hφ
  refine ⟨u, φ, hu, hφ, fun μ => ⟨hIntApplied μ, ?_⟩⟩
  obtain ⟨g, hg⟩ := hg μ
  have hCoeffIntegral : ∀ k, 0 < k → k < p → ∀ n, w.valuation L (coeff n (x k)) ≤ 1 := fun k hk hkp =>
    (hx k hk hkp).2.2 inferInstance w hSixP (fun i hi hip => (hP0Spec2 i hi hip).1)
  have hlift : ∀ k, ∃ ξ : (w.valuation L).valuationSubring⟦X⟧, 0 < k → k < p →
      PowerSeries.map (algebraMap (w.valuation L).valuationSubring L) ξ = x k := by
    intro k
    by_cases h : 0 < k ∧ k < p
    · obtain ⟨ξ, hξ⟩ := exists_integral_power_series_lift _ (x k) (hCoeffIntegral k h.1 h.2)
      exact ⟨ξ, fun _ _ => hξ⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ξ hξ using hlift
  have hExistsIntegralY : ∀ k, ∃ y : (w.valuation L).valuationSubring, 0 < k → k < p →
      (y : L) = (k • T).xRep 0 := by
    intro k
    by_cases h : 0 < k ∧ k < p
    · obtain ⟨h1, h2⟩ := hP0Spec2 k h.1 h.2
      have hWitness : w.valuation L ((k • T).xRep 0) ≤ 1 := by
        rw [show (k • T).xRep 0 = ((k • T).xRep 0 - (k • P₀).xRep 0) + (k • P₀).xRep 0 by ring]
        exact (Valuation.map_add _ _ _).trans (max_le h2.le h1)
      exact ⟨⟨_, hWitness⟩, fun _ _ => rfl⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose y hy using hExistsIntegralY
  obtain ⟨ψ, hψ⟩ := exists_integral_power_series_lift _ φ hIntApplied
  rw [← hψ] at hg
  have hcc : ∀ k, 0 < k → k < p →
      ((constantCoeff (ξ k) : (w.valuation L).valuationSubring) : L) = (k • P₀).xRep 0 := by
    intro k hk hkp
    rw [← (hx k hk hkp).2.1, ← hξ k hk hkp, constantCoeff_map3]
    rfl
  have hSixUnit : IsUnit (6 : (w.valuation L).valuationSubring) := by
    refine isUnit_of_valuation_eq_one _ _ ?_
    rw [← ValuationSubring.algebraMap_apply, map_ofNat, hSix9]
  obtain ⟨c, hc⟩ := quotient_j_error_factorization (w.valuation L).valuationSubring hDiv j₀ hj p hp hFiveLe9 hSixUnit
    ⟨t₀, ht₀.le⟩ (mem_maximalIdeal_of_valuation_lt_one _ _ ht₀) genericPoint6 hGenOrder T hT ξ y
    (fun k hk hkp => by
      simp only [integralSeriesToLaurent2, RingHom.comp_apply, hξ k hk hkp]
      exact (hx k hk hkp).1)
    (fun k hk hkp => (hy k hk hkp).symm)
    (fun k hk hkp => by
      refine mem_maximalIdeal_of_valuation_lt_one _ _ ?_
      have e : (((y k - constantCoeff (ξ k) : (w.valuation L).valuationSubring)) : L) =
          (k • T).xRep 0 - (k • P₀).xRep 0 := by
        rw [← hy k hk hkp, ← hcc k hk hkp]
        rfl
      rw [e]
      exact (hP0Spec2 k hk hkp).2)
    (fun k hk hkp => by
      refine isUnit_of_valuation_eq_one _ _ ?_
      rw [← ValuationSubring.algebraMap_apply, ← Polynomial.eval_map_apply,
        ← Polynomial.derivative_map, map_special_prePsi, map_zero,
        ValuationSubring.algebraMap_apply, hcc k hk hkp]
      exact hDerivUnit5 k hk hkp)
    ψ μ g hg
  have hd := special_j_denominator_valuation_one w j₀ t₀ ht₀
  have hDenomNe2 : specialJDenominator j₀ t₀ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hd; exact zero_ne_one hd
  have hValDisc : w.valuation L (specialJFamily j₀ t₀).Δ = 1 := by
    rw [special_j_discriminant, map_mul, hPrimeVal, hd, one_mul]
  have hDiscNe : (specialJFamily j₀ t₀).Δ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hValDisc; exact zero_ne_one hValDisc
  have hValJDiff : w.valuation L (jInv2 (specialJFamily j₀ t₀) - j₀) = w.valuation L t₀ ^ specialJExponent j₀ := by
    rw [special_j_difference j₀ t₀ hj hDenomNe2 hDiscNe, map_div₀, map_mul, h1728, hd, map_pow]
    simp
  have hWitness := congrArg (w.valuation L) hc
  rw [map_mul, map_mul, map_pow, map_pow, hValDisc, one_pow, one_mul] at hWitness
  rw [← hψ]
  refine (le_of_eq hWitness).trans ?_
  change w.valuation L t₀ ^ (specialJExponent j₀ * μ) * w.valuation L (c : L) ≤ _
  rw [hValJDiff, ← pow_mul]
  calc w.valuation L t₀ ^ (specialJExponent j₀ * μ) * w.valuation L (c : L)
      ≤ w.valuation L t₀ ^ (specialJExponent j₀ * μ) * 1 := by gcongr; exact c.2
    _ = _ := mul_one _

end ArithmeticResults
