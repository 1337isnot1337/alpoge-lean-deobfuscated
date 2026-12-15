/- Reading edition
Combines Vélu’s rational x-map decomposition, differential pullback identities and power
series calculations to establish the stated differential reduction implication for short
Weierstrass curves.
-/

module
public import P.Consequences.W.WeierstrassDifferentialIdentities

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve
open scoped Classical PowerSeries Polynomial

private lemma velu_x_map_eq_linear_add_diff {L : Type} [Field L] [CharZero L] (hInput19 : VeluSummandDifferentialIdentity)
    (A B : L) (p : ℕ) (hp : 1 ≤ p) (xs : ℕ → L) :
    veluXMap A B p xs = RatFunc.C (p : L) * RatFunc.X -
        RatFunc.C (∑ k ∈ Finset.Ico 1 p, xs k) +
      weierstrassDifferentialOperator A B (∑ k ∈ Finset.Ico 1 p, (-2 / (RatFunc.X - RatFunc.C (xs k)))) := by
  unfold veluXMap
  rw [Finset.sum_congr rfl (fun k _ => hInput19 L A B (xs k)), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, weierstrass_operator_sum, map_sum, map_natCast]
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [Nat.cast_sub hp]
  push_cast
  ring

private lemma velu_weighted_discr_identity {L : Type} [Field L] [CharZero L]
    (hReduction31 : LinearDifferentialImageVanishing) (hSpecialization10 : WeierstrassLinearReduction) (hInput19 : VeluSummandDifferentialIdentity)
    (hVAux : IsogenyDifferentialPullback) (A B α β α' β' : L) (p : ℕ) (hp : 1 ≤ p) (xs : ℕ → L)
    (hDiffAux5 : VeluDifferentialIdentity A B p xs)
    (hBoundAux12 : ∃ h : RatFunc L, (RatFunc.C α' * veluXMap A B p xs + RatFunc.C β') /
        (2 * (veluXMap A B p xs ^ 3 + RatFunc.C (veluCoeffA A p xs) * veluXMap A B p xs +
          RatFunc.C (veluCoeffB A B p xs))) =
      (RatFunc.C α * RatFunc.X + RatFunc.C β) / (2 * weierstrassCubic2 A B) + weierstrassDifferentialOperator A B h)
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hDeltaAux : 4 * veluCoeffA A p xs ^ 3 + 27 * veluCoeffB A B p xs ^ 2 ≠ 0)
    (hNonzero : 2 * A * β - 3 * B * α ≠ 0) :
    (p : L) * (2 * veluCoeffA A p xs * β' - 3 * veluCoeffB A B p xs * α') * (4 * A ^ 3 + 27 * B ^ 2) =
      (2 * A * β - 3 * B * α) * (4 * veluCoeffA A p xs ^ 3 + 27 * veluCoeffB A B p xs ^ 2) := by
  obtain ⟨h, hh⟩ := hBoundAux12
  have hDiffUnfold := hDiffAux5
  unfold VeluDifferentialIdentity at hDiffUnfold
  set I := veluXMap A B p xs with hI3
  set A' := veluCoeffA A p xs with hA'
  set B' := veluCoeffB A B p xs with hB'
  set G := I ^ 3 + RatFunc.C A' * I + RatFunc.C B' with hGEq2
  have hfNeZero2 := weierstrass_cubic_ne_zero A B
  obtain ⟨a, b, U, hU, hb⟩ := hSpecialization10 L A B α β hΔ
  obtain ⟨a', b', U', hU', hb'⟩ := hSpecialization10 L A' B' α' β' hDeltaAux
  have hf : (RatFunc.C α * RatFunc.X + RatFunc.C β) / (2 * weierstrassCubic2 A B) =
      RatFunc.C a + RatFunc.C b * RatFunc.X +
        weierstrassDifferentialOperator A B (Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * ratFuncDerivative3 RatFunc.X) := by
    have hI := hVAux L A B A B RatFunc.X U (by rw [rat_func_derivative_X]; simp [weierstrassCubic2])
      (by rw [rat_func_derivative_X]; exact one_ne_zero)
    rw [hI]
    have e := congrArg (Polynomial.aeval (RatFunc.X : RatFunc L)) hU
    simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      map_ofNat, RatFunc.algebraMap_eq_C] at e
    have hf1 : RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B ≠ (0 : RatFunc L) := hfNeZero2
    have hc : Polynomial.aeval RatFunc.X U * (3 * RatFunc.X ^ 2 + RatFunc.C A) /
        (2 * (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B)) *
        (2 * (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B)) =
        Polynomial.aeval RatFunc.X U * (3 * RatFunc.X ^ 2 + RatFunc.C A) :=
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hf1)
    unfold weierstrassCubic2
    rw [div_eq_iff (mul_ne_zero two_ne_zero hf1)]
    linear_combination e + hc
  rcases eq_or_ne G 0 with hG | hG
  ·
    exfalso
    rw [hG, mul_zero, div_zero, hf] at hh
    have key : RatFunc.C a + RatFunc.C b * RatFunc.X = weierstrassDifferentialOperator A B
        (-(Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * ratFuncDerivative3 RatFunc.X) -
          h) := by
      rw [weierstrass_operator_sub, show -(Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * ratFuncDerivative3 RatFunc.X) =
          RatFunc.C (-1) * (Polynomial.aeval RatFunc.X U /
          (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * ratFuncDerivative3 RatFunc.X) by
            simp, weierstrass_operator_const_mul]
      simp only [map_neg, map_one]
      linear_combination -hh
    obtain ⟨_, hNonneg6⟩ := hReduction31 L A B a b _ hΔ key
    apply hNonzero
    rw [hNonneg6] at hb
    linear_combination -hb / 3
  · have hIndexJ : ratFuncDerivative3 I ≠ 0 := by
      intro h0
      apply hG
      rw [← hDiffUnfold, h0]
      ring
    have hg : (RatFunc.C α' * I + RatFunc.C β') / (2 * G) = RatFunc.C a' + RatFunc.C b' * I +
        weierstrassDifferentialOperator A B (Polynomial.aeval I U' / G * ratFuncDerivative3 I) := by
      rw [hVAux L A B A' B' I U' hDiffUnfold hIndexJ]
      have e := congrArg (Polynomial.aeval I) hU'
      simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
        map_ofNat, RatFunc.algebraMap_eq_C] at e
      rw [← hGEq2] at e
      have hc : Polynomial.aeval I U' * (3 * I ^ 2 + RatFunc.C A') / (2 * G) * (2 * G) =
          Polynomial.aeval I U' * (3 * I ^ 2 + RatFunc.C A') :=
        div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hG)
      rw [div_eq_iff (mul_ne_zero two_ne_zero hG)]
      linear_combination e + hc
    rw [hg, hf] at hh
    have hI := velu_x_map_eq_linear_add_diff hInput19 A B p hp xs
    rw [← hI3] at hI
    set S := ∑ k ∈ Finset.Ico 1 p, xs k
    set H := ∑ k ∈ Finset.Ico 1 p, (-2 / (RatFunc.X - RatFunc.C (xs k)))
    set hWLe3 := Polynomial.aeval RatFunc.X U /
      (RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B) * ratFuncDerivative3 RatFunc.X
    set hPowDiv2 := Polynomial.aeval I U' / G * ratFuncDerivative3 I
    have key : RatFunc.C (a' - b' * S - a) + RatFunc.C (b' * p - b) * RatFunc.X =
        weierstrassDifferentialOperator A B (hWLe3 + h - RatFunc.C b' * H - hPowDiv2) := by
      rw [weierstrass_operator_sub, weierstrass_operator_sub, weierstrass_operator_add, weierstrass_operator_const_mul]
      simp only [map_sub, map_mul]
      linear_combination hh - RatFunc.C b' * hI
    obtain ⟨_, hbSq⟩ := hReduction31 L A B _ _ _ hΔ key
    linear_combination (-((p : L) * (4 * A ^ 3 + 27 * B ^ 2)) / 3) * hb' +
      ((4 * A' ^ 3 + 27 * B' ^ 2) / 3) * hb +
      (2 * (4 * A ^ 3 + 27 * B ^ 2) * (4 * A' ^ 3 + 27 * B' ^ 2) / 3) * hbSq

private lemma map_velu_coeff_a {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : R) (p : ℕ)
    (x : ℕ → R) : φ (veluCoeffA A p x) = veluCoeffA (φ A) p (fun k => φ (x k)) := by
  simp [veluCoeffA, map_sub, map_sum, map_add, map_mul, map_pow, map_ofNat]

private lemma map_velu_coeff_b {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A B : R) (p : ℕ)
    (x : ℕ → R) : φ (veluCoeffB A B p x) = veluCoeffB (φ A) (φ B) p (fun k => φ (x k)) := by
  simp [veluCoeffB, map_sub, map_sum, map_add, map_mul, map_pow, map_ofNat]

private lemma velu_coeff_a_congr {R : Type} [CommRing R] (A : R) (p : ℕ) {x y : ℕ → R}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : veluCoeffA A p x = veluCoeffA A p y := by
  unfold veluCoeffA
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma velu_coeff_b_congr {R : Type} [CommRing R] (A B : R) (p : ℕ) {x y : ℕ → R}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : veluCoeffB A B p x = veluCoeffB A B p y := by
  unfold veluCoeffB
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma velu_x_map_congr {L : Type} [Field L] (A B : L) (p : ℕ) {x y : ℕ → L}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) : veluXMap A B p x = veluXMap A B p y := by
  unfold veluXMap
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

private lemma velu_differential_identity_congr {L : Type} [Field L] (A B : L) (p : ℕ) {x y : ℕ → L}
    (h : ∀ k ∈ Finset.Ico 1 p, x k = y k) :
    VeluDifferentialIdentity A B p x ↔ VeluDifferentialIdentity A B p y := by
  unfold VeluDifferentialIdentity
  rw [velu_x_map_congr A B p h, velu_coeff_a_congr A p h, velu_coeff_b_congr A B p h]

private lemma c4_eq_of_short {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.c₄ = -48 * W.a₄ := by
  simp only [c₄, b₂, b₄, h1, h2, h3]
  ring

private lemma c6_eq_neg_864_mul_a6_of_short {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.c₆ = -864 * W.a₆ := by
  simp only [c₆, b₂, b₄, b₆, h1, h2, h3]
  ring

private lemma discr_eq_of_short {F : Type} [CommRing F] (W : WeierstrassCurve F) (h1 : W.a₁ = 0)
    (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) : W.Δ = -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, h1, h2, h3]
  ring

private lemma quotient_a4_eq_velu_coeff_a {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    (cyclicQuotientCurve W p T).a₄ = veluCoeffA W.a₄ p (fun k => (k • T).xRep 0) := by
  have e : ∀ k : ℕ, 6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄ =
      2 * (3 * (k • T).xRep 0 ^ 2 + W.a₄) := fun k => by
    simp only [b₂, b₄, h1, h2, h3]
    ring
  simp only [cyclicQuotientCurve, torsionQuadraticSum, veluCoeffA, e, ← Finset.mul_sum]
  ring

private lemma quotient_a6_eq_velu_coeff_b {F : Type} [Field F] [CharZero F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    (cyclicQuotientCurve W p T).a₆ = veluCoeffB W.a₄ W.a₆ p (fun k => (k • T).xRep 0) := by
  have e : ∀ k : ℕ, 10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 +
      3 * W.b₄ * (k • T).xRep 0 + W.b₆ =
      2 * (5 * (k • T).xRep 0 ^ 3 + 3 * W.a₄ * (k • T).xRep 0 + 2 * W.a₆) := fun k => by
    simp only [b₂, b₄, b₆, h1, h2, h3]
    ring
  have hb : W.b₂ = 0 := by simp only [b₂, h1, h2]; ring
  have hs : ∑ k ∈ Finset.Ico 1 p, (10 * (k • T).xRep 0 ^ 3 + 2 * W.b₂ * (k • T).xRep 0 ^ 2 +
      3 * W.b₄ * (k • T).xRep 0 + W.b₆) =
      2 * ∑ k ∈ Finset.Ico 1 p,
        (5 * (k • T).xRep 0 ^ 3 + 3 * W.a₄ * (k • T).xRep 0 + 2 * W.a₆) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => e k)
  simp only [cyclicQuotientCurve, torsionCubicSum, veluCoeffB]
  rw [hs, hb]
  ring

private lemma constant_coeff_derivative {K : Type} [CommRing K] (f : K⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.derivative (R := K) f) = PowerSeries.coeff 1 f := by
  have h := PowerSeries.coeff_derivative f 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  rw [h]
  simp

private lemma velu_power_series_differential_step {K : Type} [Field K] [CharZero K]
    (hCurve5 : TorsionQuotientDiscriminantIdentity) (hFinrank : VeluIdentityForPrimeOrderPoint) (hCoeffRelation : VeluParameterDerivativeReduction)
    (hReduction31 : LinearDifferentialImageVanishing) (hSpecialization10 : WeierstrassLinearReduction) (hInput19 : VeluSummandDifferentialIdentity)
    (hVAux : IsogenyDifferentialPullback) (W : WeierstrassCurve (LaurentSeries K)) (A B : K⟦X⟧) (p : ℕ)
    (T : W.toAffine.Point) (x : ℕ → K⟦X⟧) (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0)
    (hA : W.a₄ = HahnSeries.ofPowerSeries ℤ K A) (hB : W.a₆ = HahnSeries.ofPowerSeries ℤ K B)
    (hp : p.Prime) (hFifth : 5 ≤ p) (hT : addOrderOf T = p)
    (hx : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k))
    (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hNonzero : 2 * A * PowerSeries.derivative (R := K) B -
      3 * B * PowerSeries.derivative (R := K) A ≠ 0) :
    (p : K⟦X⟧) * (2 * veluCoeffA A p x * PowerSeries.derivative (R := K) (veluCoeffB A B p x) -
        3 * veluCoeffB A B p x * PowerSeries.derivative (R := K) (veluCoeffA A p x)) *
        (4 * A ^ 3 + 27 * B ^ 2) =
      (2 * A * PowerSeries.derivative (R := K) B - 3 * B * PowerSeries.derivative (R := K) A) *
        (4 * veluCoeffA A p x ^ 3 + 27 * veluCoeffB A B p x ^ 2) := by
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ K) :=
    HahnSeries.ofPowerSeries_injective
  have hSixteenLe : (-16 : K⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
    rw [map_neg, map_ofNat, map_zero] at h'
    norm_num at h'
  have hNeZero : ∀ f : K⟦X⟧, f ≠ 0 → HahnSeries.ofPowerSeries ℤ K f ≠ 0 := fun f hf h0 =>
    hf (hinj (by rw [h0, map_zero]))
  have hDiscNe5 : W.Δ ≠ 0 := by
    rw [discr_eq_of_short W h1 h2 h3, hA, hB]
    have := hNeZero _ (mul_ne_zero hSixteenLe hΔ)
    simpa [map_mul, map_add, map_pow, map_neg, map_ofNat] using this
  have hN := hFinrank _ W p T h1 h2 h3 hDiscNe5 hp hFifth hT
  rw [hA, hB, velu_differential_identity_congr _ _ p hx] at hN
  have hBoundAux12 := hCoeffRelation K A B p x hN
  rw [map_velu_coeff_a, map_velu_coeff_b] at hBoundAux12
  have hDeltaMapNe : 4 * HahnSeries.ofPowerSeries ℤ K A ^ 3 +
      27 * HahnSeries.ofPowerSeries ℤ K B ^ 2 ≠ 0 := by
    have := hNeZero _ hΔ
    simpa [map_mul, map_add, map_pow, map_ofNat] using this
  have hDeltaAux : 4 * veluCoeffA (HahnSeries.ofPowerSeries ℤ K A) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 3 +
      27 * veluCoeffB (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 2 ≠ 0 := by
    have hq := hCurve5 _ W p T hDiscNe5 hp hFifth hT
    have hDeltaNe7 : (cyclicQuotientCurve W p T).Δ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hq
      exact pow_ne_zero p hDiscNe5 hq.symm
    have hqLower : (cyclicQuotientCurve W p T).a₁ = 0 := h1
    have hTwoLe7 : (cyclicQuotientCurve W p T).a₂ = 0 := h2
    have hq3 : (cyclicQuotientCurve W p T).a₃ = 0 := h3
    rw [discr_eq_of_short _ hqLower hTwoLe7 hq3, quotient_a4_eq_velu_coeff_a W p T h1 h2 h3,
      quotient_a6_eq_velu_coeff_b W p T h1 h2 h3, hA, hB, velu_coeff_a_congr _ p hx,
      velu_coeff_b_congr _ _ p hx] at hDeltaNe7
    intro h0
    apply hDeltaNe7
    rw [h0, mul_zero]
  have hHahnProduct : 2 * HahnSeries.ofPowerSeries ℤ K A *
      HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) B) -
      3 * HahnSeries.ofPowerSeries ℤ K B *
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) A) ≠ 0 := by
    have := hNeZero _ hNonzero
    simpa [map_mul, map_sub, map_ofNat] using this
  have key := velu_weighted_discr_identity hReduction31 hSpecialization10 hInput19 hVAux (HahnSeries.ofPowerSeries ℤ K A)
    (HahnSeries.ofPowerSeries ℤ K B) _ _ _ _ p (by omega)
    (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) hN hBoundAux12 hDeltaMapNe hDeltaAux hHahnProduct
  rw [← map_velu_coeff_a, ← map_velu_coeff_b] at key
  apply hinj
  simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat]
  linear_combination key

theorem velu_differential_reduction : VeluDifferentialReductionImplication := by
  intro exists_reduced_point exists_theta_reduction hCurve5 hFinrank hCoeffRelation hReduction31 hSpecialization10 hInput19 hVAux K _ _ p j₀ a b l θ T x₁ xL hp hFifth hAlong hT hx₁ hxMul
    hMeasure imported_bound_spec
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ K) :=
    HahnSeries.ofPowerSeries_injective
  choose! x hx using imported_bound_spec
  have hx' : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (x k) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact hx k (by omega) hk.2
  obtain ⟨T₀, hT₀, hReductionBound⟩ := exists_reduced_point K j₀ p T x₁ hp hFifth hT hx₁
  have hc : ∀ k ∈ Finset.Ico 1 p, PowerSeries.constantCoeff (x k) = (k • T₀).xRep 0 := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨y, hy, hy0⟩ := hReductionBound k (by omega) hk'.2
    rw [hinj ((hx' k hk).symm.trans hy), hy0]
  have hp1 : 1 < p := hp.one_lt
  have hlMod : 0 < l % p := by
    rcases Nat.eq_zero_or_pos (l % p) with h0 | h0
    · exfalso
      have hdl : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h0)
      have h1 : (p : ℤ) ∣ 1 := by
        rcases hAlong.1 with ⟨_, _, _, hd⟩ | ⟨_, _, _, hd⟩
        · exact (Int.dvd_add_right (dvd_pow hdl two_ne_zero)).mp hd
        · exact (Int.dvd_add_right (dvd_add (dvd_pow hdl two_ne_zero) hdl)).mp hd
      have := Int.eq_one_of_dvd_one (by positivity) h1
      omega
    · exact h0
  have hlt : l % p < p := Nat.mod_lt l hp.pos
  have hxl : xL = x (l % p) := by
    apply hinj
    rw [← hxMul, ← hx' (l % p) (Finset.mem_Ico.mpr ⟨hlMod, hlt⟩)]
    rw [← hT, mod_addOrderOf_nsmul]
  have hx1 : x₁ = x 1 := by
    apply hinj
    rw [← hx₁, ← hx' 1 (Finset.mem_Ico.mpr ⟨le_rfl, hp1⟩), one_nsmul]
  have hl : (l • T₀).xRep 0 = specialJAutomorphismX j₀ θ (T₀.xRep 0) := by
    have e1 := hc (l % p) (Finset.mem_Ico.mpr ⟨hlMod, hlt⟩)
    have e2 := hc 1 (Finset.mem_Ico.mpr ⟨le_rfl, hp1⟩)
    rw [← hxl] at e1
    rw [← hx1, one_nsmul] at e2
    rw [← hT₀, mod_addOrderOf_nsmul] at e1
    rw [← e1, ← e2]
    exact hMeasure
  obtain ⟨θ', hCases⟩ := exists_theta_reduction K p j₀ a b l θ T₀ hp hFifth hAlong hT₀ hl
  rcases hAlong.1 with ⟨hj, hθ, hab, _⟩ | ⟨hj, hθ, hab, _⟩
  · subst hj
    have hSpecialCases : θ' ^ 2 + 1 = 0 ∧ (cyclicQuotientCurve (specialJFamily 1728 (0 : K)) p T₀).c₄ =
        ((a : K) + b * θ') ^ 4 * 1296 ∧ (cyclicQuotientCurve (specialJFamily 1728 (0 : K)) p T₀).c₆ = 0 := by
      rcases hCases with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · norm_num at h
    obtain ⟨hInt2, hcFour, hSixAux⟩ := hSpecialCases
    have h1 : (specialJLaurentCurve K 1728).a₁ = 0 := by simp [specialJLaurentCurve, specialJFamily]
    have h2 : (specialJLaurentCurve K 1728).a₂ = 0 := by simp [specialJLaurentCurve, specialJFamily]
    have h3 : (specialJLaurentCurve K 1728).a₃ = 0 := by simp [specialJLaurentCurve, specialJFamily]
    have hA : (specialJLaurentCurve K 1728).a₄ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-27 : K)) := by
      rw [HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [specialJLaurentCurve, specialJFamily]
    have hB : (specialJLaurentCurve K 1728).a₆ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-54 : K) * PowerSeries.X) := by
      rw [map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [specialJLaurentCurve, specialJFamily]
    have hdBound : PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K)) = 0 :=
      PowerSeries.derivative_C
    have hBBound2 : PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K) * PowerSeries.X) =
        PowerSeries.C (-54 : K) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C]
      simp [PowerSeries.derivative_X]
    have hDeg2_2 : 4 * PowerSeries.C (-27 : K) ^ 3 + 27 * (PowerSeries.C (-54 : K) * PowerSeries.X) ^ 2
        ≠ 0 := by
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have hSeriesProduct : 2 * PowerSeries.C (-27 : K) *
        PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K) * PowerSeries.X) -
        3 * (PowerSeries.C (-54 : K) * PowerSeries.X) *
          PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K)) ≠ 0 := by
      rw [hdBound, hBBound2]
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_mul, map_sub, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have tailIndices := velu_power_series_differential_step hCurve5 hFinrank hCoeffRelation hReduction31 hSpecialization10 hInput19 hVAux (specialJLaurentCurve K 1728)
      _ _ p T x h1 h2 h3 hA hB hp hFifth hT hx' hDeg2_2 hSeriesProduct
    rw [hdBound, hBBound2] at tailIndices
    have degreeAndJoinDefectBounds := congrArg (PowerSeries.constantCoeff (R := K)) tailIndices
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_zero,
      constant_coeff_derivative, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at degreeAndJoinDefectBounds
    set hMulLeftLe := PowerSeries.constantCoeff (R := K) (veluCoeffA (PowerSeries.C (-27 : K)) p x) with coeff_four_eq
    set hFirstBound := PowerSeries.constantCoeff (R := K)
      (veluCoeffB (PowerSeries.C (-27 : K)) (PowerSeries.C (-54 : K) * PowerSeries.X) p x) with coeff_six_eq
    have hFirstProduct : (cyclicQuotientCurve (specialJFamily 1728 (0 : K)) p T₀).a₁ = 0 := by
      simp [cyclicQuotientCurve, specialJFamily]
    have hSecondProduct : (cyclicQuotientCurve (specialJFamily 1728 (0 : K)) p T₀).a₂ = 0 := by
      simp [cyclicQuotientCurve, specialJFamily]
    have hDeltaLe4 : (cyclicQuotientCurve (specialJFamily 1728 (0 : K)) p T₀).a₃ = 0 := by
      simp [cyclicQuotientCurve, specialJFamily]
    have hFourEq : hMulLeftLe = (cyclicQuotientCurve (specialJFamily 1728 (0 : K)) p T₀).a₄ := by
      rw [coeff_four_eq, map_velu_coeff_a (PowerSeries.constantCoeff (R := K)), velu_coeff_a_congr _ p hc,
        quotient_a4_eq_velu_coeff_a _ p T₀ (by simp [specialJFamily]) (by simp [specialJFamily])
          (by simp [specialJFamily])]
      simp [specialJFamily]
    have hSixEq : hFirstBound = (cyclicQuotientCurve (specialJFamily 1728 (0 : K)) p T₀).a₆ := by
      rw [coeff_six_eq, map_velu_coeff_b (PowerSeries.constantCoeff (R := K)), velu_coeff_b_congr _ _ p hc,
        quotient_a6_eq_velu_coeff_b _ p T₀ (by simp [specialJFamily]) (by simp [specialJFamily])
          (by simp [specialJFamily])]
      simp [specialJFamily]
    have hκ : (a : K) + b * θ' ≠ 0 := by
      intro h0
      have e : ((p : ℤ) : K) = 0 := by
        rw [← hab]
        push_cast
        have ha : (a : K) = -(b * θ') := by linear_combination h0
        rw [ha]
        linear_combination (b : K) ^ 2 * hInt2
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) (by exact_mod_cast e)
    have ha4 : -48 * hMulLeftLe = ((a : K) + b * θ') ^ 4 * 1296 := by
      rw [hFourEq, ← c4_eq_of_short _ hFirstProduct hSecondProduct hDeltaLe4]
      exact hcFour
    have hFourNe3 : hMulLeftLe ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at ha4
      exact pow_ne_zero 4 hκ (by linear_combination -ha4 / 1296)
    have hLeMul : hFirstBound = 0 := by
      have e : -864 * hFirstBound = 0 := by rw [hSixEq, ← c6_eq_neg_864_mul_a6_of_short _ hFirstProduct hSecondProduct hDeltaLe4]; exact hSixAux
      linear_combination -e / 864
    rw [hLeMul] at degreeAndJoinDefectBounds
    refine ⟨PowerSeries.C (-48 : K) * veluCoeffA (PowerSeries.C (-27 : K)) p x,
      PowerSeries.C (-864 : K) *
        veluCoeffB (PowerSeries.C (-27 : K)) (PowerSeries.C (-54 : K) * PowerSeries.X) p x,
      ?_, ?_, fun _ => ?_, fun h => by norm_num at h⟩
    · rw [c4_eq_of_short (cyclicQuotientCurve _ p T) h1 h2 h3, quotient_a4_eq_velu_coeff_a _ p T h1 h2 h3, hA,
        velu_coeff_a_congr _ p hx',
        ← map_velu_coeff_a, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [c6_eq_neg_864_mul_a6_of_short (cyclicQuotientCurve _ p T) h1 h2 h3, quotient_a6_eq_velu_coeff_b _ p T h1 h2 h3, hA, hB,
        velu_coeff_b_congr _ _ p hx', ← map_velu_coeff_b, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [PowerSeries.coeff_C_mul, map_mul, PowerSeries.constantCoeff_C, ← coeff_four_eq]
      apply mul_left_cancel₀ hFourNe3
      linear_combination 9216 * degreeAndJoinDefectBounds
  · subst hj
    have hSpecialCases : θ' ^ 2 + θ' + 1 = 0 ∧ (cyclicQuotientCurve (specialJFamily 0 (0 : K)) p T₀).c₄ = 0 ∧
        (cyclicQuotientCurve (specialJFamily 0 (0 : K)) p T₀).c₆ = ((a : K) + b * θ') ^ 6 * 46656 := by
      rcases hCases with ⟨h, _⟩ | ⟨_, h⟩
      · norm_num at h
      · exact h
    obtain ⟨hInt2, hcFour, hSixAux⟩ := hSpecialCases
    have h1 : (specialJLaurentCurve K 0).a₁ = 0 := by simp [specialJLaurentCurve, specialJFamily]
    have h2 : (specialJLaurentCurve K 0).a₂ = 0 := by simp [specialJLaurentCurve, specialJFamily]
    have h3 : (specialJLaurentCurve K 0).a₃ = 0 := by simp [specialJLaurentCurve, specialJFamily]
    have hA : (specialJLaurentCurve K 0).a₄ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-27 : K) * PowerSeries.X) := by
      rw [map_mul, HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [specialJLaurentCurve, specialJFamily]
    have hB : (specialJLaurentCurve K 0).a₆ =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (-54 : K)) := by
      rw [HahnSeries.ofPowerSeries_C, map_neg, map_ofNat]
      simp [specialJLaurentCurve, specialJFamily]
    have hdBound : PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K) * PowerSeries.X) =
        PowerSeries.C (-27 : K) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C]
      simp [PowerSeries.derivative_X]
    have hBBound2 : PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K)) = 0 :=
      PowerSeries.derivative_C
    have hDeg2_2 : 4 * (PowerSeries.C (-27 : K) * PowerSeries.X) ^ 3 + 27 * PowerSeries.C (-54 : K) ^ 2
        ≠ 0 := by
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have hSeriesProduct : 2 * (PowerSeries.C (-27 : K) * PowerSeries.X) *
        PowerSeries.derivative (R := K) (PowerSeries.C (-54 : K)) -
        3 * PowerSeries.C (-54 : K) *
          PowerSeries.derivative (R := K) (PowerSeries.C (-27 : K) * PowerSeries.X) ≠ 0 := by
      rw [hdBound, hBBound2]
      intro h
      have h' := congrArg (PowerSeries.constantCoeff (R := K)) h
      simp only [map_mul, map_sub, map_ofNat, map_zero,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at h'
      norm_num at h'
    have tailIndices := velu_power_series_differential_step hCurve5 hFinrank hCoeffRelation hReduction31 hSpecialization10 hInput19 hVAux (specialJLaurentCurve K 0)
      _ _ p T x h1 h2 h3 hA hB hp hFifth hT hx' hDeg2_2 hSeriesProduct
    rw [hdBound, hBBound2] at tailIndices
    have degreeAndJoinDefectBounds := congrArg (PowerSeries.constantCoeff (R := K)) tailIndices
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_zero,
      constant_coeff_derivative, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X] at degreeAndJoinDefectBounds
    set hMulLeftLe := PowerSeries.constantCoeff (R := K)
      (veluCoeffA (PowerSeries.C (-27 : K) * PowerSeries.X) p x) with coeff_four_eq
    set hFirstBound := PowerSeries.constantCoeff (R := K)
      (veluCoeffB (PowerSeries.C (-27 : K) * PowerSeries.X) (PowerSeries.C (-54 : K)) p x) with coeff_six_eq
    have hFirstProduct : (cyclicQuotientCurve (specialJFamily 0 (0 : K)) p T₀).a₁ = 0 := by
      simp [cyclicQuotientCurve, specialJFamily]
    have hSecondProduct : (cyclicQuotientCurve (specialJFamily 0 (0 : K)) p T₀).a₂ = 0 := by
      simp [cyclicQuotientCurve, specialJFamily]
    have hDeltaLe4 : (cyclicQuotientCurve (specialJFamily 0 (0 : K)) p T₀).a₃ = 0 := by
      simp [cyclicQuotientCurve, specialJFamily]
    have hFourEq : hMulLeftLe = (cyclicQuotientCurve (specialJFamily 0 (0 : K)) p T₀).a₄ := by
      rw [coeff_four_eq, map_velu_coeff_a (PowerSeries.constantCoeff (R := K)), velu_coeff_a_congr _ p hc,
        quotient_a4_eq_velu_coeff_a _ p T₀ (by simp [specialJFamily]) (by simp [specialJFamily])
          (by simp [specialJFamily])]
      simp [specialJFamily]
    have hSixEq : hFirstBound = (cyclicQuotientCurve (specialJFamily 0 (0 : K)) p T₀).a₆ := by
      rw [coeff_six_eq, map_velu_coeff_b (PowerSeries.constantCoeff (R := K)), velu_coeff_b_congr _ _ p hc,
        quotient_a6_eq_velu_coeff_b _ p T₀ (by simp [specialJFamily]) (by simp [specialJFamily])
          (by simp [specialJFamily])]
      simp [specialJFamily]
    have hκ : (a : K) + b * θ' ≠ 0 := by
      intro h0
      have e : ((p : ℤ) : K) = 0 := by
        rw [← hab]
        push_cast
        have ha : (a : K) = -(b * θ') := by linear_combination h0
        rw [ha]
        linear_combination (b : K) ^ 2 * hInt2
      exact (Nat.cast_ne_zero.mpr hp.ne_zero) (by exact_mod_cast e)
    have hLeMul : -864 * hFirstBound = ((a : K) + b * θ') ^ 6 * 46656 := by
      rw [hSixEq, ← c6_eq_neg_864_mul_a6_of_short _ hFirstProduct hSecondProduct hDeltaLe4]
      exact hSixAux
    have hSixNe : hFirstBound ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hLeMul
      exact pow_ne_zero 6 hκ (by linear_combination -hLeMul / 46656)
    have ha4 : hMulLeftLe = 0 := by
      have e : -48 * hMulLeftLe = 0 := by rw [hFourEq, ← c4_eq_of_short _ hFirstProduct hSecondProduct hDeltaLe4]; exact hcFour
      linear_combination -e / 48
    rw [ha4] at degreeAndJoinDefectBounds
    refine ⟨PowerSeries.C (-48 : K) * veluCoeffA (PowerSeries.C (-27 : K) * PowerSeries.X) p x,
      PowerSeries.C (-864 : K) *
        veluCoeffB (PowerSeries.C (-27 : K) * PowerSeries.X) (PowerSeries.C (-54 : K)) p x,
      ?_, ?_, fun h => by norm_num at h, fun _ => ?_⟩
    · rw [c4_eq_of_short (cyclicQuotientCurve _ p T) h1 h2 h3, quotient_a4_eq_velu_coeff_a _ p T h1 h2 h3, hA,
        velu_coeff_a_congr _ p hx', ← map_velu_coeff_a, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [c6_eq_neg_864_mul_a6_of_short (cyclicQuotientCurve _ p T) h1 h2 h3, quotient_a6_eq_velu_coeff_b _ p T h1 h2 h3, hA, hB,
        velu_coeff_b_congr _ _ p hx', ← map_velu_coeff_b, map_mul, HahnSeries.ofPowerSeries_C]
      congr 1
      rw [map_neg, map_ofNat]
    · rw [PowerSeries.coeff_C_mul, map_mul, PowerSeries.constantCoeff_C, ← coeff_six_eq]
      apply mul_left_cancel₀ hSixNe
      linear_combination (256 / 27) * degreeAndJoinDefectBounds


end ArithmeticResults
