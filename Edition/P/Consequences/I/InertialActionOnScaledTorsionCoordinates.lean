/- Reading edition
Combines torsion coordinate bounds and separation to obtain sharp valuations for scaled
coordinates and control their transformation under inertia by comparison with reference
points.
-/

module
public import P.Consequences.S.SpecialJInvariantTorsionLifts

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

namespace TorsionInertia2

section MatrixLemmas4

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma mul_lt_mul_left_of_ne_zero4 {a b c : WithZero (Multiplicative ℤ)} (hc : c ≠ 0) (h : a < b) :
    c * a < c * b := by
  exact mul_lt_mul_of_pos_left h (zero_lt_iff.2 hc)

private lemma eq_one_of_mul_eq_one_of_le_one6 {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b ≤ 1)
    (h : a * b = 1) : a = 1 := by
  refine le_antisymm ha (not_lt.1 fun hlt => ?_)
  have := mul_lt_one_of_lt_of_le hlt hb
  rw [h] at this
  exact lt_irrefl _ this

private lemma valuation_nat_cast_le_one5 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  have := w.valuation_le_one (K := L) (n : 𝓞 L)
  exact_mod_cast this

lemma valuation_two_three_and_prime_eq_one (p : ℕ) (hValSixPOne2 : w.valuation L (6 * p : L) = 1) :
    w.valuation L (2 : L) = 1 ∧ w.valuation L (3 : L) = 1 ∧ w.valuation L (p : L) = 1 := by
  have h2 := valuation_nat_cast_le_one5 w 2
  have h3 := valuation_nat_cast_le_one5 w 3
  have hp := valuation_nat_cast_le_one5 w p
  push_cast at h2 h3
  have e : (6 * p : L) = 2 * (3 * p) := by ring
  rw [e, map_mul, map_mul] at hValSixPOne2
  have hValThreeMulPLeOne : w.valuation L 3 * w.valuation L (p : L) ≤ 1 := mul_le_one' h3 hp
  have a2 := eq_one_of_mul_eq_one_of_le_one6 h2 hValThreeMulPLeOne hValSixPOne2
  rw [a2, one_mul] at hValSixPOne2
  exact ⟨a2, eq_one_of_mul_eq_one_of_le_one6 h3 hp hValSixPOne2, by rw [mul_comm] at hValSixPOne2; exact eq_one_of_mul_eq_one_of_le_one6 hp h3 hValSixPOne2⟩

end MatrixLemmas4

section Points

variable {L : Type} [Field L]

noncomputable def scaledX (E : WeierstrassCurve L) : E.toAffine.Point → L
  | .zero => 0
  | .some x _ _ => 12 * x + E.b₂

noncomputable def scaledY (E : WeierstrassCurve L) : E.toAffine.Point → L
  | .zero => 0
  | .some x y _ => 2 * y + E.a₁ * x + E.a₃

lemma scaled_coordinates_neg (E : WeierstrassCurve L) (P : E.toAffine.Point) :
    scaledX E (-P) = scaledX E P ∧ scaledY E (-P) = -scaledY E P := by
  cases P with
  | zero => exact ⟨rfl, by simp [scaledY]; rfl⟩
  | some x y h =>
    refine ⟨rfl, ?_⟩
    show 2 * E.toAffine.negY x y + E.a₁ * x + E.a₃ = -(2 * y + E.a₁ * x + E.a₃)
    simp only [Affine.negY]
    ring

private lemma scaled_coordinates_cubic (E : WeierstrassCurve L) (P : E.toAffine.Point) (hP : P ≠ 0) :
    432 * scaledY E P ^ 2 = scaledX E P ^ 3 - 3 * E.c₄ * scaledX E P - 2 * E.c₆ := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    have he := h.1
    rw [Affine.equation_iff] at he
    simp only [scaledX, scaledY, c₄, c₆, b₂, b₄, b₆]
    linear_combination 1728 * he

lemma scaled_x_eq_of_ne_zero (E : WeierstrassCurve L) (P : E.toAffine.Point) (hP : P ≠ 0) :
    scaledX E P = 12 * P.xRep 0 + E.b₂ := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => simp [scaledX, Affine.Point.xRep_some]

variable [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (E : WeierstrassCurve L) (p : ℕ)

structure LocalIntegralJConditions : Prop where
  hΔ : E.Δ ≠ 0
  hp : p.Prime
  hFiveLe5 : 5 ≤ p
  hValSixPOne2 : w.valuation L (6 * p : L) = 1
  hc : w.valuation L (E.c₄ ^ 3) ≤ w.valuation L E.Δ

variable {w E p}

lemma scaled_torsion_valuation_bounds (hI : TorsionCoordinateValuationBounds) (hG : LocalIntegralJConditions w E p)
    (P : E.toAffine.Point) (hP : p • P = 0) :
    w.valuation L (scaledX E P) ^ 6 ≤ w.valuation L E.Δ ∧
      w.valuation L (scaledY E P) ^ 4 ≤ w.valuation L E.Δ := by
  cases P with
  | zero => simp [scaledX, scaledY]
  | some x y h =>
    obtain ⟨h1, h2⟩ := hI L E w p x y h hG.hΔ hG.hp hG.hValSixPOne2 hG.hc hP
    rw [map_pow] at h1 h2
    exact ⟨h1, h2⟩

lemma eq_of_scaled_differences_small (hIndexJ : TorsionCoordinateSeparation) (hG : LocalIntegralJConditions w E p)
    (P Q : E.toAffine.Point) (hP : p • P = 0) (hQ : p • Q = 0) (hP0 : P ≠ 0) (hQNe23 : Q ≠ 0)
    (hX : w.valuation L (scaledX E P - scaledX E Q) ^ 6 < w.valuation L E.Δ)
    (hY : w.valuation L (scaledY E P - scaledY E Q) ^ 4 < w.valuation L E.Δ) : P = Q := by
  cases P with
  | zero => exact absurd rfl hP0
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact absurd rfl hQNe23
    | some x₂ y₂ h₂ =>
      have ex : 12 * (x₁ - x₂) = scaledX E (.some x₁ y₁ h₁) - scaledX E (.some x₂ y₂ h₂) := by
        simp only [scaledX]; ring
      have hScaledYDiff : 2 * (y₁ - y₂) + E.a₁ * (x₁ - x₂) =
          scaledY E (.some x₁ y₁ h₁) - scaledY E (.some x₂ y₂ h₂) := by
        simp only [scaledY]; ring
      obtain ⟨rfl, rfl⟩ := hIndexJ L E w p x₁ y₁ x₂ y₂ h₁ h₂ hG.hΔ hG.hp hG.hValSixPOne2 hG.hc hP hQ
        (by rw [ex, map_pow]; exact hX) (by rw [hScaledYDiff, map_pow]; exact hY)
      rfl

private lemma nonzero_torsion_ne_neg (hG : LocalIntegralJConditions w E p) (P : E.toAffine.Point) (hP : p • P = 0)
    (hP0 : P ≠ 0) : P ≠ -P := by
  intro h
  have h2 : (2 : ℕ) • P = 0 := by rw [two_nsmul]; nth_rewrite 2 [h]; exact add_neg_cancel P
  have hodd : Odd p := hG.hp.odd_of_ne_two (by have := hG.hFiveLe5; omega)
  obtain ⟨k, hk⟩ := hodd
  have : p • P = P := by rw [hk, add_smul, one_smul, mul_comm, mul_smul, h2, smul_zero, zero_add]
  exact hP0 (this.symm.trans hP)

lemma scaled_y_valuation_pow_eq_delta (hI : TorsionCoordinateValuationBounds) (hIndexJ : TorsionCoordinateSeparation)
    (hG : LocalIntegralJConditions w E p) (P : E.toAffine.Point) (hP : p • P = 0) (hP0 : P ≠ 0) :
    w.valuation L (scaledY E P) ^ 4 = w.valuation L E.Δ := by
  refine le_antisymm (scaled_torsion_valuation_bounds hI hG P hP).2 (not_lt.1 fun hlt => ?_)
  have hDiscValNeZero : w.valuation L E.Δ ≠ 0 := by simpa using hG.hΔ
  refine nonzero_torsion_ne_neg hG P hP hP0 (eq_of_scaled_differences_small hIndexJ hG P (-P) hP (by rw [smul_neg, hP, neg_zero])
    hP0 (neg_ne_zero.2 hP0) ?_ ?_)
  · rw [(scaled_coordinates_neg E P).1, sub_self, map_zero, zero_pow (by norm_num)]
    exact zero_lt_iff.2 hDiscValNeZero
  · rw [(scaled_coordinates_neg E P).2, sub_neg_eq_add, ← two_mul, map_mul,
      (valuation_two_three_and_prime_eq_one w p hG.hValSixPOne2).1, one_mul]
    exact hlt

end Points

section Action

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)}

noncomputable def galoisPointMap (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L) :
    (W.baseChange L).toAffine.Point →+ (W.baseChange L).toAffine.Point :=
  Affine.Point.map (W' := W) (σ : L →ₐ[F] L)

omit [NumberField L] in
lemma galois_fixes_curve_invariants (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L) :
    σ (W.baseChange L).b₂ = (W.baseChange L).b₂ ∧ σ (W.baseChange L).a₁ = (W.baseChange L).a₁ ∧
    σ (W.baseChange L).a₃ = (W.baseChange L).a₃ ∧ σ (W.baseChange L).c₄ = (W.baseChange L).c₄ ∧
    σ (W.baseChange L).c₆ = (W.baseChange L).c₆ ∧ σ (W.baseChange L).Δ = (W.baseChange L).Δ := by
  simp only [WeierstrassCurve.baseChange, map_b₂, map_a₁, map_a₃, map_c₄, map_c₆, map_Δ,
    AlgEquiv.commutes, and_self]

lemma scaled_coordinates_galois_map (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    scaledX _ (galoisPointMap W σ P) = σ (scaledX _ P) ∧
      scaledY _ (galoisPointMap W σ P) = σ (scaledY _ P) := by
  obtain ⟨hb, hInvariantSecond, hInvariantThird, -⟩ := galois_fixes_curve_invariants W σ
  cases P with
  | zero => exact ⟨by simp [galoisPointMap, scaledX]; rfl, by simp [galoisPointMap, scaledY]; rfl⟩
  | some x y h =>
    refine ⟨?_, ?_⟩
    · show 12 * σ x + (W.baseChange L).b₂ = σ (12 * x + (W.baseChange L).b₂)
      rw [map_add, map_mul, hb, map_ofNat]
    · show 2 * σ y + (W.baseChange L).a₁ * σ x + (W.baseChange L).a₃ =
        σ (2 * y + (W.baseChange L).a₁ * x + (W.baseChange L).a₃)
      rw [map_add, map_add, map_mul, map_mul, hInvariantSecond, hInvariantThird, map_ofNat]

omit [NumberField L] in
lemma galois_point_map_ne_zero (W : WeierstrassCurve F) (σ : L ≃ₐ[F] L)
    {P : (W.baseChange L).toAffine.Point} (hP : P ≠ 0) : galoisPointMap W σ P ≠ 0 := by
  intro h
  apply hP
  apply Affine.Point.map_injective (W' := W) (σ : L →ₐ[F] L)
  rw [map_zero]
  exact h

private lemma inertia_preserves_valuation_one {σ : L ≃ₐ[F] L} (hσ : IsInertiaAt3 w σ) {z : L}
    (hz : w.valuation L z = 1) : w.valuation L (σ z) = 1 := by
  have e : σ z = z + (σ z - z) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hz]; exact hσ z hz.le)]
  exact hz

lemma inertia_preserves_pow_eq_delta (W : WeierstrassCurve F) {σ : L ≃ₐ[F] L} (hσ : IsInertiaAt3 w σ)
    (hΔ : (W.baseChange L).Δ ≠ 0) {a : L} {k : ℕ}
    (ha : w.valuation L a ^ k = w.valuation L (W.baseChange L).Δ) :
    w.valuation L (σ a) ^ k = w.valuation L (W.baseChange L).Δ := by
  have hDiscValNeZero : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hΔ
  have h1 : w.valuation L (a ^ k / (W.baseChange L).Δ) = 1 := by
    rw [map_div₀, map_pow, ha, div_self hDiscValNeZero]
  have h2 := inertia_preserves_valuation_one hσ h1
  rw [map_div₀, map_pow, (galois_fixes_curve_invariants W σ).2.2.2.2.2] at h2
  rw [map_div₀, map_pow] at h2
  rwa [div_eq_one_iff_eq hDiscValNeZero] at h2

private lemma inertia_scaled_difference_lt {σ : L ≃ₐ[F] L} (hσ : IsInertiaAt3 w σ) {a b : L} (hb : b ≠ 0)
    (hab : w.valuation L a ≤ w.valuation L b) (hvb : w.valuation L (σ b) = w.valuation L b) :
    w.valuation L (σ a - σ b / b * a) < w.valuation L b := by
  have hValBNeZero : w.valuation L b ≠ 0 := by simpa using hb
  have hSigmaBNeZero : σ b ≠ 0 := by intro h; rw [h, map_zero] at hvb; exact hValBNeZero hvb.symm
  have hz : w.valuation L (a / b) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ hab zero_le
  have hSigmaDiv := hσ (a / b) hz
  rw [map_div₀] at hSigmaDiv
  have e : σ a - σ b / b * a = σ b * (σ a / σ b - a / b) := by field_simp
  rw [e, map_mul, hvb]
  simpa using mul_lt_mul_left_of_ne_zero4 hValBNeZero hSigmaDiv

end Action


section EigenvalueBounds

variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}

private lemma valuation_add_pow_lt2 {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n < D) (hb : w.valuation L b ^ n < D) :
    w.valuation L (a + b) ^ n < D := by
  rcases le_total (w.valuation L a) (w.valuation L b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_right h).le) n) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_left h).le) n) ha

private lemma valuation_add_pow_le {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n ≤ D) (hb : w.valuation L b ^ n ≤ D) :
    w.valuation L (a + b) ^ n ≤ D := by
  rcases le_total (w.valuation L a) (w.valuation L b) with h | h
  · exact (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_right h).le) n).trans hb
  · exact (pow_le_pow_left₀ zero_le
      ((Valuation.map_add _ a b).trans (max_eq_left h).le) n).trans ha

private lemma valuation_sub_pow_lt2 {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n < D) (hb : w.valuation L b ^ n < D) :
    w.valuation L (a - b) ^ n < D := by
  rw [sub_eq_add_neg]
  exact valuation_add_pow_lt2 ha (by rwa [Valuation.map_neg])

private lemma valuation_sub_pow_le {D : WithZero (Multiplicative ℤ)} {n : ℕ} {a b : L}
    (ha : w.valuation L a ^ n ≤ D) (hb : w.valuation L b ^ n ≤ D) :
    w.valuation L (a - b) ^ n ≤ D := by
  rw [sub_eq_add_neg]
  exact valuation_add_pow_le ha (by rwa [Valuation.map_neg])

private lemma pow_pow_eq_pow_mul (x : WithZero (Multiplicative ℤ)) (m n : ℕ) :
    (x ^ m) ^ n = x ^ (m * n) := (pow_mul x m n).symm

end EigenvalueBounds

lemma exists_first_two_scaled_x_sharp (hI : TorsionCoordinateValuationBounds) (hIndexJ : TorsionCoordinateSeparation)
    {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {E : WeierstrassCurve L}
    {p : ℕ} (hG : LocalIntegralJConditions w E p) (T : E.toAffine.Point) (hT : addOrderOf T = p) :
    ∃ k : ℕ, (k = 1 ∨ k = 2) ∧ w.valuation L (scaledX E (k • T)) ^ 6 = w.valuation L E.Δ := by
  set D := w.valuation L E.Δ with hD
  have hD0 : D ≠ 0 := by simpa [hD] using hG.hΔ
  have hFiveLe5 := hG.hFiveLe5
  have hpT : p • T = 0 := by rw [← hT]; exact addOrderOf_nsmul_eq_zero T
  have hTNe : T ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hT
    omega
  have hPKillsDouble : p • (2 • T) = 0 := by rw [smul_comm, hpT, smul_zero]
  have hTwoTNe : 2 • T ≠ 0 := by
    intro h
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [hT] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  obtain ⟨h2, h3, -⟩ := valuation_two_three_and_prime_eq_one w p hG.hValSixPOne2
  by_contra hNonzero
  push Not at hNonzero
  have hX1 : w.valuation L (scaledX E T) ^ 6 < D := by
    have h1 := hNonzero 1 (Or.inl rfl)
    rw [one_nsmul] at h1
    exact lt_of_le_of_ne (scaled_torsion_valuation_bounds hI hG T hpT).1 h1
  have hX2 : w.valuation L (scaledX E (2 • T)) ^ 6 < D :=
    lt_of_le_of_ne (scaled_torsion_valuation_bounds hI hG _ hPKillsDouble).1 (hNonzero 2 (Or.inr rfl))
  have hValCFourPowLe : w.valuation L E.c₄ ^ 6 ≤ D ^ 2 := by
    have hc := hG.hc
    rw [map_pow] at hc
    have := pow_le_pow_left₀ zero_le hc 2
    rwa [pow_pow_eq_pow_mul] at this
  have hValCubeSqLt : ∀ X : L, w.valuation L X ^ 6 < D → w.valuation L (X ^ 3) ^ 2 < D := by
    intro X hX
    rw [map_pow, pow_pow_eq_pow_mul]
    exact hX
  have hValLinearTermSqLt : ∀ X : L, w.valuation L X ^ 6 < D →
      w.valuation L (3 * (E.c₄ * X)) ^ 2 < D := by
    intro X hX
    rw [map_mul, h3, one_mul, map_mul]
    refine lt_of_pow_lt_pow_left₀ 3 zero_le ?_
    calc ((w.valuation L E.c₄ * w.valuation L X) ^ 2) ^ 3
        = w.valuation L E.c₄ ^ 6 * w.valuation L X ^ 6 := by
          rw [pow_pow_eq_pow_mul, mul_pow]
      _ ≤ D ^ 2 * w.valuation L X ^ 6 := by gcongr
      _ < D ^ 2 * D := mul_lt_mul_of_pos_left hX (pow_pos (zero_lt_iff.2 hD0) 2)
      _ = D ^ 3 := by rw [← pow_succ]
  have e : (432 : L) * ((scaledY E T - scaledY E (2 • T)) * (scaledY E T + scaledY E (2 • T))) =
      (scaledX E T ^ 3 + -(scaledX E (2 • T) ^ 3)) +
        (-(3 * (E.c₄ * scaledX E T)) + 3 * (E.c₄ * scaledX E (2 • T))) := by
    linear_combination scaled_coordinates_cubic E T hTNe - scaled_coordinates_cubic E (2 • T) hTwoTNe
  have hValFourThirtyTwo : w.valuation L (432 : L) = 1 := by
    rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3,
      one_pow, one_pow, mul_one]
  have hrhs : w.valuation L ((scaledX E T ^ 3 + -(scaledX E (2 • T) ^ 3)) +
      (-(3 * (E.c₄ * scaledX E T)) + 3 * (E.c₄ * scaledX E (2 • T)))) ^ 2 < D :=
    valuation_add_pow_lt2 (valuation_add_pow_lt2 (hValCubeSqLt _ hX1) (by rw [Valuation.map_neg]; exact hValCubeSqLt _ hX2))
      (valuation_add_pow_lt2 (by rw [Valuation.map_neg]; exact hValLinearTermSqLt _ hX1) (hValLinearTermSqLt _ hX2))
  rw [← e, map_mul, hValFourThirtyTwo, one_mul, map_mul, mul_pow] at hrhs
  have hTValBounds := scaled_torsion_valuation_bounds hI hG T hpT
  have hDivAux4 := scaled_torsion_valuation_bounds hI hG _ hPKillsDouble
  rcases lt_or_eq_of_le (valuation_sub_pow_le hTValBounds.2 hDivAux4.2) with hA | hA
  · have h := eq_of_scaled_differences_small hIndexJ hG T (2 • T) hpT hPKillsDouble hTNe hTwoTNe (valuation_sub_pow_lt2 hX1 hX2) hA
    apply hTNe
    calc T = 2 • T - T := by rw [two_nsmul, add_sub_cancel_right]
      _ = 0 := by rw [← h, sub_self]
  rcases lt_or_eq_of_le (valuation_add_pow_le hTValBounds.2 hDivAux4.2) with hB | hB
  · have h := eq_of_scaled_differences_small hIndexJ hG T (-(2 • T)) hpT (by rw [smul_neg, hPKillsDouble, neg_zero]) hTNe
      (neg_ne_zero.2 hTwoTNe) (by rw [(scaled_coordinates_neg E _).1]; exact valuation_sub_pow_lt2 hX1 hX2)
      (by rw [(scaled_coordinates_neg E _).2, sub_neg_eq_add]; exact hB)
    have hThreeKillsT : (3 : ℕ) • T = 0 := by
      calc (3 : ℕ) • T = T + 2 • T := by rw [show (3 : ℕ) = 1 + 2 from rfl, add_nsmul, one_nsmul]
        _ = -(2 • T) + 2 • T := by rw [← h]
        _ = 0 := neg_add_cancel _
    have hd := addOrderOf_dvd_of_nsmul_eq_zero hThreeKillsT
    rw [hT] at hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hsq := pow_lt_pow_left₀ hrhs zero_le two_ne_zero
  rw [mul_pow, pow_pow_eq_pow_mul, pow_pow_eq_pow_mul, hA, hB, sq] at hsq
  exact lt_irrefl _ hsq


section Character

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)} {W : WeierstrassCurve F} {p : ℕ}

lemma inertia_scaled_x_difference_lt (hI : TorsionCoordinateValuationBounds) (hG : LocalIntegralJConditions w (W.baseChange L) p)
    {σ : L ≃ₐ[F] L} (hσ : IsInertiaAt3 w σ) (P₀ : (W.baseChange L).toAffine.Point)
    (hXValPowEqDisc : w.valuation L (scaledX _ P₀) ^ 6 = w.valuation L (W.baseChange L).Δ)
    (P : (W.baseChange L).toAffine.Point) (hP : p • P = 0) :
    w.valuation L (scaledX _ (galoisPointMap W σ P) -
        scaledX _ (galoisPointMap W σ P₀) / scaledX _ P₀ * scaledX _ P) <
      w.valuation L (scaledX _ P₀) := by
  have hDiscValNeZero : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hb : scaledX _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at hXValPowEqDisc; exact hDiscValNeZero hXValPowEqDisc.symm
  have hab : w.valuation L (scaledX _ P) ≤ w.valuation L (scaledX _ P₀) := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) zero_le ?_
    rw [hXValPowEqDisc]; exact (scaled_torsion_valuation_bounds hI hG P hP).1
  have hvb : w.valuation L (σ (scaledX _ P₀)) = w.valuation L (scaledX _ P₀) := by
    refine (pow_left_inj₀ zero_le zero_le (n := 6) (by norm_num)).1 ?_
    rw [hXValPowEqDisc]; exact inertia_preserves_pow_eq_delta W hσ hG.hΔ hXValPowEqDisc
  rw [(scaled_coordinates_galois_map W σ P).1, (scaled_coordinates_galois_map W σ P₀).1]
  exact inertia_scaled_difference_lt hσ hb hab hvb

lemma inertia_scaled_y_difference_lt (hI : TorsionCoordinateValuationBounds) (hIndexJ : TorsionCoordinateSeparation)
    (hG : LocalIntegralJConditions w (W.baseChange L) p)
    {σ : L ≃ₐ[F] L} (hσ : IsInertiaAt3 w σ) (P₀ : (W.baseChange L).toAffine.Point)
    (hP₀ : p • P₀ = 0) (hPZeroNe2 : P₀ ≠ 0)
    (P : (W.baseChange L).toAffine.Point) (hP : p • P = 0) :
    w.valuation L (scaledY _ (galoisPointMap W σ P) -
        scaledY _ (galoisPointMap W σ P₀) / scaledY _ P₀ * scaledY _ P) <
      w.valuation L (scaledY _ P₀) := by
  have hPointBound := scaled_y_valuation_pow_eq_delta hI hIndexJ hG P₀ hP₀ hPZeroNe2
  have hDiscValNeZero : w.valuation L (W.baseChange L).Δ ≠ 0 := by simpa using hG.hΔ
  have hb : scaledY _ P₀ ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at hPointBound; exact hDiscValNeZero hPointBound.symm
  have hab : w.valuation L (scaledY _ P) ≤ w.valuation L (scaledY _ P₀) := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) zero_le ?_
    rw [hPointBound]; exact (scaled_torsion_valuation_bounds hI hG P hP).2
  have hvb : w.valuation L (σ (scaledY _ P₀)) = w.valuation L (scaledY _ P₀) := by
    refine (pow_left_inj₀ zero_le zero_le (n := 4) (by norm_num)).1 ?_
    rw [hPointBound]; exact inertia_preserves_pow_eq_delta W hσ hG.hΔ hPointBound
  rw [(scaled_coordinates_galois_map W σ P).2, (scaled_coordinates_galois_map W σ P₀).2]
  exact inertia_scaled_difference_lt hσ hb hab hvb

end Character

end TorsionInertia2

end ArithmeticResults
