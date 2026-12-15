/- Reading edition
Bounds the valuations of (12x + b2)⁶ and (2y + a1x + a3)⁴ by that of Δ at good places,
using nonarchimedean addition formulas for a local x-ratio parameter.
-/

module

public import P.Consequences.T.TorsionValuationAndInertiaReduction

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve
open scoped NNReal

section Algebra

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L] (W : WeierstrassCurve L)

private noncomputable def scaledXCoord (R : W.toAffine.Point) : L :=
  12 * R.xRep 0 + W.b₂ * R.xRep 1

private noncomputable def localParam (R : W.toAffine.Point) : L :=
  R.xRep 1 / scaledXCoord W R

private def sumProdCoeff (s t u : L) : L :=
  s ^ 2 + 6 * W.c₄ * s * u + 8 * W.c₆ * t * u + 9 * W.c₄ ^ 2 * u ^ 2

private def crossCoeff (s t u : L) : L :=
  2 * t * s - 6 * W.c₄ * t * u - 8 * W.c₆ * u ^ 2

private def discrimCoeff (s t u : L) : L :=
  t ^ 2 - 4 * s * u

private lemma exists_addition_formula (P Q : W.toAffine.Point) : ∃ μ : L, μ ≠ 0 ∧
    μ * (scaledXCoord W (P + Q) * scaledXCoord W (P - Q)) =
      sumProdCoeff W (scaledXCoord W P * scaledXCoord W Q)
        (scaledXCoord W P * Q.xRep 1 + P.xRep 1 * scaledXCoord W Q) (P.xRep 1 * Q.xRep 1) ∧
    μ * (scaledXCoord W (P + Q) * (P - Q).xRep 1 + (P + Q).xRep 1 * scaledXCoord W (P - Q)) =
      crossCoeff W (scaledXCoord W P * scaledXCoord W Q)
        (scaledXCoord W P * Q.xRep 1 + P.xRep 1 * scaledXCoord W Q) (P.xRep 1 * Q.xRep 1) ∧
    μ * ((P + Q).xRep 1 * (P - Q).xRep 1) =
      discrimCoeff (scaledXCoord W P * scaledXCoord W Q)
        (scaledXCoord W P * Q.xRep 1 + P.xRep 1 * scaledXCoord W Q) (P.xRep 1 * Q.xRep 1) := by
  obtain ⟨τ, hτ, h⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Affine.Point.sym2x_eq, addSubMap, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero, map_sub,
    map_pow, MvPolynomial.eval_X, map_mul, MvPolynomial.eval_C, Matrix.cons_val,
    Matrix.cons_val_one, map_add] at h0 h1 h2
  refine ⟨144 * τ, mul_ne_zero (by norm_num) hτ, ?_, ?_, ?_⟩
  · simp only [scaledXCoord, sumProdCoeff, c₄, c₆]
    linear_combination 144 * (144 * h0 + 12 * W.b₂ * h1 + W.b₂ ^ 2 * h2) -
      5184 * (P.xRep 1 * Q.xRep 1) ^ 2 * W.b_relation
  · simp only [scaledXCoord, crossCoeff, c₄, c₆]
    linear_combination 144 * (12 * h1 + 2 * W.b₂ * h2)
  · simp only [scaledXCoord, discrimCoeff]
    linear_combination 144 * h2

end Algebra

section ThetaReductionDomain

variable {L : Type*} [Field L] {W : WeierstrassCurve L} {f : AbsoluteValue L ℝ}

private lemma nonarch_add_le (hf : IsNonarchimedean f) {a b : L} {c : ℝ} (ha : f a ≤ c)
    (hb : f b ≤ c) : f (a + b) ≤ c :=
  (hf a b).trans (max_le ha hb)

private lemma nonarch_sub_le (hf : IsNonarchimedean f) {a b : L} {c : ℝ} (ha : f a ≤ c)
    (hb : f b ≤ c) : f (a - b) ≤ c := by
  rw [sub_eq_add_neg]
  exact nonarch_add_le hf ha (by rwa [map_neg_eq_map])

private lemma nonarch_natCast_le_one (hf : IsNonarchimedean f) (n : ℕ) : f n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact nonarch_add_le hf ih (by simp)

private lemma nonarch_ofNat_le_one (hf : IsNonarchimedean f) (n : ℕ) [n.AtLeastTwo] :
    f (OfNat.ofNat n : L) ≤ 1 := by
  exact nonarch_natCast_le_one hf n

private lemma localParam_parallelogram [CharZero L] [DecidableEq L] (hf : IsNonarchimedean f) {ρ e : ℝ}
    (hρ : 0 < ρ)
    (h4 : f W.c₄ ≤ ρ ^ 4) (h6 : f W.c₆ ≤ ρ ^ 6) (he : ρ ^ 2 * e < 1)
    {R Q : W.toAffine.Point} (hR : scaledXCoord W R ≠ 0) (hQ : scaledXCoord W Q ≠ 0)
    (hBezout2 : f (localParam W R) ≤ e) (hQe : f (localParam W Q) ≤ e) :
    scaledXCoord W (R + Q) ≠ 0 ∧ scaledXCoord W (R - Q) ≠ 0 ∧
      f (localParam W (R + Q) + localParam W (R - Q) -
        2 * (localParam W R + localParam W Q)) ≤ ρ ^ 4 * e ^ 3 := by
  obtain ⟨μ, hμ, h0, h1, -⟩ := exists_addition_formula W R Q
  have hRescale : R.xRep 1 = localParam W R * scaledXCoord W R := (div_mul_cancel₀ _ hR).symm
  have hQx : Q.xRep 1 = localParam W Q * scaledXCoord W Q := (div_mul_cancel₀ _ hQ).symm
  rw [hRescale, hQx] at h0 h1
  set a := scaledXCoord W R
  set b := scaledXCoord W Q
  set wR := localParam W R
  set wQ := localParam W Q
  set S := wR + wQ with hS
  set T := wR * wQ with hT
  set hStepAux5 := 1 + 6 * W.c₄ * T + 8 * W.c₆ * S * T + 9 * W.c₄ ^ 2 * T ^ 2 with hg0
  set g1 := 2 * S - 6 * W.c₄ * S * T - 8 * W.c₆ * T ^ 2 with hg1
  have e0 : μ * (scaledXCoord W (R + Q) * scaledXCoord W (R - Q)) = (a * b) ^ 2 * hStepAux5 := by
    rw [h0]; simp only [sumProdCoeff, hg0, hS, hT]; ring
  have e1 : μ * (scaledXCoord W (R + Q) * (R - Q).xRep 1 + (R + Q).xRep 1 * scaledXCoord W (R - Q)) =
      (a * b) ^ 2 * g1 := by
    rw [h1]; simp only [crossCoeff, hg1, hS, hT]; ring
  have he0 : 0 ≤ e := (AbsoluteValue.nonneg _ _).trans hBezout2
  have hr0 : 0 ≤ ρ ^ 2 * e := by positivity
  have hUS2 : f S ≤ e := nonarch_add_le hf hBezout2 hQe
  have hUSpec3 : f T ≤ e ^ 2 := by
    rw [map_mul, sq]
    exact mul_le_mul hBezout2 hQe (AbsoluteValue.nonneg _ _) he0
  have hConstraint := AbsoluteValue.nonneg f W.c₄
  have hWeight4 := AbsoluteValue.nonneg f W.c₆
  have hfSNonneg := AbsoluteValue.nonneg f S
  have hTNonneg6 := AbsoluteValue.nonneg f T
  have hr1 : ρ ^ 2 * e ≤ 1 := he.le
  have t1 : f (6 * W.c₄ * T) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul]
    calc f 6 * f W.c₄ * f T ≤ 1 * ρ ^ 4 * e ^ 2 := by
          gcongr
          exact nonarch_ofNat_le_one hf 6
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr
      _ = ρ ^ 2 * e := mul_one _
  have t2 : f (8 * W.c₆ * S * T) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul, map_mul]
    calc f 8 * f W.c₆ * f S * f T ≤ 1 * ρ ^ 6 * e * e ^ 2 := by
          gcongr
          exact nonarch_ofNat_le_one hf 8
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) ^ 2 := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 2 * e := mul_one _
  have hEstimate13 : f (9 * W.c₄ ^ 2 * T ^ 2) ≤ ρ ^ 2 * e := by
    rw [map_mul, map_mul, map_pow, map_pow]
    calc f 9 * f W.c₄ ^ 2 * f T ^ 2 ≤ 1 * (ρ ^ 4) ^ 2 * (e ^ 2) ^ 2 := by
          gcongr
          exact nonarch_ofNat_le_one hf 9
      _ = (ρ ^ 2 * e) * (ρ ^ 2 * e) ^ 3 := by ring
      _ ≤ (ρ ^ 2 * e) * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 2 * e := mul_one _
  have hDiffOneBound : f (hStepAux5 - 1) ≤ ρ ^ 2 * e := by
    have : hStepAux5 - 1 = 6 * W.c₄ * T + 8 * W.c₆ * S * T + 9 * W.c₄ ^ 2 * T ^ 2 := by
      rw [hg0]; ring
    rw [this]
    exact nonarch_add_le hf (nonarch_add_le hf t1 t2) hEstimate13
  have hOneLeValue : 1 ≤ f hStepAux5 := by
    by_contra hlt
    rw [not_le] at hlt
    have : f (hStepAux5 - (hStepAux5 - 1)) ≤ max (f hStepAux5) (ρ ^ 2 * e) :=
      nonarch_sub_le hf (le_max_left _ _) (hDiffOneBound.trans (le_max_right _ _))
    rw [sub_sub_cancel, map_one] at this
    exact absurd this (not_le.mpr (max_lt hlt he))
  have hGcdNeZero : hStepAux5 ≠ 0 := by
    intro h
    rw [h, map_zero] at hOneLeValue
    linarith
  have hab : (a * b) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero hR hQ)
  have hProdBound : scaledXCoord W (R + Q) * scaledXCoord W (R - Q) ≠ 0 := by
    intro h
    rw [h, mul_zero] at e0
    exact mul_ne_zero hab hGcdNeZero e0.symm
  have hSum := left_ne_zero_of_mul hProdBound
  have hFactorAux6 := right_ne_zero_of_mul hProdBound
  refine ⟨hSum, hFactorAux6, ?_⟩
  have hAux : (localParam W (R + Q) + localParam W (R - Q)) * hStepAux5 = g1 := by
    have h' : (localParam W (R + Q) + localParam W (R - Q)) * ((a * b) ^ 2 * hStepAux5) =
        (a * b) ^ 2 * g1 := by
      rw [← e0, ← e1]
      simp only [localParam]
      field_simp
      ring
    have h'' : (a * b) ^ 2 * ((localParam W (R + Q) + localParam W (R - Q)) * hStepAux5) =
        (a * b) ^ 2 * g1 := by
      rw [← h']; ring
    exact mul_left_cancel₀ hab h''
  have hdiff : localParam W (R + Q) + localParam W (R - Q) - 2 * (wR + wQ) =
      (g1 - 2 * S * hStepAux5) / hStepAux5 := by
    rw [eq_div_iff hGcdNeZero, sub_mul, hAux]
  have hnum : g1 - 2 * S * hStepAux5 = -(18 * W.c₄ * S * T) - 8 * W.c₆ * T ^ 2 -
      16 * W.c₆ * S ^ 2 * T - 18 * W.c₄ ^ 2 * S * T ^ 2 := by
    rw [hg0, hg1]; ring
  have u1 : f (18 * W.c₄ * S * T) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul]
    calc f 18 * f W.c₄ * f S * f T ≤ 1 * ρ ^ 4 * e * e ^ 2 := by
          gcongr
          exact nonarch_ofNat_le_one hf 18
      _ = ρ ^ 4 * e ^ 3 := by ring
  have hLeMul3 : f (8 * W.c₆ * T ^ 2) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_pow]
    calc f 8 * f W.c₆ * f T ^ 2 ≤ 1 * ρ ^ 6 * (e ^ 2) ^ 2 := by
          gcongr
          exact nonarch_ofNat_le_one hf 8
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have hLeU : f (16 * W.c₆ * S ^ 2 * T) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul, map_pow]
    calc f 16 * f W.c₆ * f S ^ 2 * f T ≤ 1 * ρ ^ 6 * e ^ 2 * e ^ 2 := by
          gcongr
          exact nonarch_ofNat_le_one hf 16
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have u4 : f (18 * W.c₄ ^ 2 * S * T ^ 2) ≤ ρ ^ 4 * e ^ 3 := by
    rw [map_mul, map_mul, map_mul, map_pow, map_pow]
    calc f 18 * f W.c₄ ^ 2 * f S * f T ^ 2 ≤ 1 * (ρ ^ 4) ^ 2 * e * (e ^ 2) ^ 2 := by
          gcongr
          exact nonarch_ofNat_le_one hf 18
      _ = ρ ^ 4 * e ^ 3 * (ρ ^ 2 * e) ^ 2 := by ring
      _ ≤ ρ ^ 4 * e ^ 3 * 1 := by gcongr; exact pow_le_one₀ hr0 hr1
      _ = ρ ^ 4 * e ^ 3 := mul_one _
  have hGOneError : f (g1 - 2 * S * hStepAux5) ≤ ρ ^ 4 * e ^ 3 := by
    rw [hnum]
    refine nonarch_sub_le hf (nonarch_sub_le hf (nonarch_sub_le hf ?_ hLeMul3) hLeU) u4
    rwa [map_neg_eq_map]
  rw [hdiff, map_div₀]
  calc f (g1 - 2 * S * hStepAux5) / f hStepAux5 ≤ f (g1 - 2 * S * hStepAux5) / 1 := by
        gcongr
    _ ≤ ρ ^ 4 * e ^ 3 := by rw [div_one]; exact hGOneError

end ThetaReductionDomain

section LocalEstimates8

variable {L : Type*} [Field L] [CharZero L] [DecidableEq L] {W : WeierstrassCurve L}
  {f : AbsoluteValue L ℝ}

private lemma localParam_nsmul_approx (hf : IsNonarchimedean f) {ρ : ℝ} (hρ : 0 < ρ)
    (h4 : f W.c₄ ≤ ρ ^ 4) (h6 : f W.c₆ ≤ ρ ^ 6) {P : W.toAffine.Point}
    (hP : scaledXCoord W P ≠ 0) (hPs : ρ ^ 2 * f (localParam W P) < 1) (n : ℕ) :
    scaledXCoord W (n • P) ≠ 0 ∧
      f (localParam W (n • P) - (n : L) ^ 2 * localParam W P) ≤
        ρ ^ 4 * f (localParam W P) ^ 3 := by
  set e := f (localParam W P) with he
  have he0 : 0 ≤ e := AbsoluteValue.nonneg _ _
  have hr0 : 0 ≤ ρ ^ 2 * e := by positivity
  have small : ∀ (R : W.toAffine.Point) (k : ℕ),
      f (localParam W R - (k : L) ^ 2 * localParam W P) ≤ ρ ^ 4 * e ^ 3 →
        f (localParam W R) ≤ e := by
    intro R k hR
    have hsplit : localParam W R = (localParam W R - (k : L) ^ 2 * localParam W P) +
        (k : L) ^ 2 * localParam W P := by ring
    rw [hsplit]
    refine nonarch_add_le hf (hR.trans ?_) ?_
    · calc ρ ^ 4 * e ^ 3 = e * (ρ ^ 2 * e) ^ 2 := by ring
        _ ≤ e * 1 := by gcongr; exact pow_le_one₀ hr0 hPs.le
        _ = e := mul_one e
    · rw [map_mul, map_pow, ← he]
      calc f (k : L) ^ 2 * e ≤ 1 * e := by
            gcongr
            exact pow_le_one₀ (AbsoluteValue.nonneg _ _) (nonarch_natCast_le_one hf k)
        _ = e := one_mul e
  have pair : ∀ k : ℕ, (scaledXCoord W (k • P) ≠ 0 ∧
      f (localParam W (k • P) - (k : L) ^ 2 * localParam W P) ≤ ρ ^ 4 * e ^ 3) ∧
      (scaledXCoord W ((k + 1) • P) ≠ 0 ∧
      f (localParam W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * localParam W P) ≤
        ρ ^ 4 * e ^ 3) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp [scaledXCoord]
      · have h0 : localParam W ((0 : ℕ) • P) - ((0 : ℕ) : L) ^ 2 * localParam W P = 0 := by
          simp [localParam]
        rw [h0, map_zero]
        positivity
      · simpa using hP
      · have h1 : localParam W ((0 + 1 : ℕ) • P) - ((0 + 1 : ℕ) : L) ^ 2 * localParam W P =
            0 := by
          simp
        rw [h1, map_zero]
        positivity
    | succ k ih =>
      obtain ⟨⟨-, hk⟩, ⟨hKTen, hkBound5⟩⟩ := ih
      refine ⟨⟨hKTen, hkBound5⟩, ?_⟩
      obtain ⟨hSum, -, hE⟩ :=
        localParam_parallelogram hf hρ h4 h6 hPs (R := (k + 1) • P) (Q := P) hKTen hP
        (small _ _ hkBound5) le_rfl
      have e1 : (k + 1) • P + P = (k + 1 + 1) • P := (succ_nsmul P (k + 1)).symm
      have e2 : (k + 1) • P - P = k • P := by rw [succ_nsmul, add_sub_cancel_right]
      rw [e1, e2] at hE
      rw [e1] at hSum
      refine ⟨hSum, ?_⟩
      have hsplit :
          localParam W ((k + 1 + 1) • P) - ((k + 1 + 1 : ℕ) : L) ^ 2 * localParam W P =
          (localParam W ((k + 1 + 1) • P) + localParam W (k • P) -
            2 * (localParam W ((k + 1) • P) + localParam W P)) -
          (localParam W (k • P) - (k : L) ^ 2 * localParam W P) +
          2 * (localParam W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * localParam W P) := by
        push_cast
        ring
      rw [hsplit]
      refine nonarch_add_le hf (nonarch_sub_le hf hE hk) ?_
      rw [map_mul]
      calc f 2 * f (localParam W ((k + 1) • P) - ((k + 1 : ℕ) : L) ^ 2 * localParam W P) ≤
            1 * (ρ ^ 4 * e ^ 3) := by
            gcongr
            exact nonarch_ofNat_le_one hf 2
        _ = ρ ^ 4 * e ^ 3 := one_mul _
  exact (pair n).1

end LocalEstimates8

section AuxSection3

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private noncomputable def adicAbs : AbsoluteValue L ℝ :=
  w.adicAbv (show (1 : ℝ≥0) < 2 by norm_num)

private lemma adicAbs_nonarch : IsNonarchimedean (adicAbs w) :=
  w.isNonarchimedean_adicAbv _

private lemma valuation_le_iff_adicAbs_le (a b : L) :
    w.valuation L a ≤ w.valuation L b ↔ adicAbs w a ≤ adicAbs w b := by
  change _ ↔ (w.adicAbvDef _ a : ℝ) ≤ (w.adicAbvDef _ b : ℝ)
  rw [NNReal.coe_le_coe, HeightOneSpectrum.adicAbvDef, HeightOneSpectrum.adicAbvDef]
  exact ((WithZeroMulInt.toNNReal_strictMono (show (1 : ℝ≥0) < 2 by norm_num)).le_iff_le).symm

private lemma adicAbs_eq_one {a : L} (ha : w.valuation L a = 1) : adicAbs w a = 1 := by
  apply le_antisymm
  · rw [← map_one (adicAbs w), ← valuation_le_iff_adicAbs_le, ha, map_one]
  · rw [← map_one (adicAbs w), ← valuation_le_iff_adicAbs_le, ha, map_one]

end AuxSection3

theorem local_denominator_bound : TorsionCoordinateValuationBounds := by
  intro L _ _ W w p x y h hΔ hp hSixP h4 hpP
  classical
  set f := adicAbs w with hF4
  have hf : IsNonarchimedean f := adicAbs_nonarch w
  have key := valuation_le_iff_adicAbs_le w
  have hSixPUnit : f (2 * 3 * p) = 1 := by
    have := adicAbs_eq_one w hSixP
    rwa [show (6 : L) = 2 * 3 by norm_num] at this
  rw [map_mul, map_mul] at hSixPUnit
  have hTwoPow4 := nonarch_ofNat_le_one hf (f := f) 2
  have hThreeBound2 := nonarch_ofNat_le_one hf (f := f) 3
  have hLabelBound := nonarch_natCast_le_one hf (f := f) p
  have hPow20 := AbsoluteValue.nonneg f (2 : L)
  have hThirtyLe := AbsoluteValue.nonneg f (3 : L)
  have hp0 := AbsoluteValue.nonneg f (p : L)
  have h2 : f 2 = 1 := by nlinarith [mul_le_mul hThreeBound2 hLabelBound hp0 zero_le_one]
  have h3 : f 3 = 1 := by nlinarith [mul_le_mul hTwoPow4 hLabelBound hp0 zero_le_one]
  have hpf : f p = 1 := by nlinarith [mul_le_mul hTwoPow4 hThreeBound2 hThirtyLe zero_le_one]
  have hValPos5 : 0 < f W.Δ := AbsoluteValue.pos _ hΔ
  set ρ := f W.Δ ^ ((12 : ℕ) : ℝ)⁻¹ with hRhoDef
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hValPos5 _
  have hRhoPowTwelve : ρ ^ 12 = f W.Δ := Real.rpow_inv_natCast_pow hValPos5.le (by norm_num)
  have hcFour : f W.c₄ ≤ ρ ^ 4 := by
    have hFour2 := (key _ _).1 h4
    rw [map_pow, ← hRhoPowTwelve] at hFour2
    exact le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) (by
      rw [← pow_mul]; exact hFour2)
  have hSixAux : f W.c₆ ≤ ρ ^ 6 := by
    have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 - 1728 * W.Δ := by linear_combination W.c_relation
    have hle : f (W.c₆ ^ 2) ≤ ρ ^ 12 := by
      rw [hrel]
      refine nonarch_sub_le hf ?_ ?_
      · rw [map_pow]
        calc f W.c₄ ^ 3 ≤ (ρ ^ 4) ^ 3 := by gcongr
          _ = ρ ^ 12 := by ring
      · rw [map_mul, hRhoPowTwelve]
        calc f 1728 * f W.Δ ≤ 1 * f W.Δ := by gcongr; exact nonarch_ofNat_le_one hf 1728
          _ = f W.Δ := one_mul _
    rw [map_pow] at hle
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (by
      rw [← pow_mul]; exact hle)
  have hX : f (12 * x + W.b₂) ≤ ρ ^ 2 := by
    by_contra hlt
    rw [not_le] at hlt
    have hRestriction2 : scaledXCoord W (Affine.Point.some x y h) = 12 * x + W.b₂ := by
      simp [scaledXCoord]
    have hXZero : 12 * x + W.b₂ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hlt
      have : 0 < ρ ^ 2 := by positivity
      linarith
    have hinv : localParam W (Affine.Point.some x y h) = (12 * x + W.b₂)⁻¹ := by
      simp [localParam, hRestriction2]
    have hPs : ρ ^ 2 * f (localParam W (Affine.Point.some x y h)) < 1 := by
      rw [hinv, map_inv₀, ← div_eq_mul_inv, div_lt_one (AbsoluteValue.pos _ hXZero)]
      exact hlt
    obtain ⟨-, hbound⟩ := localParam_nsmul_approx hf hρ hcFour hSixAux (hRestriction2 ▸ hXZero) hPs p
    rw [hpP, hinv] at hbound
    have hZeroTerm : localParam W (0 : W.toAffine.Point) = 0 := by simp [localParam]
    rw [hZeroTerm, zero_sub, map_neg_eq_map, map_mul, map_pow, hpf, one_pow, one_mul] at hbound
    have he : 0 < f (12 * x + W.b₂)⁻¹ := AbsoluteValue.pos _ (inv_ne_zero hXZero)
    have hUpper : ρ ^ 2 * f (12 * x + W.b₂)⁻¹ < 1 := hinv ▸ hPs
    have : ρ ^ 4 * f (12 * x + W.b₂)⁻¹ ^ 3 < f (12 * x + W.b₂)⁻¹ := by
      calc ρ ^ 4 * f (12 * x + W.b₂)⁻¹ ^ 3 =
            f (12 * x + W.b₂)⁻¹ * (ρ ^ 2 * f (12 * x + W.b₂)⁻¹) ^ 2 := by ring
        _ < f (12 * x + W.b₂)⁻¹ * 1 := by
          gcongr
          exact pow_lt_one₀ (by positivity) hUpper (by norm_num)
        _ = f (12 * x + W.b₂)⁻¹ := mul_one _
    linarith
  have hXZero := AbsoluteValue.nonneg f (12 * x + W.b₂)
  refine ⟨?_, ?_⟩
  · rw [key, map_pow, ← hRhoPowTwelve]
    calc f (12 * x + W.b₂) ^ 6 ≤ (ρ ^ 2) ^ 6 := by gcongr
      _ = ρ ^ 12 := by ring
  · have heq := (W.toAffine.equation_iff x y).mp h.1
    have hY : (432 : L) * (2 * y + W.a₁ * x + W.a₃) ^ 2 =
        (12 * x + W.b₂) ^ 3 - 3 * W.c₄ * (12 * x + W.b₂) - 2 * W.c₆ := by
      simp only [c₄, c₆, b₂, b₄, b₆]
      linear_combination 1728 * heq
    have hVal432 : f 432 = 1 := by
      rw [show (432 : L) = 2 ^ 4 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2, h3]
      norm_num
    have hYAux : f (2 * y + W.a₁ * x + W.a₃) ^ 2 ≤ ρ ^ 6 := by
      have := congrArg f hY
      rw [map_mul, hVal432, one_mul, map_pow] at this
      rw [this]
      refine nonarch_sub_le hf (nonarch_sub_le hf ?_ ?_) ?_
      · rw [map_pow]
        calc f (12 * x + W.b₂) ^ 3 ≤ (ρ ^ 2) ^ 3 := by gcongr
          _ = ρ ^ 6 := by ring
      · rw [map_mul, map_mul]
        calc f 3 * f W.c₄ * f (12 * x + W.b₂) ≤ 1 * ρ ^ 4 * ρ ^ 2 := by
              gcongr
          _ = ρ ^ 6 := by ring
      · rw [map_mul]
        calc f 2 * f W.c₆ ≤ 1 * ρ ^ 6 := by gcongr
          _ = ρ ^ 6 := one_mul _
    rw [key, map_pow, ← hRhoPowTwelve]
    calc f (2 * y + W.a₁ * x + W.a₃) ^ 4 = (f (2 * y + W.a₁ * x + W.a₃) ^ 2) ^ 2 := by ring
      _ ≤ (ρ ^ 6) ^ 2 := by gcongr
      _ = ρ ^ 12 := by ring

end ArithmeticResults
