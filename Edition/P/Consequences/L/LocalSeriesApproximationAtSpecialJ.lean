/- Reading edition
Combines torsion reduction, division polynomial estimates, integral power series and field
descent to obtain local approximations near j = 0 or 1728.
-/

module

public import P.Consequences.S.SpecialJLocalSeriesSpecialization

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical


private theorem le_of_pow_le_pow_nonzero {x y : WithZero (Multiplicative ℤ)} {r : ℕ} (hr : r ≠ 0)
    (h : x ^ r ≤ y ^ r) : x ≤ y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le
  rcases eq_or_ne y 0 with rfl | hy
  · rw [zero_pow hr] at h
    exact absurd (le_zero_iff.mp h) (pow_ne_zero _ hx)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_le_coe] at h
  exact WithZero.coe_le_coe.mpr ((pow_le_pow_iff_left hr).mp h)

private theorem eq_one_of_mul_eq_one_of_le_one {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 ∧ b = 1 := by
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a
  · calc (1 : WithZero (Multiplicative ℤ)) = a * b := h.symm
      _ ≤ 1 * b := by gcongr
      _ = b := one_mul b

private theorem series_coeff_denominator_ne_zero (K : Type) [Field K] [CharZero K] (n : ℕ) :
    (((6 * (3 * n + 1).factorial : ℕ) : K)) ^ (100 * n) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (by positivity))

private theorem descend_special_j_series (hCoeffFormula5 : AdaptedLiftCoefficientFormula) {L L' : Type} [Field L] [Field L']
    [CharZero L] [CharZero L'] [Algebra L L'] (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) (u : L)
    (hu : u ≠ 0) (φ' : L'⟦X⟧) (h' : IsNormalizedSchwarzianSolution (j₀ : L') (algebraMap L L' u) φ') :
    ∃ φ : L⟦X⟧, IsNormalizedSchwarzianSolution (j₀ : L) u φ ∧ PowerSeries.map (algebraMap L L') φ = φ' := by
  obtain ⟨P, -, hP⟩ := hCoeffFormula5 j₀ hj
  set φ : L⟦X⟧ := PowerSeries.mk fun n =>
    Polynomial.aeval u (P n) / (((6 * (3 * n + 1).factorial : ℕ) : L)) ^ (100 * n) with hφ
  refine ⟨φ, (hP L u φ hu).mpr fun n => ?_, ?_⟩
  · rw [hφ, coeff_mk, mul_div_cancel₀ _ (series_coeff_denominator_ne_zero L n)]
  · ext n
    have hn := (hP L' (algebraMap L L' u) φ'
      ((map_ne_zero (algebraMap L L')).mpr hu)).mp h' n
    rw [coeff_map, hφ, coeff_mk, map_div₀, map_pow, map_natCast,
      ← Polynomial.aeval_algebraMap_apply, ← hn, mul_div_cancel_left₀ _ (series_coeff_denominator_ne_zero L' n)]


private theorem descend_special_j_multiplier {L L' : Type} [Field L] [Field L'] [CharZero L] [Algebra L L']
    (p : ℕ) (hp : p ≠ 0) (j₀ : ℤ) {ξ : L} (hξ : IsPrimitiveRoot ξ 12) {u' : L'}
    (h : isSpecialJPrimeSlope p j₀ u') :
    ∃ u : L, isSpecialJPrimeSlope p j₀ u ∧ algebraMap L L' u = u' ∧ u ≠ 0 := by
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hSix9 : ξ ^ 6 = -1 :=
    (hξ.pow_of_dvd (by norm_num : 6 ≠ 0) (by norm_num : 6 ∣ 12)).eq_neg_one_of_two_right
  have hω : (ξ ^ 4) ^ 2 + ξ ^ 4 + 1 = 0 := by
    have h3 := hξ.pow_of_dvd (by norm_num : 4 ≠ 0) (by norm_num : 4 ∣ 12)
    have hs := h3.geom_sum_eq_zero (by norm_num : 1 < 12 / 4)
    norm_num [Finset.sum_range_succ] at hs
    linear_combination hs
  obtain ⟨a, b, θ', h1 | h2⟩ := h
  · obtain ⟨rfl, hθ, hab, hu⟩ := h1
    have hProdZero7 : (θ' - algebraMap L L' (ξ ^ 3)) * (θ' + algebraMap L L' (ξ ^ 3)) = 0 := by
      have : algebraMap L L' (ξ ^ 3) ^ 2 = -1 := by
        rw [← map_pow, ← pow_mul, hSix9, map_neg, map_one]
      linear_combination hθ - this
    obtain ⟨θ, hThetaRoot2, hThetaMap3⟩ : ∃ θ : L, θ ^ 2 + 1 = 0 ∧ algebraMap L L' θ = θ' := by
      rcases mul_eq_zero.mp hProdZero7 with h | h
      · exact ⟨ξ ^ 3, by rw [← pow_mul, hSix9]; ring, (sub_eq_zero.mp h).symm⟩
      · refine ⟨-ξ ^ 3, by rw [neg_sq, ← pow_mul, hSix9]; ring, ?_⟩
        rw [map_neg]; linear_combination -h
    have hAlgIdentity : (a : L) ^ 2 + (b : L) ^ 2 = p := by exact_mod_cast congrArg (Int.cast (R := L)) hab
    have hNonzero : (a : L) + b * θ ≠ 0 := by
      intro h0
      apply hpL
      rw [← hAlgIdentity]
      linear_combination ((a : L) - b * θ) * h0 + (b : L) ^ 2 * hThetaRoot2
    refine ⟨((a : L) + b * θ) ^ 4 / (p : L) ^ 2, ⟨a, b, θ, Or.inl ⟨rfl, hThetaRoot2, hab, ?_⟩⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (pow_ne_zero _ hpL)]
    · have hpCastNe : (p : L') ≠ 0 := by
        rw [← map_natCast (algebraMap L L')]; exact (map_ne_zero _).mpr hpL
      rw [map_div₀, map_pow, map_pow, map_natCast, map_add, map_mul, map_intCast, map_intCast,
        hThetaMap3, ← hu, mul_div_cancel_right₀ _ (pow_ne_zero _ hpCastNe)]
    · exact div_ne_zero (pow_ne_zero _ hNonzero) (pow_ne_zero _ hpL)
  · obtain ⟨rfl, hθ, hab, hu⟩ := h2
    have hProdZero7 : (θ' - algebraMap L L' (ξ ^ 4)) * (θ' - algebraMap L L' ((ξ ^ 4) ^ 2)) = 0 := by
      have e1 : algebraMap L L' (ξ ^ 4) + algebraMap L L' ((ξ ^ 4) ^ 2) = -1 := by
        rw [← map_add, show ξ ^ 4 + (ξ ^ 4) ^ 2 = -1 by linear_combination hω, map_neg, map_one]
      have e2 : algebraMap L L' (ξ ^ 4) * algebraMap L L' ((ξ ^ 4) ^ 2) = 1 := by
        rw [← map_mul, show ξ ^ 4 * (ξ ^ 4) ^ 2 = 1 by
          rw [← pow_succ', ← pow_mul]; exact hξ.pow_eq_one, map_one]
      linear_combination hθ - θ' * e1 + e2
    obtain ⟨θ, hThetaRoot2, hThetaMap3⟩ : ∃ θ : L, θ ^ 2 + θ + 1 = 0 ∧ algebraMap L L' θ = θ' := by
      rcases mul_eq_zero.mp hProdZero7 with h | h
      · exact ⟨ξ ^ 4, hω, (sub_eq_zero.mp h).symm⟩
      · refine ⟨(ξ ^ 4) ^ 2, ?_, (sub_eq_zero.mp h).symm⟩
        linear_combination ((ξ ^ 4) ^ 2 - ξ ^ 4 + 1) * hω
    have hAlgIdentity : (a : L) ^ 2 - a * b + (b : L) ^ 2 = p := by
      exact_mod_cast congrArg (Int.cast (R := L)) hab
    have hNonzero : (a : L) + b * θ ≠ 0 := by
      intro h0
      apply hpL
      rw [← hAlgIdentity]
      linear_combination ((a : L) - b - b * θ) * h0 + (b : L) ^ 2 * hThetaRoot2
    refine ⟨((a : L) + b * θ) ^ 6 / (p : L) ^ 3, ⟨a, b, θ, Or.inr ⟨rfl, hThetaRoot2, hab, ?_⟩⟩, ?_, ?_⟩
    · rw [div_mul_cancel₀ _ (pow_ne_zero _ hpL)]
    · have hpCastNe : (p : L') ≠ 0 := by
        rw [← map_natCast (algebraMap L L')]; exact (map_ne_zero _).mpr hpL
      rw [map_div₀, map_pow, map_pow, map_natCast, map_add, map_mul, map_intCast, map_intCast,
        hThetaMap3, ← hu, mul_div_cancel_right₀ _ (pow_ne_zero _ hpCastNe)]
    · exact div_ne_zero (pow_ne_zero _ hNonzero) (pow_ne_zero _ hpL)


private theorem point_map_base_change {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) (P : (W.baseChange K).toAffine.Point) :
    (Affine.Point.map (W' := W) (Algebra.ofId K K') P).xRep 0 = algebraMap K K' (P.xRep 0) := by
  cases P with
  | zero => exact (map_one (algebraMap K K')).symm
  | some x y h => simp [Affine.Point.map_some]

private theorem quotient_j_base_change {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) (p : ℕ) (T : (W.baseChange K).toAffine.Point) :
    torsionInvariant (W.baseChange K') p (Affine.Point.map (W' := W) (Algebra.ofId K K') T) =
      algebraMap K K' (torsionInvariant (W.baseChange K) p T) := by
  have hx : ∀ k : ℕ, (k • Affine.Point.map (W' := W) (Algebra.ofId K K') T).xRep 0 =
      algebraMap K K' ((k • T).xRep 0) := fun k => by
    rw [← map_nsmul, point_map_base_change]
  simp only [torsionInvariant, normalizedTorsionProduct, importedTwoCubic, hx]
  simp [WeierstrassCurve.baseChange, map_sum, map_prod, map_ofNat]

private theorem jInv_base_change {K K' : Type} [Field K] [Field K'] [Algebra K K']
    (W : WeierstrassCurve K) : jInv2 (W.baseChange K') = algebraMap K K' (jInv2 W) := by
  simp [jInv2, WeierstrassCurve.baseChange]

private theorem jInv_variable_change {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) : jInv2 (C • W) = jInv2 W := by
  simp only [jInv2, variableChange_c₄, variableChange_Δ]
  rcases eq_or_ne W.Δ 0 with h | h
  · simp [h]
  · field_simp


private theorem valuation_natCast_le_one3 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private theorem valuation_units_of_six_unit {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (hSix9 : w.valuation L 6 = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L 1728 = 1 := by
  have h2 := valuation_natCast_le_one3 w 2
  have h3 := valuation_natCast_le_one3 w 3
  push_cast at h2 h3
  obtain ⟨e2, hValLt28⟩ := eq_one_of_mul_eq_one_of_le_one h2 h3 (by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, hSix9])
  refine ⟨e2, hValLt28, ?_⟩
  rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, e2, hValLt28]
  simp

private theorem valuation_factors_of_six_mul_unit {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 6 = 1 ∧ w.valuation L (p : L) = 1 := by
  have hSix9 := valuation_natCast_le_one3 w 6
  push_cast at hSix9
  exact eq_one_of_mul_eq_one_of_le_one hSix9 (valuation_natCast_le_one3 w p) (by rw [← map_mul, h])


private theorem exists_special_j_point_automorphism (hVarChange : VariableChangePointEquivalence) {L : Type} [Field L] (j₀ : ℤ)
    (θ : L) (hθ : j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∨ j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0) :
    ∃ e : (specialJFamily j₀ (0 : L)).toAffine.Point ≃+ (specialJFamily j₀ (0 : L)).toAffine.Point,
      ∀ P, P ≠ 0 → (e P).xRep 0 = specialJAutomorphismX j₀ θ (P.xRep 0) := by
  rcases hθ with ⟨rfl, hθ⟩ | ⟨rfl, hθ⟩
  · have hThetaNe18 : θ ≠ 0 := by rintro rfl; norm_num at hθ
    let C : VariableChange L    := ⟨Units.mk0 θ hThetaNe18, 0, 0, 0⟩
    have hC : C • specialJFamily       1728 (0 : L) = specialJFamily 1728 (0 : L) := by
      have h4 : θ ^ 4 = 1 :=    by linear_combination (θ ^ 2 - 1) * hθ
      ext <;> simp [C, specialJFamily, variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆]
      field_simp
      linear_combination -27    * h4
    have key := hVarChange L (specialJFamily 1728 (0 : L)) C
    rw [hC] at key
    obtain ⟨e, he⟩ := key
    refine ⟨e, fun P hP => ?_⟩
    rw [he P hP]
    simp only [C, specialJAutomorphismX,      ↓reduceIte, Units.val_mk0, add_zero]
    linear_combination P.xRep   0 * hθ
  · have hThetaCube5 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
    have hThetaNe18 : θ ^ 2 ≠ 0 := by
      intro h; rw [show θ ^ 3 =     θ ^ 2 * θ by ring, h, zero_mul] at hThetaCube5; exact zero_ne_one hThetaCube5
    let C : VariableChange L :=     ⟨Units.mk0 (θ ^ 2) hThetaNe18, 0, 0, 0⟩
    have hC : C • specialJFamily 0 (0      : L) = specialJFamily 0 (0 : L) := by
      have h12 : (θ ^ 2) ^ 6 = 1    := by
        rw [← pow_mul, show 2 *     6 = 3 * 4 by norm_num, pow_mul, hThetaCube5, one_pow]
      ext <;> simp [C, specialJFamily,     variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆]
      have hThetaPow12 : θ ^ 12 = 1 :=  by rw [show 12 = 3 * 4 by norm_num, pow_mul, hThetaCube5, one_pow]
      have hinv : θ⁻¹ ^ 12 = 1 :=   by rw [inv_pow, hThetaPow12, inv_one]
      linear_combination 54 * hinv
    have key := hVarChange L (specialJFamily  0 (0 : L)) C
    rw [hC] at key
    obtain ⟨e, he⟩ := key
    refine ⟨e, fun P hP => ?_⟩
    rw [he P hP]
    simp only [C, specialJAutomorphismX, Units.val_mk0, add_zero]
    norm_num
    left
    linear_combination θ * hThetaCube5

private def SpecialModelSeriesApproximation : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (s : Finset (specialJFamily j₀ (0 : L)).toAffine.Point)
    (T : (specialJFamily j₀ t₀).toAffine.Point), p.Prime → 5 ≤ p → SpecialJPrimeNormData p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → s.card = p ^ 2 →
    (∀ Q ∈ s, p • Q = 0) → addOrderOf T = p →
    w.valuation L ((l • T).xRep 0 - specialJAutomorphismX j₀ θ (T.xRep 0)) < 1 →
      ∃ (u : L) (φ : L⟦X⟧), isSpecialJPrimeSlope p j₀ u ∧ IsNormalizedSchwarzianSolution (j₀ : L) u φ ∧
        w.valuation L (jInv2 (specialJFamily j₀ t₀) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (torsionInvariant (specialJFamily j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (jInv2 (specialJFamily j₀ t₀) - j₀)) ≤
              w.valuation L (jInv2 (specialJFamily j₀ t₀) - j₀) ^ μ



private theorem special_model_jInv_sub {L : Type} [Field L] [CharZero L] (j₀ : ℤ) (t : L)
    (hj : j₀ = 0 ∨ j₀ = 1728) (h1 : j₀ = 1728 → 1 - t ^ 2 ≠ 0) (h0 : j₀ = 0 → t ^ 3 - 1 ≠ 0) :
    jInv2 (specialJFamily j₀ t) - j₀ =
      if j₀ = 1728 then 1728 * t ^ 2 / (1 - t ^ 2) else 1728 * t ^ 3 / (t ^ 3 - 1) := by
  rcases hj with rfl | rfl
  · have h := h0 rfl
    simp only [jInv2, specialJFamily, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
    rw [div_eq_div_iff (by
      intro h'; apply h; linear_combination h' / 1259712) h]
    ring
  · have h := h1 rfl
    simp only [jInv2, specialJFamily, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
    rw [div_sub' (by
      intro h'; apply h; linear_combination h' / 1259712), div_eq_div_iff (by
      intro h'; apply h; linear_combination h' / 1259712) h]
    ring


private theorem valuation_special_model_jInv_sub {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (j₀ : ℤ) (t₀ : L) (hj : j₀ = 0 ∨ j₀ = 1728)
    (hSix9 : w.valuation L 6 = 1) (ht : w.valuation L t₀ < 1) :
    w.valuation L (jInv2 (specialJFamily j₀ t₀) - j₀) =
      w.valuation L t₀ ^ (if j₀ = 1728 then 2 else 3) := by
  obtain ⟨-, -, h1728⟩ := valuation_units_of_six_unit w hSix9
  have hsq : w.valuation L (t₀ ^ 2) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num)
  have hcu : w.valuation L (t₀ ^ 3) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le ht (by norm_num)
  have e1 : w.valuation L (1 - t₀ ^ 2) = 1 := Valuation.map_one_sub_of_lt _ hsq
  have e0 : w.valuation L (t₀ ^ 3 - 1) = 1 := by
    rw [← neg_sub, Valuation.map_neg]; exact Valuation.map_one_sub_of_lt _ hcu
  have n1 : 1 - t₀ ^ 2 ≠ 0 := fun h => by rw [h, map_zero] at e1; exact zero_ne_one e1
  have n0 : t₀ ^ 3 - 1 ≠ 0 := fun h => by rw [h, map_zero] at e0; exact zero_ne_one e0
  rw [special_model_jInv_sub j₀ t₀ hj (fun _ => n1) (fun _ => n0)]
  split_ifs
  · rw [map_div₀, map_mul, h1728, e1, map_pow]; simp
  · rw [map_div₀, map_mul, h1728, e0, map_pow]; simp

private def SpecialModelTorsionReduction : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (s : Finset (specialJFamily j₀ (0 : L)).toAffine.Point)
    (T : (specialJFamily j₀ t₀).toAffine.Point), p.Prime → 5 ≤ p → SpecialJPrimeNormData p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → s.card = p ^ 2 →
    (∀ Q ∈ s, p • Q = 0) → addOrderOf T = p →
    w.valuation L ((l • T).xRep 0 - specialJAutomorphismX j₀ θ (T.xRep 0)) < 1 →
      ∃ P₀ : (specialJFamily j₀ (0 : L)).toAffine.Point, addOrderOf P₀ = p ∧
        (l • P₀).xRep 0 = specialJAutomorphismX j₀ θ (P₀.xRep 0) ∧
        (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
          w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) ∧
        ∀ k : ℕ, 0 < k → k < p →
          w.valuation L (((specialJFamily j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1

private def SeriesApproximationFromReduction : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (j₀ a b : ℤ) (l : ℕ)
    (θ t₀ : L) (p : ℕ) (T : (specialJFamily j₀ t₀).toAffine.Point)
    (P₀ : (specialJFamily j₀ (0 : L)).toAffine.Point), p.Prime → 5 ≤ p → SpecialJPrimeNormData p j₀ a b l θ →
    w.valuation L (6 * p : L) = 1 → w.valuation L t₀ < 1 → addOrderOf T = p →
    addOrderOf P₀ = p → (l • P₀).xRep 0 = specialJAutomorphismX j₀ θ (P₀.xRep 0) →
    (∀ k : ℕ, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 ∧
      w.valuation L ((k • T).xRep 0 - (k • P₀).xRep 0) < 1) →
    (∀ k : ℕ, 0 < k → k < p →
      w.valuation L (((specialJFamily j₀ (0 : L)).preΨ p).derivative.eval ((k • P₀).xRep 0)) = 1) →
      ∃ (u : L) (φ : L⟦X⟧), isSpecialJPrimeSlope p j₀ u ∧ IsNormalizedSchwarzianSolution (j₀ : L) u φ ∧
        w.valuation L (jInv2 (specialJFamily j₀ t₀) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (torsionInvariant (specialJFamily j₀ t₀) p T - j₀ -
            (trunc μ φ).eval (jInv2 (specialJFamily j₀ t₀) - j₀)) ≤
              w.valuation L (jInv2 (specialJFamily j₀ t₀) - j₀) ^ μ


private theorem special_model_torsion_reduction (hVarChange : VariableChangePointEquivalence) (hSeparation10 : SpecialFiberTorsionSeparation)
    (hCongruence5 : TorsionSpecializationCongruence) : SpecialModelTorsionReduction := by
  intro L _ _ w j₀ a b l θ t₀ p s T hp hFiveLe9 hprime hSixPVal ht₀ hs hExtensionEstimate2 hT hStarLt
  have hθ : j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∨ j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 := by
    rcases hprime.1 with h | h
    exacts [Or.inl ⟨h.1, h.2.1⟩, Or.inr ⟨h.1, h.2.1⟩]
  have hjSpecial : j₀ = 0 ∨ j₀ = 1728 := by rcases hθ with h | h; exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨P₀, hP₀, hP0Spec2⟩ := hCongruence5 L w j₀ t₀ p s T hjSpecial hp hFiveLe9 hSixPVal ht₀ hs hExtensionEstimate2 hT
  obtain ⟨e, he⟩ := exists_special_j_point_automorphism hVarChange j₀ θ hθ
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
  set m := l % p with hm
  have hm0 : m ≠ 0 := by
    intro h
    exact hpNotDvdL (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero h))
  have hmp : m < p := Nat.mod_lt _ hp.pos
  have hSmulTEq : l • T = m • T := by rw [hm, ← hT, mod_addOrderOf_nsmul]
  have hSmulPointEq : l • P₀ = m • P₀ := by rw [hm, ← hP₀, mod_addOrderOf_nsmul]
  have hmPNe : m • P₀ ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hm0 (hP₀ ▸ hmp)
  have hpKillsMultiples : ∀ k : ℕ, p • (k • P₀) = 0 := fun k => by
    rw [← mul_nsmul, mul_comm, mul_nsmul, ← hP₀, addOrderOf_nsmul_eq_zero, nsmul_zero]
  have hPointNe : P₀ ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hP₀
    exact hp.ne_one hP₀.symm
  have hImagePointNe : e P₀ ≠ 0 := (map_ne_zero_iff e e.injective).mpr hPointNe
  have hpQ : p • e P₀ = 0 := by rw [← map_nsmul, ← hP₀, addOrderOf_nsmul_eq_zero, map_zero]
  obtain ⟨-, -, hsep⟩ :=
    hSeparation10 L w j₀ p s hjSpecial hp hFiveLe9 hSixPVal hs hExtensionEstimate2 (m • P₀) (e P₀) (hpKillsMultiples m) hpQ hmPNe
  have hTransformSub : ∀ x y : L,
      specialJAutomorphismX j₀ θ x - specialJAutomorphismX j₀ θ y = specialJAutomorphismX j₀ θ (x - y) := by
    intro x y; unfold specialJAutomorphismX; split_ifs <;> ring
  have hTransformValLe : ∀ z : L, w.valuation L (specialJAutomorphismX j₀ θ z) ≤ w.valuation L z := by
    intro z
    unfold specialJAutomorphismX
    split_ifs with h
    · rw [Valuation.map_neg]
    · have hThetaCube5 : θ ^ 3 = 1 := by
        rcases hθ with h' | h'
        · exact absurd h'.1 h
        · linear_combination (θ - 1) * h'.2
      have hThetaValLeOne : w.valuation L θ ≤ 1 := by
        refine le_of_pow_le_pow_nonzero (r := 3) (by norm_num) ?_
        rw [← map_pow, hThetaCube5, map_one, one_pow]
      rw [map_mul]
      calc w.valuation L θ * w.valuation L z ≤ 1 * w.valuation L z := by gcongr
        _ = w.valuation L z := one_mul _
  have hc : w.valuation L ((m • P₀).xRep 0 - (e P₀).xRep 0) < 1 := by
    have e1 := hP0Spec2 m (Nat.pos_of_ne_zero hm0) hmp
    have hValLt28 : w.valuation L (specialJAutomorphismX j₀ θ (T.xRep 0) - specialJAutomorphismX j₀ θ (P₀.xRep 0)) < 1 := by
      rw [hTransformSub]
      exact lt_of_le_of_lt (hTransformValLe _) (by simpa using hP0Spec2 1 one_pos hp.one_lt)
    have hsum : (m • P₀).xRep 0 - (e P₀).xRep 0 =
        -((m • T).xRep 0 - (m • P₀).xRep 0) + ((l • T).xRep 0 - specialJAutomorphismX j₀ θ (T.xRep 0)) +
          (specialJAutomorphismX j₀ θ (T.xRep 0) - specialJAutomorphismX j₀ θ (P₀.xRep 0)) := by
      rw [he P₀ hPointNe, hSmulTEq]; ring
    rw [hsum]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ hStarLt) hValLt28
    rwa [Valuation.map_neg]
  have hImagePointCases : e P₀ = m • P₀ ∨ e P₀ = -(m • P₀) := by
    by_contra h
    push Not at h
    have := hsep hImagePointNe h.1 h.2
    rw [this] at hc
    exact lt_irrefl _ hc
  have hSmallMultiplesNe : ∀ k : ℕ, 0 < k → k < p → k • P₀ ≠ 0 := fun k hk hkp =>
    nsmul_ne_zero_of_lt_addOrderOf hk.ne' (hP₀ ▸ hkp)
  refine ⟨P₀, hP₀, ?_, fun k hk hkp => ⟨?_, hP0Spec2 k hk hkp⟩, fun k hk hkp => ?_⟩
  · rw [hSmulPointEq, ← he P₀ hPointNe]
    rcases hImagePointCases with h | h
    · rw [h]
    · rw [h, Affine.Point.xRep_neg]
  · exact (hSeparation10 L w j₀ p s hjSpecial hp hFiveLe9 hSixPVal hs hExtensionEstimate2 (k • P₀) (k • P₀) (hpKillsMultiples k) (hpKillsMultiples k)
      (hSmallMultiplesNe k hk hkp)).1
  · exact (hSeparation10 L w j₀ p s hjSpecial hp hFiveLe9 hSixPVal hs hExtensionEstimate2 (k • P₀) (k • P₀) (hpKillsMultiples k) (hpKillsMultiples k)
      (hSmallMultiplesNe k hk hkp)).2.1

private theorem series_approximation_from_reduction (hDiv : OddDivisionPolynomialCriterion) (hIntegralLift2 : IntegralTorsionSeriesLift)
    (hAdaptedExpansion : AdaptedTorsionInvariantExpansion) (hInt : AdaptedLiftCoefficientIntegrality) : SeriesApproximationFromReduction := by
  intro L _ _ w j₀ a b l θ t₀ p T P₀ hp hFiveLe9 hprime hSixPVal ht₀ hT hP₀ hAutX hk hDerivUnit5
  obtain ⟨u, φ, hu, hφ, hcong⟩ := special_j_local_approximation hDiv hIntegralLift2 hAdaptedExpansion hInt L w j₀ a b l θ
    t₀ p T P₀ hp hFiveLe9 hprime hSixPVal ht₀ hT hP₀ hAutX hk hDerivUnit5
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  refine ⟨u, φ, hu, hφ, ?_, hcong⟩
  rw [valuation_special_model_jInv_sub w j₀ t₀ hj (valuation_factors_of_six_mul_unit w p hSixPVal).1 ht₀]
  exact pow_lt_one₀ zero_le ht₀ (by split_ifs <;> norm_num)

private theorem special_model_series_approximation (hVarChange : VariableChangePointEquivalence) (hDiv : OddDivisionPolynomialCriterion)
    (hSeparation10 : SpecialFiberTorsionSeparation) (hCongruence5 : TorsionSpecializationCongruence) (hIntegralLift2 : IntegralTorsionSeriesLift)
    (hAdaptedExpansion : AdaptedTorsionInvariantExpansion) (hInt : AdaptedLiftCoefficientIntegrality) : SpecialModelSeriesApproximation := by
  intro L _ _ w j₀ a b l θ t₀ p s T hp hFiveLe9 hprime hSixPVal ht₀ hs hExtensionEstimate2 hT hStarLt
  obtain ⟨P₀, hP₀, hAutX, hk, hDerivUnit5⟩ :=
    special_model_torsion_reduction hVarChange hSeparation10 hCongruence5 L w j₀ a b l θ t₀ p s T hp hFiveLe9 hprime hSixPVal ht₀ hs hExtensionEstimate2 hT hStarLt
  exact series_approximation_from_reduction hDiv hIntegralLift2 hAdaptedExpansion hInt L w j₀ a b l θ t₀ p T P₀ hp hFiveLe9 hprime hSixPVal ht₀
    hT hP₀ hAutX hk hDerivUnit5

private theorem descend_special_model_approximation (hVarChange : VariableChangePointEquivalence)
    (hCoeffFormula5 : AdaptedLiftCoefficientFormula) (hNF : SpecialJLocalModelExistence) (hInvariantChange : TorsionInvariantVariableChange)
    (hEigen4 : SpecialJTorsionCongruence) (hSeriesApprox : SpecialModelSeriesApproximation) : InertialTorsionInvariantExpansion := by
  intro F L _ _ _ _ W p T w ξ hΔ hp hFiveLe9 hT hξ hCurveSpec
  obtain ⟨j₀, a, b, l, θ, hprime, hP0Spec2, hThetaRelation⟩ := hEigen4 F L W p T w ξ hΔ hp hFiveLe9 hT hξ hCurveSpec
  have hjSpecial : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hprime.1 with h | h
    exacts [Or.inr h.1, Or.inl h.1]
  obtain ⟨hSixPVal, hThetaSpec, -⟩ := hCurveSpec
  obtain ⟨hSix9, -⟩ := valuation_factors_of_six_mul_unit w p hSixPVal
  obtain ⟨-, -, h1728⟩ := valuation_units_of_six_unit w hSix9
  have hDeltaBaseNe : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  have hJInvBase : jInv2 (W.baseChange L) = algebraMap F L (W.c₄ ^ 3 / W.Δ) := jInv_base_change W
  have hc₄ : j₀ = 1728 → (W.baseChange L).c₄ ≠ 0 := by
    rintro rfl h0
    have : jInv2 (W.baseChange L) = 0 := by simp [jInv2, h0]
    rw [this] at hP0Spec2
    norm_num [h1728] at hP0Spec2
  have hCSixNeOfJZero : j₀ = 0 → (W.baseChange L).c₆ ≠ 0 := by
    rintro rfl h0
    have : jInv2 (W.baseChange L) = 1728 := by
      rw [jInv2, div_eq_iff hDeltaBaseNe]
      linear_combination ((W.baseChange L).c_relation).symm + (W.baseChange L).c₆ * h0
    rw [this] at hP0Spec2
    norm_num [h1728] at hP0Spec2
  obtain ⟨L', _, _, _, w', r, t₀, C, s, hr, hValuationExt, ht₀, hC, hs, hExtensionEstimate2⟩ :=
    hNF L (W.baseChange L) w j₀ p hDeltaBaseNe hp hjSpecial hc₄ hCSixNeOfJZero hSix9 (hJInvBase ▸ hThetaSpec) hP0Spec2
  obtain ⟨ε, hε⟩ := hVarChange L' ((W.baseChange L).baseChange L') C
  let mappedPoint : ((W.baseChange L).baseChange L').toAffine.Point :=
    Affine.Point.map (W' := W.baseChange L) (Algebra.ofId L L') T
  have hMappedXRep : mappedPoint.xRep 0 = algebraMap L L' (T.xRep 0) := point_map_base_change (W.baseChange L) T
  have hMappedOrder2 : addOrderOf mappedPoint = p := by
    rw [← hT]
    exact addOrderOf_injective _ (Affine.Point.map_injective _) T
  let T' := ε.symm mappedPoint
  have hXRepMap : (ε T').xRep 0 = algebraMap L L' (T.xRep 0) := by
    simp only [T', AddEquiv.apply_symm_apply, hMappedXRep]
  have hOrderTPrime : addOrderOf T' = p := by
    rw [← hMappedOrder2]
    exact addOrderOf_injective ε.symm.toAddMonoidHom ε.symm.injective mappedPoint
  have hStarLt := hThetaRelation L' w' r t₀ C ε T' hr hValuationExt ht₀ hC hε hXRepMap
  have hValSixP : w'.valuation L' (6 * p : L') = 1 := by
    have := hValuationExt (6 * p : L)
    rw [hSixPVal, one_pow, map_mul, map_natCast, map_ofNat] at this
    exact this
  have hLiftedSpec : SpecialJPrimeNormData p j₀ a b l (algebraMap L L' θ) := by
    obtain ⟨h1 | h2, hd⟩ := hprime
    · obtain ⟨e1, e2, hValLt28, hSecondEq6⟩ := h1
      refine ⟨Or.inl ⟨e1, ?_, hValLt28, hSecondEq6⟩, hd⟩
      rw [← map_pow, ← map_one (algebraMap L L'), ← map_add, e2, map_zero]
    · obtain ⟨e1, e2, hValLt28, hSecondEq6⟩ := h2
      refine ⟨Or.inr ⟨e1, ?_, hValLt28, hSecondEq6⟩, hd⟩
      rw [← map_pow, ← map_one (algebraMap L L'), ← map_add, ← map_add, e2, map_zero]
  have key := hSeriesApprox L' w' j₀ a b l (algebraMap L L' θ) t₀ p s
  rw [← hC] at key
  obtain ⟨u', φ', hu', hφ', -, hExtEstimate⟩ := key T' hp hFiveLe9 hLiftedSpec hValSixP ht₀ hs hExtensionEstimate2 hOrderTPrime hStarLt
  have hBaseChangeDeltaNe : ((W.baseChange L).baseChange L').Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hDeltaBaseNe
  have hJInvScaled : jInv2 (C • (W.baseChange L).baseChange L') =
      algebraMap L L' (jInv2 (W.baseChange L)) := by
    rw [jInv_variable_change, jInv_base_change]
  have hQ : torsionInvariant (C • (W.baseChange L).baseChange L') p T' =
      algebraMap L L' (torsionInvariant (W.baseChange L) p T) := by
    rw [hInvariantChange L' ((W.baseChange L).baseChange L') C ε p T' hBaseChangeDeltaNe hε hp hOrderTPrime]
    simp only [T', AddEquiv.apply_symm_apply]
    exact quotient_j_base_change (W.baseChange L) p T
  obtain ⟨u, hu, hUSpec, hu0⟩ := descend_special_j_multiplier p hp.ne_zero j₀ hξ hu'
  rw [← hUSpec] at hφ'
  obtain ⟨φ, hφ, hPhiSpec⟩ := descend_special_j_series hCoeffFormula5 j₀ hjSpecial u hu0 φ' hφ'
  refine ⟨j₀, u, φ, hu, hφ, hP0Spec2, fun μ => ⟨?_, ?_⟩⟩
  · obtain ⟨c1, -⟩ := hExtEstimate μ
    rw [← hPhiSpec, coeff_map, hValuationExt] at c1
    exact le_of_pow_le_pow_nonzero hr.ne' (by rwa [one_pow])
  · obtain ⟨-, c2⟩ := hExtEstimate μ
    have hJZeroCast : ((j₀ : ℤ) : L') = algebraMap L L' (j₀ : L) := (map_intCast _ _).symm
    rw [hQ, hJInvScaled, ← hPhiSpec, trunc_map, hJZeroCast, ← map_sub, Polynomial.eval_map,
      ← map_sub (algebraMap L L') (jInv2 (W.baseChange L)) (j₀ : L), Polynomial.eval₂_at_apply,
      ← map_sub, hValuationExt, hValuationExt, ← pow_mul, mul_comm, pow_mul] at c2
    exact le_of_pow_le_pow_nonzero hr.ne' c2

theorem local_series_approximation_of_aux : SpecialJLocalExpansionReduction :=
  fun hVarChange hCoeffFormula5 hNF hInvariantChange hEigen4 hDiv hSeparation10 hCongruence5 hIntegralLift2 hAdaptedExpansion hInt =>
    descend_special_model_approximation hVarChange hCoeffFormula5 hNF hInvariantChange hEigen4
      (special_model_series_approximation hVarChange hDiv hSeparation10 hCongruence5 hIntegralLift2 hAdaptedExpansion hInt)

end ArithmeticResults
