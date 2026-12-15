/- Reading edition
Computes invariants and integral local j expansions for two special Weierstrass families
and shows that points with zero x coordinate are killed by two or three.
-/

module
public import P.Consequences.S.SpecialJInvariantTorsionLifts

@[expose] public section

namespace ArithmeticResults

open PowerSeries WeierstrassCurve

variable {K : Type} [Field K]

theorem familyCurve_zero_discr_ne_zero_of_cm [CharZero K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) :
    (specialJFamily j₀ (0 : K)).Δ ≠ 0 := by
  rcases hj with rfl | rfl <;>
    norm_num [specialJFamily, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem jInv_familyCurve_zero [CharZero K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) :
    jInv2 (specialJFamily j₀ (0 : K)) = j₀ := by
  rcases hj with rfl | rfl <;>
    norm_num [jInv2, specialJFamily, WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem special_family_c4_ne_zero_at_1728 [CharZero K] {j₀ : ℤ} (hj : j₀ = 1728) :
    (specialJFamily j₀ (0 : K)).c₄ ≠ 0 := by
  subst hj
  norm_num [specialJFamily, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

theorem special_family_c6_ne_zero_at_zero [CharZero K] {j₀ : ℤ} (hj : j₀ = 0) :
    (specialJFamily j₀ (0 : K)).c₆ ≠ 0 := by
  subst hj
  norm_num [specialJFamily, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]

theorem special_family_root_of_unity_scaling {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) (ζ : Kˣ)
    (h4 : j₀ = 1728 → (ζ : K) ^ 4 = 1) (hSixthRootOfJZero : j₀ = 0 → (ζ : K) ^ 6 = 1) :
    ({ u := ζ, r := 0, s := 0, t := 0 } : VariableChange K) • specialJFamily j₀ (0 : K) =
      specialJFamily j₀ 0 := by
  rcases hj with rfl | rfl
  · rw [variableChange_def]
    simp only [specialJFamily]
    norm_num [hSixthRootOfJZero rfl]
  · rw [variableChange_def]
    simp only [specialJFamily]
    norm_num [h4 rfl]

private noncomputable def geometricPowerSeries (k : ℕ) : K⟦X⟧ := mk fun n => if k ∣ n then 1 else 0

private theorem geometric_series_mul_one_sub_pow (k : ℕ) (hk : 0 < k) :
    geometricPowerSeries (K := K) k * (1 - X ^ k) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', geometricPowerSeries, coeff_mk, coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.not_le.mpr hk]
  · have hn' : n ≠ 0 := hn.ne'
    simp only [hn', ↓reduceIte, coeff_mk]
    by_cases hKLeN4 : k ≤ n
    · have hiff : k ∣ n - k ↔ k ∣ n := by
        constructor
        · intro h
          have h' := Nat.dvd_add h (dvd_refl k)
          rwa [Nat.sub_add_cancel hKLeN4] at h'
        · intro h
          exact Nat.dvd_sub h (dvd_refl k)
      simp [hKLeN4, hiff]
    · have hd : ¬ k ∣ n := fun h => hKLeN4 (Nat.le_of_dvd hn h)
      simp [hKLeN4, hd]

theorem jInv_familyCurve_sub_expansion [CharZero K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728) :
    ∃ U : K⟦X⟧, jInv2 (specialJFamily j₀ (HahnSeries.single 1 1 : LaurentSeries K)) - j₀ =
        HahnSeries.ofPowerSeries ℤ K (X ^ (if j₀ = 1728 then 2 else 3) * U) ∧
      constantCoeff U = (if j₀ = 1728 then 1728 else -1728) ∧ ∀ n, ∃ z : ℤ, coeff n U = z := by
  have : CharZero (LaurentSeries K) :=
    charZero_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective
  set t : LaurentSeries K := HahnSeries.single 1 1 with ht
  have hX : HahnSeries.ofPowerSeries ℤ K X = t := HahnSeries.ofPowerSeries_X
  have key : ∀ k : ℕ, 0 < k →
      HahnSeries.ofPowerSeries ℤ K (geometricPowerSeries k) * (1 - t ^ k) = 1 := fun k hk => by
    rw [← hX, ← map_pow, ← map_one (HahnSeries.ofPowerSeries ℤ K), ← map_sub, ← map_mul,
      geometric_series_mul_one_sub_pow k hk, map_one]
  have hcoeff : ∀ (k : ℕ) (c : ℤ) (n : ℕ),
      ∃ z : ℤ, coeff n (PowerSeries.C (c : K) * geometricPowerSeries (K := K) k) = (z : K) :=
    fun k c n => by
    refine ⟨c * (if k ∣ n then 1 else 0), ?_⟩
    rw [PowerSeries.coeff_C_mul, geometricPowerSeries, coeff_mk]
    split_ifs <;> push_cast <;> ring
  rcases hj with rfl | rfl
  · have h0 : (0 : ℤ) ≠ 1728 := by norm_num
    simp only [h0, ↓reduceIte]
    refine ⟨PowerSeries.C ((-1728 : ℤ) : K) * geometricPowerSeries 3, ?_, by simp [geometricPowerSeries],
      hcoeff 3 (-1728)⟩
    have hA1 := key 3 (by norm_num)
    set A := HahnSeries.ofPowerSeries ℤ K (geometricPowerSeries 3)
    have hOneSubPowNeZero : (1 - t ^ 3) ≠ 0 := right_ne_zero_of_mul (hA1.symm ▸ one_ne_zero)
    rw [map_mul, map_mul, map_pow, hX, HahnSeries.ofPowerSeries_C]
    have hΔ : (specialJFamily (0 : ℤ) t).Δ = -1259712 * (1 - t ^ 3) := by
      simp only [specialJFamily, h0, ↓reduceIte]
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have hDiscNeZero : (specialJFamily (0 : ℤ) t).Δ ≠ 0 := by
      rw [hΔ]; exact mul_ne_zero (by norm_num) hOneSubPowNeZero
    have hCFourEq2 : (specialJFamily (0 : ℤ) t).c₄ = 1296 * t := by
      simp only [specialJFamily, h0, ↓reduceIte]
      norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      ring
    have hC : HahnSeries.C (((-1728 : ℤ) : K)) = (-1728 : LaurentSeries K) := by
      push_cast; rw [map_neg, map_ofNat]
    rw [jInv2, hC, sub_eq_iff_eq_add, div_eq_iff hDiscNeZero, hΔ, hCFourEq2]
    push_cast
    linear_combination (-(1259712 * 1728) * t ^ 3) * hA1
  · simp only [↓reduceIte]
    refine ⟨PowerSeries.C ((1728 : ℤ) : K) * geometricPowerSeries 2, ?_, by simp [geometricPowerSeries], hcoeff 2 1728⟩
    have hA1 := key 2 (by norm_num)
    set A := HahnSeries.ofPowerSeries ℤ K (geometricPowerSeries 2)
    have hOneSubPowNeZero : (1 - t ^ 2) ≠ 0 := right_ne_zero_of_mul (hA1.symm ▸ one_ne_zero)
    rw [map_mul, map_mul, map_pow, hX, HahnSeries.ofPowerSeries_C]
    have hΔ : (specialJFamily (1728 : ℤ) t).Δ = 1259712 * (1 - t ^ 2) := by
      simp only [specialJFamily, ↓reduceIte]
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have hDiscNeZero : (specialJFamily (1728 : ℤ) t).Δ ≠ 0 := by
      rw [hΔ]; exact mul_ne_zero (by norm_num) hOneSubPowNeZero
    have hCFourEq2 : (specialJFamily (1728 : ℤ) t).c₄ = 1296 := by
      simp only [specialJFamily, ↓reduceIte]
      norm_num [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    have hC : HahnSeries.C (((1728 : ℤ) : K)) = (1728 : LaurentSeries K) := by
      push_cast; rw [map_ofNat]
    rw [jInv2, hC, sub_eq_iff_eq_add, div_eq_iff hDiscNeZero, hΔ, hCFourEq2]
    push_cast
    linear_combination (-(1259712 * 1728) * t ^ 2) * hA1

open Classical in
theorem special_family_x_zero_torsion [CharZero K] {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728)
    (P : (specialJFamily j₀ (0 : K)).toAffine.Point) (hP : P ≠ 0) (hx : P.xRep 0 = 0) :
    (if j₀ = 1728 then 2 else 3) • P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hP
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
  subst hx
  have heq := h.1
  rw [Affine.equation_iff] at heq
  rcases hj with rfl | rfl
  · have h0 : (0 : ℤ) ≠ 1728 := by norm_num
    simp only [specialJFamily, h0, ↓reduceIte] at heq
    have hy : y ≠ (specialJFamily (0 : ℤ)  (0 : K)).toAffine.negY 0 y := by
      simp only [Affine.negY, specialJFamily, h0, ↓reduceIte]
      intro h'
      have hy0 : y = 0 := by linear_combination h' / 2
      subst hy0
      norm_num at heq
    have h2 : Affine.Point.some 0 y h + Affine.Point.some 0 y h = -Affine.Point.some 0 y h := by
      rw [Affine.Point.add_self_of_Y_ne hy, Affine.Point.neg_some, Affine.Point.some.injEq]
      have hs : (specialJFamily (0 : ℤ) (0 : K)).toAffine.slope 0 0 y y = 0 := by
        rw [Affine.slope_of_Y_ne rfl hy]
        simp [specialJFamily]
      constructor
      · rw [Affine.addX, hs]; simp [specialJFamily]
      · rw [Affine.addY, Affine.negAddY, Affine.addX, hs]
        simp [Affine.negY, specialJFamily]
    simp only [h0, ↓reduceIte]
    rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, two_nsmul, h2, neg_add_cancel]
  · simp only [specialJFamily, ↓reduceIte] at heq
    have hy0 : y = 0 := by
      have hy2 : y ^ 2 = 0 := by linear_combination heq
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hy2
    subst hy0
    simp only [↓reduceIte]
    rw [two_nsmul]
    exact Affine.Point.add_self_of_Y_eq (by simp [Affine.negY, specialJFamily])

end ArithmeticResults
