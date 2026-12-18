/- Reading edition
Proves explicit budget inequalities and scaling, nonnegativity and parameter bounds for
torus conjugate quantities, combining them to bound such a quantity by a level term times
a norm height.
Warning: the `torus_conjugate` names concern the indicator weight, its scaling,
nonnegativity and an additive bound. No torus conjugate appears. `hJPos` says
0 < J. It binds no index. Those plain archive names stay unchanged.
-/

import P.ExplicitBounds.A.ArithmeticEncodingAndHeightEstimates
import P.ExplicitBounds.A.ArithmeticRelationPolynomialBounds
import P.Arithmetic.N.NumberFieldVanishingTransferBounds

open scoped BigOperators

noncomputable section

namespace ArithBounds

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField

private theorem level_budget_ineq {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s)
    (hw : 1 ≤ w) (hy : 0 ≤ y) (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y)
    (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) +
      22 * w * y ≤ T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have hL : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have hwy : y ≤ w * y := le_mul_of_one_le_left hy hw
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) +
      22 * w * y ≤ (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by
    nlinarith [mul_le_mul_of_nonneg_right ha (by positivity :
        0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w)),
      mul_le_mul_of_nonneg_right hS (by positivity : 0 ≤ 3 * s + 1),
      mul_le_mul_of_nonneg_left hwy hs, mul_nonneg hs hy, le_mul_of_one_le_right hs hw]
  have hOneLeDMulT : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  nlinarith [mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) hL),
    le_mul_of_one_le_left (by positivity : 0 ≤ 22 * w * y) hOneLeDMulT,
    mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)]

private theorem degree_budget_ineq {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ)
    (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G) (hS0 : 0 ≤ S) (ho : 0 ≤ o)
    (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o) (hN : d * (h - o) ≤ N) :
    d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have hoLeDMulO : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have hEightLeG : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)]
  have hN' : d * h - h / 8 ≤ N := by nlinarith
  have hμ' : μ ≤ 9 / 8 * h := by nlinarith
  have hEightDMulKappaLeG : 8 * (d * κ) ≤ G := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G),
    mul_le_mul_of_nonneg_left hS h0, mul_le_mul_of_nonneg_left hN' (by linarith : 0 ≤ G),
    mul_le_mul_of_nonneg_left hμ' (by positivity : 0 ≤ d * κ),
    mul_le_mul_of_nonneg_left hEightDMulKappaLeG h0, mul_le_mul_of_nonneg_left hEightLeG h0, mul_nonneg h0 hS0]

theorem nullWeightBound_div (d r s l m κ : ℕ) (τ : ArithmeticCore.HeightElimination.AuxVar2 r → ℝ) {J : ℝ} (hJPos : 0 < J)
    (j : ℕ) : ArithmeticCore.HeightElimination.nullWeightBound d r s l m κ (fun x => τ x / J) j = ArithmeticCore.HeightElimination.nullWeightBound d r s l m κ τ j / J := by
  cases j with
  | zero => simp only [ArithmeticCore.HeightElimination.nullWeightBound]; ring
  | succ j => simp only [ArithmeticCore.HeightElimination.nullWeightBound, max_div_div_right hJPos.le]; ring

theorem nullWeightBound_nonneg {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {τ : ArithmeticCore.HeightElimination.AuxVar2 r → ℝ}
    (hτ : ∀ x, 0 ≤ τ x) (j : ℕ) : 0 ≤ ArithmeticCore.HeightElimination.nullWeightBound d r s l m κ τ j := by
  have := hτ ArithmeticCore.HeightElimination.AuxVar2.prodA
  have := hτ ArithmeticCore.HeightElimination.AuxVar2.prodB
  have := hτ ArithmeticCore.HeightElimination.AuxVar2.unitA
  have := hτ ArithmeticCore.HeightElimination.AuxVar2.unitB
  have := hτ ArithmeticCore.HeightElimination.AuxVar2.c
  have := hτ ArithmeticCore.HeightElimination.AuxVar2.m
  have : 0 ≤ max (τ ArithmeticCore.HeightElimination.AuxVar2.a) (max (τ ArithmeticCore.HeightElimination.AuxVar2.b) (τ ArithmeticCore.HeightElimination.AuxVar2.c)) :=
    (hτ _).trans (le_max_left _ _)
  have : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j <;> simp only [ArithmeticCore.HeightElimination.nullWeightBound] <;> positivity

theorem eight_mul_le_deg_param (d t : ℕ) : 8 * d ≤ ArithmeticCore.HeightElimination.exponentR d t := by
  have : d < 2 ^ d := Nat.lt_two_pow_self
  rw [ArithmeticCore.HeightElimination.exponentR, pow_add]
  nlinarith [Nat.zero_le (t * 2 ^ d)]

theorem two_mul_add_one_le_level_param (s d t : ℕ) :
    2 * s + 1 ≤ ArithmeticCore.HeightElimination.certificateScaleIndex s d t := by
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) (by positivity : 0 < (t + 2) * 2 ^ (d + 2))
  rw [ArithmeticCore.HeightElimination.certificateScaleIndex, mul_assoc]
  omega

variable {F : Type} [Field F] [NumberField F]

theorem nullWeightBound_add_le {s m κ d t : ℕ} {h o : ℝ}
    {z : ArithmeticCore.HeightElimination.AuxVar2 (ArithmeticCore.HeightElimination.exponentR d t) → 𝓞 F} (hd : 1 ≤ d)
    (fd : ArithmeticCore.HeightElimination.FactorizationData d (ArithmeticCore.HeightElimination.exponentR d t) (1 / (t + 2) / 2 ^ (d + 2)) h o z) (ho : 0 ≤ o)
    (hr : ArithmeticCore.HeightElimination.exponentR d t * o ≤ h) (j : ℕ) :
    ArithmeticCore.HeightElimination.nullWeightBound d (ArithmeticCore.HeightElimination.exponentR d t) s (ArithmeticCore.HeightElimination.certificateScaleIndex s d t) m κ (fun x => ArithmeticCore.HeightElimination.logHouse (z x)) j +
        h ≤
      ArithmeticCore.HeightElimination.vanishingOrders d s (ArithmeticCore.HeightElimination.certificateScaleIndex s d t) m κ j *
        ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z (ArithmeticCore.HeightElimination.vanishingVariable (ArithmeticCore.HeightElimination.exponentR d t) j))) := by
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  cases j with
  | zero =>
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (t + 2) * 2 ^ (d + 2) := ⟨_, rfl⟩
    have hw1 : 1 ≤ w := hw ▸ one_le_mul_of_one_le_of_one_le
      (by linarith [t.cast_nonneg (α := ℝ)]) (one_le_pow₀ one_le_two)
    have hDegParamEq : (ArithmeticCore.HeightElimination.exponentR d t : ℝ) = 22 * w := by rw [hw, ArithmeticCore.HeightElimination.exponentR]; push_cast; ring
    have el : (ArithmeticCore.HeightElimination.certificateScaleIndex s d t : ℝ) = 40 * (s + 1) * w := by
      rw [hw, ArithmeticCore.HeightElimination.certificateScaleIndex]; push_cast; ring
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = h / (22 * w) := ⟨_, rfl⟩
    have hoLeY : o ≤ y := by rwa [hy, le_div_iff₀ (by positivity), mul_comm, ← hDegParamEq]
    have hy0 : 0 ≤ y := ho.trans hoLeY
    have hwy : y ≤ w * y := le_mul_of_one_le_left hy0 hw1
    have hhEqProduct : h = 22 * w * y := by rw [hy]; field_simp
    have h1 := fd.logHouse_le_height_add_error ArithmeticCore.HeightElimination.AuxVar2.prodA (by simp)
    have h2 := fd.logHouse_le_height_add_error ArithmeticCore.HeightElimination.AuxVar2.prodB (by simp)
    obtain ⟨h3, h4⟩ := fd.unit
    have h5 := fd.lo
    rw [hDegParamEq, ← hy] at h3 h4
    have hhMulDiffEq : h * (1 / (t + 2) / 2 ^ (d + 2) - 6 / (22 * w)) = 16 * y := by
      rw [hy, hw]; field_simp; ring
    rw [hDegParamEq, hhMulDiffEq] at h5
    have hT : (1 : ℝ) ≤ ArithmeticCore.HeightElimination.baseMultiplicity m :=
      Nat.one_le_cast.2 (Nat.succ_le_of_lt (by unfold ArithmeticCore.HeightElimination.baseMultiplicity; positivity))
    have := level_budget_ineq (S := ArithmeticCore.HeightElimination.logHouse (z .prodA) + ArithmeticCore.HeightElimination.logHouse (z .prodB))
      (a := ArithmeticCore.HeightElimination.logHouse (z .unitA) + ArithmeticCore.HeightElimination.logHouse (z .unitB))
      (N := ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z .excessFactorVar))) hd' hT (Nat.cast_nonneg s) hw1 hy0
      (by linarith) (by linarith)
      ((mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans h5)
    have hCastProductEq : ((ArithmeticCore.HeightElimination.baseMultiplicity m * (ArithmeticCore.HeightElimination.certificateScaleIndex s d t - (2 * s + 1)) : ℕ) : ℝ) =
        ArithmeticCore.HeightElimination.baseMultiplicity m * (40 * (s + 1) * w - (2 * s + 1)) := by
      rw [Nat.cast_mul, Nat.cast_sub (two_mul_add_one_le_level_param s d t), el]
      push_cast
      ring
    dsimp only [ArithmeticCore.HeightElimination.nullWeightBound, ArithmeticCore.HeightElimination.vanishingOrders, ArithmeticCore.HeightElimination.vanishingVariable]
    rw [hCastProductEq, hDegParamEq, el]
    linarith
  | succ j =>
    have h1 := fd.logHouse_le_height_add_error ArithmeticCore.HeightElimination.AuxVar2.a (by simp)
    have h2 := fd.logHouse_le_height_add_error ArithmeticCore.HeightElimination.AuxVar2.b (by simp)
    have h3 := fd.logHouse_le_height_add_error ArithmeticCore.HeightElimination.AuxVar2.c (by simp)
    have h4 : (8 * d : ℝ) ≤ ArithmeticCore.HeightElimination.exponentR d t := by exact_mod_cast eight_mul_le_deg_param d t
    dsimp only [ArithmeticCore.HeightElimination.nullWeightBound, ArithmeticCore.HeightElimination.vanishingOrders, ArithmeticCore.HeightElimination.vanishingVariable]
    rw [Finset.sum_range_succ]
    exact degree_budget_ineq hd' κ.cast_nonneg (by exact_mod_cast degreeStepFactor_succ_lower_bound hd κ j)
      (by exact_mod_cast scaled_sum_le_next_degreeStepFactor hd κ j) (by positivity) ho
      ((mul_le_mul_of_nonneg_right h4 ho).trans hr) (max_le h1 (max_le h2 h3)) h3
      fd.small fd.nc

end ArithBounds
