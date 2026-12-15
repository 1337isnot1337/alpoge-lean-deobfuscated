/- Reading edition
Shows that points with large imaginary part admitting a bounded-determinant isogeny
relation force a rational value of a nonconstant q-function, and uses this to bound their
number by a constant.
-/

import Mathlib
import P.AdditionalResults.I.IsogenyMatrixEntryBounds
import P.AdditionalResults.U.UniformTaylorDominanceByCompactness
import P.AdditionalResults.D.DominatedZeroCounting

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.H.Diophantine2

open Metric

noncomputable section

def normalizedPhiDifference {n : ℕ} (P : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n) (i k : Fin n) (q : ℂ) : ℂ :=
  P.φ k q - (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q

def highIsogenySet {n : ℕ} (P : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n) (i k : Fin n) (C X : ℝ) : Set ℂ :=
  {u | u ∈ ModularUnlikelyIntersections.R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
    ModularUnlikelyIntersections.IsPosDetMobiusImage g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → nonScalar g)}

theorem sq_mul_im_le_det (c x1 d hYPos7 y2 N : ℝ) (hy1 : 0 < hYPos7) (hy2 : 0 ≤ y2)
    (key : y2 * ((c * x1 + d) ^ 2 + (c * hYPos7) ^ 2) = N * hYPos7) : c ^ 2 * hYPos7 * y2 ≤ N := by
  have : y2 * (c * hYPos7) ^ 2 ≤ y2 * ((c * x1 + d) ^ 2 + (c * hYPos7) ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hy2
  have h : hYPos7 * (c ^ 2 * hYPos7 * y2) ≤ hYPos7 * N := by
    calc hYPos7 * (c ^ 2 * hYPos7 * y2) = y2 * (c * hYPos7) ^ 2 := by ring
      _ ≤ y2 * ((c * x1 + d) ^ 2 + (c * hYPos7) ^ 2) := this
      _ = hYPos7 * N := by rw [key]; ring
  exact le_of_mul_le_mul_left h hy1

theorem high_point_ratio_eq {n : ℕ} (P : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n) (i k : Fin n) (u : ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℤ) (X C0 : ℝ) (hOneLe2 : 1 ≤ P.hyPos * C0) (hConstBound9 : 2 * |P.B| ≤ C0)
    (hX : 1 ≤ X) (hu : u ∈ ModularUnlikelyIntersections.R) (hIm : C0 * X < u.im)
    (hrel : ModularUnlikelyIntersections.IsPosDetMobiusImage g (P.β u i) (P.β u k)) (hDetLe3 : (g.det : ℝ) ≤ X)
    (hpos : 0 < P.e i ∨ 0 < P.e k) (hns : i = k → nonScalar g) :
    0 < P.e i ∧ 0 < P.e k ∧ i ≠ k ∧ g 1 1 ≠ 0 ∧ |(g 1 1 : ℝ)| ≤ X ∧
      normalizedPhiDifference P i k (ModularUnlikelyIntersections.expTwoPiI u) = (((g 0 1 : ℝ) / (g 1 1 : ℝ) : ℝ) : ℂ) := by
  obtain ⟨hReCases, hRel⟩ := mobius_relation_components hrel
  obtain ⟨hx1, hy1⟩ := beta_re_bound_im_lower P hu i
  obtain ⟨hx2, hy2⟩ := beta_re_bound_im_lower P hu k
  have hy0 := P.hBoundPos
  have huImGeOne : 1 ≤ u.im := hu.2.2
  have hUImPos : 0 < u.im := by linarith
  have hExpImNonneg : (0 : ℝ) ≤ (P.e i : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) hUImPos.le
  have hEkImNonneg : (0 : ℝ) ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) hUImPos.le
  have hBetaIPos : 0 < (P.β u i).im := by linarith
  have hBetaKPos : 0 < (P.β u k).im := by linarith
  have hdet' : (g.det : ℝ) = (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  have hN : (0 : ℝ) < g.det := by exact_mod_cast hrel.1
  have key := imaginary_part_mul_denom_sq _ _ _ _ _ _ _ _ hReCases hRel
  rw [← hdet'] at key
  have hXPos9 : 0 < X := by linarith
  have hCX : X ≤ P.hyPos * C0 * X := le_mul_of_one_le_left hXPos9.le hOneLe2
  have hc : g 1 0 = 0 := by
    by_contra hc
    have hc1 : 1 ≤ |(g 1 0 : ℝ)| := (int_cast_zero_or_one_le_abs _).resolve_left (by exact_mod_cast hc)
    have hG10SqGe : 1 ≤ (g 1 0 : ℝ) ^ 2 := by
      have := one_le_pow₀ (n := 2) hc1
      rwa [sq_abs] at this
    have hKey := sq_mul_im_le_det _ _ _ _ _ _ hBetaIPos hBetaKPos.le key
    have h1 : (P.β u i).im * (P.β u k).im ≤ (g 1 0 : ℝ) ^ 2 * (P.β u i).im * (P.β u k).im := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hG10SqGe
    have h3 : X < (P.β u i).im * (P.β u k).im := by
      rcases hpos with he | he
      · have he1 : (1 : ℝ) ≤ P.e i := by exact_mod_cast he
        have h4 : u.im ≤ (P.β u i).im := by nlinarith
        have h5 : (P.β u i).im * P.hyPos ≤ (P.β u i).im * (P.β u k).im :=
          mul_le_mul_of_nonneg_left (by linarith) hBetaIPos.le
        have hImLt : C0 * X * P.hyPos < (P.β u i).im * P.hyPos :=
          mul_lt_mul_of_pos_right (by linarith) hy0
        nlinarith
      · have he1 : (1 : ℝ) ≤ P.e k := by exact_mod_cast he
        have h4 : u.im ≤ (P.β u k).im := by nlinarith
        have h5 : P.hyPos * (P.β u k).im ≤ (P.β u i).im * (P.β u k).im :=
          mul_le_mul_of_nonneg_right (by linarith) hBetaKPos.le
        have hImLt : P.hyPos * (C0 * X) < P.hyPos * (P.β u k).im :=
          mul_lt_mul_of_pos_left (by linarith) hy0
        nlinarith
    linarith
  have hcR : (g 1 0 : ℝ) = 0 := by exact_mod_cast hc
  rw [hcR] at hReCases hRel hdet'
  simp only [zero_mul, zero_add, mul_zero, sub_zero, add_zero] at hReCases hRel hdet'
  have hDiagPos : (0 : ℝ) < (g 0 0 : ℝ) * g 1 1 := by rw [← hdet']; exact hN
  have ha0 : g 0 0 ≠ 0 := by
    intro h; rw [show (g 0 0 : ℝ) = 0 by exact_mod_cast h] at hDiagPos; simp at hDiagPos
  have hDenomNe10 : g 1 1 ≠ 0 := by
    intro h; rw [show (g 1 1 : ℝ) = 0 by exact_mod_cast h] at hDiagPos; simp at hDiagPos
  have hG00AbsGe : 1 ≤ |(g 0 0 : ℝ)| := (int_cast_zero_or_one_le_abs _).resolve_left (by exact_mod_cast ha0)
  have hG11AbsGe : 1 ≤ |(g 1 1 : ℝ)| := (int_cast_zero_or_one_le_abs _).resolve_left (by exact_mod_cast hDenomNe10)
  have hDiagProdLe : |(g 0 0 : ℝ)| * |(g 1 1 : ℝ)| ≤ X := by
    rw [← abs_mul, abs_of_pos hDiagPos, ← hdet']; exact hDetLe3
  have hG00AbsLe : |(g 0 0 : ℝ)| ≤ X :=
    (le_mul_of_one_le_right (abs_nonneg _) hG11AbsGe).trans hDiagProdLe
  have hDAbsLe2 : |(g 1 1 : ℝ)| ≤ X :=
    (le_mul_of_one_le_left (abs_nonneg _) hG00AbsGe).trans hDiagProdLe
  have hm : g 0 0 * (P.e i : ℤ) = g 1 1 * (P.e k : ℤ) := by
    by_contra hm
    have hm0 : g 0 0 * (P.e i : ℤ) - g 1 1 * (P.e k : ℤ) ≠ 0 := sub_ne_zero.2 hm
    have hm1 := (int_cast_zero_or_one_le_abs (g 0 0 * (P.e i : ℤ) - g 1 1 * (P.e k : ℤ))).resolve_left
      (by exact_mod_cast hm0)
    push_cast at hm1
    rw [beta_im_eq, beta_im_eq] at hRel
    have hsi : |(P.φ i (ModularUnlikelyIntersections.expTwoPiI u)).im| ≤ |P.B| :=
      (Complex.abs_im_le_norm _).trans (norm_phi_le P hUImPos i)
    have hsk : |(P.φ k (ModularUnlikelyIntersections.expTwoPiI u)).im| ≤ |P.B| :=
      (Complex.abs_im_le_norm _).trans (norm_phi_le P hUImPos k)
    have hImEq : ((g 0 0 : ℝ) * P.e i - g 1 1 * P.e k) * u.im =
        (g 1 1 : ℝ) * (P.φ k (ModularUnlikelyIntersections.expTwoPiI u)).im - g 0 0 * (P.φ i (ModularUnlikelyIntersections.expTwoPiI u)).im := by
      linear_combination hRel
    have hB : |(g 1 1 : ℝ) * (P.φ k (ModularUnlikelyIntersections.expTwoPiI u)).im - g 0 0 * (P.φ i (ModularUnlikelyIntersections.expTwoPiI u)).im| ≤
        2 * |P.B| * X := by
      calc _ ≤ |(g 1 1 : ℝ) * (P.φ k (ModularUnlikelyIntersections.expTwoPiI u)).im| + |(g 0 0 : ℝ) * (P.φ i (ModularUnlikelyIntersections.expTwoPiI u)).im| :=
            abs_sub _ _
        _ = |(g 1 1 : ℝ)| * |(P.φ k (ModularUnlikelyIntersections.expTwoPiI u)).im| + |(g 0 0 : ℝ)| * |(P.φ i (ModularUnlikelyIntersections.expTwoPiI u)).im| := by
            rw [abs_mul, abs_mul]
        _ ≤ X * |P.B| + X * |P.B| := by
            apply add_le_add
            · exact mul_le_mul hDAbsLe2 hsk (abs_nonneg _) hXPos9.le
            · exact mul_le_mul hG00AbsLe hsi (abs_nonneg _) hXPos9.le
        _ = 2 * |P.B| * X := by ring
    have h7 : u.im ≤ |((g 0 0 : ℝ) * P.e i - g 1 1 * P.e k) * u.im| := by
      rw [abs_mul, abs_of_pos hUImPos]
      exact le_mul_of_one_le_left hUImPos.le hm1
    rw [hImEq] at h7
    have hScaledLe16 : 2 * |P.B| * X ≤ C0 * X := mul_le_mul_of_nonneg_right hConstBound9 hXPos9.le
    linarith
  have hEkPos : 0 < P.e k := by
    by_contra h
    have h0 : P.e k = 0 := by omega
    rw [h0] at hm
    simp only [Nat.cast_zero, mul_zero, mul_eq_zero, Nat.cast_eq_zero] at hm
    rcases hm with h1 | h1
    · exact ha0 h1
    · rcases hpos with h2 | h2 <;> omega
  have hEPos10 : 0 < P.e i := by
    by_contra h
    have h0 : P.e i = 0 := by omega
    rw [h0] at hm
    simp only [Nat.cast_zero, mul_zero, zero_eq_mul, Nat.cast_eq_zero] at hm
    rcases hm with h1 | h1
    · exact hDenomNe10 h1
    · omega
  have hik : i ≠ k := by
    intro hik
    subst hik
    have hDiagEq : g 0 0 = g 1 1 := by
      have hpe : (P.e i : ℤ) ≠ 0 := by exact_mod_cast hEPos10.ne'
      exact mul_right_cancel₀ hpe hm
    have hDiagEqReal : (g 0 0 : ℝ) = g 1 1 := by exact_mod_cast hDiagEq
    have hb : (g 0 1 : ℝ) = 0 := by rw [hDiagEqReal] at hReCases; linarith
    have hb' : g 0 1 = 0 := by exact_mod_cast hb
    apply hns rfl
    refine ⟨g 0 0, ?_⟩
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply] <;> simp [hc, hb', hDiagEq]
  refine ⟨hEPos10, hEkPos, hik, hDenomNe10, hDAbsLe2, ?_⟩
  have h2 := hrel.2
  have hG10Zero : (g 1 0 : ℂ) = 0 := by exact_mod_cast hc
  rw [hG10Zero, zero_mul, zero_add] at h2
  simp only [ModularUnlikelyIntersections.UpperHalfPlaneParametrization.β] at h2
  have hDiagMulEq : (g 0 0 : ℂ) * (P.e i : ℂ) = (g 1 1 : ℂ) * (P.e k : ℂ) := by exact_mod_cast hm
  have hExponentNeZero : (P.e i : ℂ) ≠ 0 := by exact_mod_cast hEPos10.ne'
  have hG11NeZero : (g 1 1 : ℂ) ≠ 0 := by exact_mod_cast hDenomNe10
  have hr : (P.e k : ℂ) / (P.e i : ℂ) * (g 1 1 : ℂ) = (g 0 0 : ℂ) := by
    rw [div_mul_eq_mul_div, div_eq_iff hExponentNeZero]
    linear_combination (-1 : ℂ) * hDiagMulEq
  unfold normalizedPhiDifference
  push_cast
  rw [eq_div_iff hG11NeZero]
  linear_combination (-1 : ℂ) * h2 + u * hDiagMulEq - P.φ i (ModularUnlikelyIntersections.expTwoPiI u) * hr


theorem eq_of_qParam_eq {u u' : ℂ} (hu : u ∈ ModularUnlikelyIntersections.R) (hu' : u' ∈ ModularUnlikelyIntersections.R) (h : ModularUnlikelyIntersections.expTwoPiI u = ModularUnlikelyIntersections.expTwoPiI u')
    (hReCases : (u.re = 1 ∧ u'.re = 1) ∨ (u.re ≠ 1 ∧ u'.re ≠ 1)) : u = u' := by
  unfold ModularUnlikelyIntersections.expTwoPiI at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hTwoPiINeZero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm' : u = u' + m := by
    apply mul_left_cancel₀ hTwoPiINeZero
    rw [hm]; ring
  have hReEq : u.re = u'.re + m := by rw [hm']; simp
  obtain ⟨a0, a1, _⟩ := hu
  obtain ⟨numZero, hURePrimeLe, _⟩ := hu'
  have hm0 : m = 0 := by
    rcases hReCases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : (m : ℝ) = 0 := by linarith
      exact_mod_cast this
    · have hReLtOne : u.re < 1 := lt_of_le_of_ne a1 h1
      have h2' : u'.re < 1 := lt_of_le_of_ne hURePrimeLe h2
      have hlt : (m : ℝ) < 1 := by linarith
      have hgt : (-1 : ℝ) < m := by linarith
      have hlt' : m < 1 := by exact_mod_cast hlt
      have hNegOneLtM : -1 < m := by exact_mod_cast hgt
      omega
  rw [hm', hm0]; simp

theorem encard_preimage_qParam_le (Z : Set ℂ) : (ModularUnlikelyIntersections.R ∩ ModularUnlikelyIntersections.expTwoPiI ⁻¹' Z).encard ≤ 2 * Z.encard := by
  set T := ModularUnlikelyIntersections.R ∩ ModularUnlikelyIntersections.expTwoPiI ⁻¹' Z
  have hsplit : T = (T ∩ {u | u.re = 1}) ∪ (T ∩ {u | u.re ≠ 1}) := by
    ext u; by_cases h : u.re = 1 <;> simp [h]
  have h1 : (T ∩ {u | u.re = 1}).encard ≤ Z.encard := by
    have hinj : Set.InjOn ModularUnlikelyIntersections.expTwoPiI (T ∩ {u | u.re = 1}) := by
      intro u hu u' hu' h
      exact eq_of_qParam_eq hu.1.1 hu'.1.1 h (Or.inl ⟨hu.2, hu'.2⟩)
    rw [← hinj.encard_image]
    apply Set.encard_le_encard
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1.2
  have h2 : (T ∩ {u | u.re ≠ 1}).encard ≤ Z.encard := by
    have hinj : Set.InjOn ModularUnlikelyIntersections.expTwoPiI (T ∩ {u | u.re ≠ 1}) := by
      intro u hu u' hu' h
      exact eq_of_qParam_eq hu.1.1 hu'.1.1 h (Or.inr ⟨hu.2, hu'.2⟩)
    rw [← hinj.encard_image]
    apply Set.encard_le_encard
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1.2
  rw [hsplit, two_mul]
  exact (Set.encard_union_le _ _).trans (add_le_add h1 h2)

theorem div_eq_of_sub_lt_inv_sq (b d numZero d0 : ℤ) (hd : d ≠ 0) (hDenomNe10 : d0 ≠ 0) (X : ℝ) (hDAbsLe2 : |(d : ℝ)| ≤ X)
    (hdZeroSpec : |(d0 : ℝ)| ≤ X) (h : |(b : ℝ) / d - numZero / d0| < 1 / X ^ 2) :
    (b : ℝ) / d = numZero / d0 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hdZeroCastNe : (d0 : ℝ) ≠ 0 := by exact_mod_cast hDenomNe10
  by_contra hNonzero
  have heq : (b : ℝ) / d - numZero / d0 = ((b * d0 - numZero * d : ℤ) : ℝ) / ((d : ℝ) * d0) := by
    push_cast; field_simp
  have hm : b * d0 - numZero * d ≠ 0 := by
    intro hm
    apply hNonzero
    rw [div_eq_div_iff hdR hdZeroCastNe]
    have : ((b * d0 - numZero * d : ℤ) : ℝ) = 0 := by exact_mod_cast hm
    push_cast at this
    linarith
  have hm1 := (int_cast_zero_or_one_le_abs (b * d0 - numZero * d)).resolve_left (by exact_mod_cast hm)
  rw [heq, abs_div, abs_mul] at h
  have hpos : 0 < |(d : ℝ)| * |(d0 : ℝ)| := mul_pos (abs_pos.2 hdR) (abs_pos.2 hdZeroCastNe)
  have hXPos9 : 0 ≤ X := (abs_nonneg _).trans hDAbsLe2
  have hle : |(d : ℝ)| * |(d0 : ℝ)| ≤ X ^ 2 := by
    rw [sq]; exact mul_le_mul hDAbsLe2 hdZeroSpec (abs_nonneg _) hXPos9
  have h3 : 1 / X ^ 2 ≤ 1 / (|(d : ℝ)| * |(d0 : ℝ)|) := one_div_le_one_div_of_le hpos hle
  have h4 : 1 / (|(d : ℝ)| * |(d0 : ℝ)|) ≤ |((b * d0 - numZero * d : ℤ) : ℝ)| / (|(d : ℝ)| * |(d0 : ℝ)|) :=
    div_le_div_of_nonneg_right hm1 hpos.le
  linarith

theorem exp_small_of_high (C X t : ℝ) (hC : 1 ≤ C) (hX : 1 ≤ X) (ht : C * X < t) :
    Real.exp (-2 * Real.pi * t) < 1 / C ∧ 2 * C * X ^ 2 * Real.exp (-2 * Real.pi * t) < 1 := by
  have hE : Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) = 1 := by
    rw [← Real.exp_add, show 2 * Real.pi * t + -2 * Real.pi * t = 0 by ring, Real.exp_zero]
  have hpi := Real.pi_gt_three
  have hCX : C ≤ C * X := le_mul_of_one_le_right (by linarith) hX
  have hTPos : 0 < t := by linarith
  have hep := Real.exp_pos (-2 * Real.pi * t)
  have hq := Real.quadratic_le_exp_of_nonneg (x := 2 * Real.pi * t) (by positivity)
  constructor
  · have h1 : C < Real.exp (2 * Real.pi * t) := by nlinarith
    rw [lt_div_iff₀ (by linarith)]
    calc Real.exp (-2 * Real.pi * t) * C < Real.exp (-2 * Real.pi * t) * Real.exp (2 * Real.pi * t) :=
          mul_lt_mul_of_pos_left h1 hep
      _ = 1 := by rw [mul_comm, hE]
  · have h2 : (C * X) ^ 2 < t ^ 2 := by
      have : 0 ≤ C * X := by positivity
      nlinarith
    have h3 : C * X ^ 2 ≤ (C * X) ^ 2 := by
      have : C * X ^ 2 ≤ C * (C * X ^ 2) := le_mul_of_one_le_left (by positivity) hC
      nlinarith
    have hOneLePiSq : 1 ≤ Real.pi ^ 2 := by nlinarith
    have h4 : 2 * t ^ 2 ≤ (2 * Real.pi * t) ^ 2 / 2 := by
      have : t ^ 2 ≤ Real.pi ^ 2 * t ^ 2 := le_mul_of_one_le_left (sq_nonneg t) hOneLePiSq
      calc 2 * t ^ 2 ≤ 2 * (Real.pi ^ 2 * t ^ 2) := by linarith
        _ = (2 * Real.pi * t) ^ 2 / 2 := by ring
    have h1 : 2 * C * X ^ 2 < Real.exp (2 * Real.pi * t) := by nlinarith
    calc 2 * C * X ^ 2 * Real.exp (-2 * Real.pi * t)
        < Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) := mul_lt_mul_of_pos_right h1 hep
      _ = 1 := hE

theorem ratIndicator_differentiableOn {n : ℕ} (P : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n) (i k : Fin n) :
    DifferentiableOn ℂ (normalizedPhiDifference P i k) (ball 0 1) :=
  (P.diff k).sub ((differentiableOn_const _).mul (P.diff i))

theorem norm_ratIndicator_le {n : ℕ} (P : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n) (i k : Fin n) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ‖normalizedPhiDifference P i k q‖ ≤ |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := by
  have hr0 : (0 : ℝ) ≤ (P.e k : ℝ) / (P.e i : ℝ) := by positivity
  have h1 := (P.bound k q hq).trans (le_abs_self P.B)
  have h2 := (P.bound i q hq).trans (le_abs_self P.B)
  unfold normalizedPhiDifference
  calc ‖P.φ k q - (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q‖
      ≤ ‖P.φ k q‖ + ‖(((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q‖ := norm_sub_le _ _
    _ = ‖P.φ k q‖ + (P.e k : ℝ) / (P.e i : ℝ) * ‖P.φ i q‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    _ ≤ |P.B| + (P.e k : ℝ) / (P.e i : ℝ) * |P.B| := by
        apply add_le_add h1
        exact mul_le_mul_of_nonneg_left h2 hr0
    _ = |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := by ring

theorem ratIndicator_lipschitz {n : ℕ} (P : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n) (i k : Fin n) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ‖normalizedPhiDifference P i k q - normalizedPhiDifference P i k 0‖ ≤ 2 * (|P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ))) * ‖q‖ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hmaps : Set.MapsTo (normalizedPhiDifference P i k) (ball 0 1)
      (closedBall (normalizedPhiDifference P i k 0) (2 * (|P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ))))) := by
    intro z hz
    rw [mem_closedBall]
    calc dist (normalizedPhiDifference P i k z) (normalizedPhiDifference P i k 0) ≤ ‖normalizedPhiDifference P i k z‖ + ‖normalizedPhiDifference P i k 0‖ := dist_le_norm_add_norm _ _
      _ ≤ _ := by linarith [norm_ratIndicator_le P i k z hz, norm_ratIndicator_le P i k 0 h0]
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (ratIndicator_differentiableOn P i k) hmaps hq
  rw [dist_eq_norm, dist_zero_right, div_one] at this
  exact this

theorem ratIndicator_nonconstant {n : ℕ} (P : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n) (S₀ : Finset (Fin n)) (i k : Fin n)
    (hind : ModularUnlikelyIntersections.Indep P S₀) (hi : i ∈ S₀) (hk : k ∈ S₀) (hik : i ≠ k) (hEPos10 : 0 < P.e i)
    (v0 : ℂ) : ∃ q ∈ ball (0 : ℂ) 1, normalizedPhiDifference P i k q ≠ v0 := by
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  let r : ℂ := (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ)
  let Q : MvPolynomial S₀ ℂ := MvPolynomial.X ⟨k, hk⟩ - MvPolynomial.C r * MvPolynomial.X ⟨i, hi⟩ -
    MvPolynomial.C v0
  have hExponentNeZero : (P.e i : ℂ) ≠ 0 := by exact_mod_cast hEPos10.ne'
  have hr : r * (P.e i : ℂ) = (P.e k : ℂ) := by
    simp only [r]; push_cast; field_simp
  have hQ : Q = 0 := by
    apply hind
    intro u hu
    have hq := hcon (ModularUnlikelyIntersections.expTwoPiI u) (exp_two_pi_i_mem_unit_ball hu)
    simp only [Q, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, ModularUnlikelyIntersections.UpperHalfPlaneParametrization.β]
    unfold normalizedPhiDifference at hq
    linear_combination hq - u * hr
  have hEvalQ := congrArg (MvPolynomial.eval (fun s : S₀ => if (s : Fin n) = k then v0 + 1 else 0)) hQ
  simp [Q, hik] at hEvalQ

end


open ModularUnlikelyIntersections.A in
theorem high_points_finite {n : ℕ} (P : ModularUnlikelyIntersections.UpperHalfPlaneParametrization n) (S₀ : Finset (Fin n)) (i k : Fin n)
    (hind : ModularUnlikelyIntersections.Indep P S₀) (hi : i ∈ S₀ ∨ P.e i = 0) (hk : k ∈ S₀ ∨ P.e k = 0)
    (hpos : 0 < P.e i ∨ 0 < P.e k) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → (highIsogenySet P i k C X).Finite ∧ ((highIsogenySet P i k C X).ncard : ℝ) ≤ C := by
  have hy0 := P.hBoundPos
  have hB0 := abs_nonneg P.B
  have hInvPos : 0 < 1 / P.hyPos := one_div_pos.2 hy0
  by_cases hCombine10 : 0 < P.e i ∧ 0 < P.e k ∧ i ≠ k
  swap
  · refine ⟨1 / P.hyPos + 2 * |P.B|, fun X hX => ?_⟩
    have hOneLe2 : 1 ≤ P.hyPos * (1 / P.hyPos + 2 * |P.B|) := by
      rw [mul_add, mul_one_div_cancel hy0.ne']
      have := mul_nonneg hy0.le (by positivity : (0 : ℝ) ≤ 2 * |P.B|)
      linarith
    have hempty : highIsogenySet P i k (1 / P.hyPos + 2 * |P.B|) X = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro u ⟨hu, hIm, g, hrel, hDetLe3, hns⟩
      obtain ⟨h1, h2, h3, -⟩ :=
        high_point_ratio_eq P i k u g X _ hOneLe2 (by linarith) hX hu hIm hrel hDetLe3 hpos hns
      exact hCombine10 ⟨h1, h2, h3⟩
    rw [hempty, Set.ncard_empty]
    refine ⟨Set.finite_empty, ?_⟩
    push_cast
    positivity
  obtain ⟨hEPos10, hEkPos, hik⟩ := hCombine10
  have hiS : i ∈ S₀ := hi.resolve_right hEPos10.ne'
  have hKMem : k ∈ S₀ := hk.resolve_right hEkPos.ne'
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := ⟨_, rfl⟩
  have hMNonneg : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨μ, κ, hA⟩ := uniform_bound_on_compact 2 ![fun _ => (1 : ℂ), normalizedPhiDifference P i k] (ball 0 1) {0} (1 / 4)
    isOpen_ball ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩)
    (by
      intro j
      fin_cases j
      · exact differentiableOn_const _
      · exact ratIndicator_differentiableOn P i k)
    isCompact_singleton (by norm_num) (by norm_num)
    (by
      intro ζ hζ
      rw [Set.mem_singleton_iff.1 hζ]
      exact ball_subset_ball (by norm_num))
  have hsum : ∀ v0 q : ℂ,
      ∑ j, (![-v0, 1] : Fin 2 → ℂ) j * (![fun _ => (1 : ℂ), normalizedPhiDifference P i k] : Fin 2 → ℂ → ℂ) j q =
        normalizedPhiDifference P i k q - v0 := by
    intro v0 q
    simp [Fin.sum_univ_two]
    ring
  have hShiftBound : ∀ v0 : ℂ, IsTaylorDominated μ κ (1 / 4)
      (fun q => ∑ j, (![-v0, 1] : Fin 2 → ℂ) j *
        (![fun _ => (1 : ℂ), normalizedPhiDifference P i k] : Fin 2 → ℂ → ℂ) j q) 0 := by
    intro v0
    obtain ⟨q, hq, hNonzero⟩ := ratIndicator_nonconstant P S₀ i k hind hiS hKMem hik hEPos10 v0
    exact hA _ ⟨q, hq, by rw [hsum]; exact sub_ne_zero.2 hNonzero⟩ 0 (Set.mem_singleton 0)
  have hκ : 1 ≤ κ := (hShiftBound 0).1
  have hθ : 0 < doubleLowerThreshold μ κ := by
    unfold doubleLowerThreshold
    have : 0 < κ := by linarith
    positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = 1 / P.hyPos + 2 * |P.B| + (2 * M + 1) + 4 / doubleLowerThreshold μ κ + 2 * (μ : ℝ) := ⟨_, rfl⟩
  have hThresholdQuotPos : 0 < 4 / doubleLowerThreshold μ κ := by positivity
  have hμ0 : (0 : ℝ) ≤ 2 * (μ : ℝ) := by positivity
  have hOneLeC : 1 ≤ C := by rw [hC]; linarith
  have hOneLe2 : 1 ≤ P.hyPos * C := by
    have : P.hyPos * C = 1 + P.hyPos * (2 * |P.B| + (2 * M + 1) + 4 / doubleLowerThreshold μ κ + 2 * (μ : ℝ)) := by
      rw [hC]; field_simp; ring
    rw [this]
    have := mul_nonneg hy0.le (by positivity : (0 : ℝ) ≤ 2 * |P.B| + (2 * M + 1) +
      4 / doubleLowerThreshold μ κ + 2 * (μ : ℝ))
    linarith
  have hConstBound9 : 2 * |P.B| ≤ C := by rw [hC]; linarith
  have hTwoMLeC : 2 * M ≤ C := by rw [hC]; linarith
  have hFourDivLeC : 4 / doubleLowerThreshold μ κ ≤ C := by rw [hC]; linarith
  have hTwoMuLeC : 2 * (μ : ℝ) ≤ C := by rw [hC]; linarith
  refine ⟨C, fun X hX => ?_⟩
  have hXPos9 : 0 < X := by linarith
  have hRationalApprox : ∀ u ∈ highIsogenySet P i k C X, ∃ b d : ℤ, d ≠ 0 ∧ |(d : ℝ)| ≤ X ∧
      normalizedPhiDifference P i k (ModularUnlikelyIntersections.expTwoPiI u) = (((b : ℝ) / (d : ℝ) : ℝ) : ℂ) ∧
        ‖ModularUnlikelyIntersections.expTwoPiI u‖ < doubleLowerThreshold μ κ * (1 / 4) ∧
          ‖normalizedPhiDifference P i k (ModularUnlikelyIntersections.expTwoPiI u) - normalizedPhiDifference P i k 0‖ < 1 / (2 * X ^ 2) := by
    rintro u ⟨hu, hIm, g, hrel, hDetLe3, hns⟩
    obtain ⟨-, -, -, hDenomNe10, hDAbsLe2, hχ⟩ := high_point_ratio_eq P i k u g X C hOneLe2 hConstBound9 hX hu hIm hrel hDetLe3 hpos hns
    obtain ⟨he1, hExpBound⟩ := exp_small_of_high C X u.im hOneLeC hX hIm
    have hnorm : ‖ModularUnlikelyIntersections.expTwoPiI u‖ = Real.exp (-2 * Real.pi * u.im) := ModularUnlikelyIntersections.norm_expTwoPiI2 u
    refine ⟨g 0 1, g 1 1, hDenomNe10, hDAbsLe2, hχ, ?_, ?_⟩
    · rw [hnorm]
      have h5 : 1 / C ≤ doubleLowerThreshold μ κ * (1 / 4) := by
        rw [one_div_le (by linarith) (by positivity)]
        calc 1 / (doubleLowerThreshold μ κ * (1 / 4)) = 4 / doubleLowerThreshold μ κ := by field_simp
          _ ≤ C := hFourDivLeC
      linarith
    · have hEval33 := ratIndicator_lipschitz P i k (ModularUnlikelyIntersections.expTwoPiI u) (exp_two_pi_i_mem_unit_ball (by linarith [hu.2.2]))
      rw [← hM, hnorm] at hEval33
      have hep := Real.exp_pos (-2 * Real.pi * u.im)
      have hImLt : 2 * M * Real.exp (-2 * Real.pi * u.im) * (2 * X ^ 2) < 1 := by
        have : 2 * M * Real.exp (-2 * Real.pi * u.im) * (2 * X ^ 2) ≤
            2 * C * X ^ 2 * Real.exp (-2 * Real.pi * u.im) := by
          have h7 : 0 ≤ Real.exp (-2 * Real.pi * u.im) * (X ^ 2) := by positivity
          nlinarith
        linarith
      have hScaledLe16 : 2 * M * Real.exp (-2 * Real.pi * u.im) < 1 / (2 * X ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]; exact hImLt
      linarith
  by_cases hNonzero : (highIsogenySet P i k C X).Nonempty
  · obtain ⟨u0, hu0⟩ := hNonzero
    obtain ⟨numZero, d0, hD0NeZero, hdZeroSpec, hChi0, -, hApprox0⟩ := hRationalApprox u0 hu0
    have hEst := zero_count_bound μ κ (1 / 4) _ 0 (by norm_num) (hShiftBound (normalizedPhiDifference P i k (ModularUnlikelyIntersections.expTwoPiI u0)))
    have hsub : highIsogenySet P i k C X ⊆ ModularUnlikelyIntersections.R ∩ ModularUnlikelyIntersections.expTwoPiI ⁻¹'
        {z | z ∈ ball (0 : ℂ) (doubleLowerThreshold μ κ * (1 / 4)) ∧
          (fun q => ∑ j, (![-(normalizedPhiDifference P i k (ModularUnlikelyIntersections.expTwoPiI u0)), 1] : Fin 2 → ℂ) j *
            (![fun _ => (1 : ℂ), normalizedPhiDifference P i k] : Fin 2 → ℂ → ℂ) j q) z = 0} := by
      intro u hu
      obtain ⟨b, d, hDenomNe10, hDAbsLe2, hχ, hApproxU, hEval33⟩ := hRationalApprox u hu
      refine ⟨hu.1, mem_ball_zero_iff.2 hApproxU, ?_⟩
      show ∑ j, _ = 0
      rw [hsum, sub_eq_zero]
      have hDiffLt : |(b : ℝ) / d - numZero / d0| < 1 / X ^ 2 := by
        have hCastEq : ((((b : ℝ) / d - numZero / d0 : ℝ)) : ℂ) =
            normalizedPhiDifference P i k (ModularUnlikelyIntersections.expTwoPiI u) - normalizedPhiDifference P i k (ModularUnlikelyIntersections.expTwoPiI u0) := by
          rw [hχ, hChi0]; push_cast; ring
        have hNormDiffLe : ‖normalizedPhiDifference P i k (ModularUnlikelyIntersections.expTwoPiI u) - normalizedPhiDifference P i k (ModularUnlikelyIntersections.expTwoPiI u0)‖ ≤
            ‖normalizedPhiDifference P i k (ModularUnlikelyIntersections.expTwoPiI u) - normalizedPhiDifference P i k 0‖ + ‖normalizedPhiDifference P i k (ModularUnlikelyIntersections.expTwoPiI u0) - normalizedPhiDifference P i k 0‖ := by
          have := norm_sub_le (normalizedPhiDifference P i k (ModularUnlikelyIntersections.expTwoPiI u) - normalizedPhiDifference P i k 0)
            (normalizedPhiDifference P i k (ModularUnlikelyIntersections.expTwoPiI u0) - normalizedPhiDifference P i k 0)
          rwa [sub_sub_sub_cancel_right] at this
        have hHalfSum : 1 / (2 * X ^ 2) + 1 / (2 * X ^ 2) = 1 / X ^ 2 := by
          field_simp; ring
        rw [← Real.norm_eq_abs, ← Complex.norm_real, hCastEq]
        linarith
      have hFracEq := div_eq_of_sub_lt_inv_sq b d numZero d0 hDenomNe10 hD0NeZero X hDAbsLe2 hdZeroSpec hDiffLt
      rw [hχ, hChi0, hFracEq]
    have hEncardLe : (highIsogenySet P i k C X).encard ≤ ((2 * μ : ℕ) : ℕ∞) := by
      refine (Set.encard_le_encard hsub).trans ((encard_preimage_qParam_le _).trans ?_)
      push_cast
      gcongr
    refine ⟨Set.finite_of_encard_le_coe hEncardLe, ?_⟩
    have hnc : (highIsogenySet P i k C X).ncard ≤ 2 * μ := by
      rw [Set.ncard_def]
      exact ENat.toNat_le_of_le_natCast hEncardLe
    have : ((highIsogenySet P i k C X).ncard : ℝ) ≤ 2 * (μ : ℝ) := by exact_mod_cast hnc
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.1 hNonzero, Set.ncard_empty]
    refine ⟨Set.finite_empty, ?_⟩
    push_cast
    linarith

end ModularUnlikelyIntersections.H.Diophantine2

namespace ModularUnlikelyIntersections.H

theorem high_points_statement_holds : highPointsFinite := by
  intro n P S₀ i k hind hi hk hpos
  exact ModularUnlikelyIntersections.H.Diophantine2.high_points_finite P S₀ i k hind hi hk hpos

end ModularUnlikelyIntersections.H
