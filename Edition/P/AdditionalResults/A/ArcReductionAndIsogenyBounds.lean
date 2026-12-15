/- Reading edition
Bounds integer matrices relating fundamental-domain points by ten times the squared
determinant, derives isogeny level bounds, studies conjugated sequence germs, and
assembles these into the arc reduction statement.
-/

import Mathlib
import P.AdditionalResults.U.UltrapowerModularRankReduction
import P.AdditionalResults.C.ComplexFieldAutomorphismTools
import P.AdditionalResults.J.JInvariantAnalyticProperties
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs
import P.AdditionalResults.D.DegreeLevelBoundFromUniformBound
import P.AdditionalResults.U.UniformLevelBoundInstance

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.Z.ArcReductionAssembly

theorem mobius_imag_identity (a b c d x y u v : ℝ) (hReEq10 : a * x + b = c * (u * x - v * y) + d * u)
    (hMapAux4 : a * y = c * (u * y + v * x) + d * v) :
    v * ((c * x + d) ^ 2 + (c * y) ^ 2) = (a * d - b * c) * y := by
  linear_combination (-(c * x + d)) * hMapAux4 + (c * y) * hReEq10

theorem one_le_abs_of_int_ne_zero {c : ℝ} (h : ∃ m : ℤ, c = m) (hc : c ≠ 0) : 1 ≤ |c| := by
  obtain ⟨m, rfl⟩ := h
  have hm : m ≠ 0 := by exact_mod_cast hc
  have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast h1
  simpa [Int.cast_abs] using h2

theorem int_entries_le_ten_det_sq (a b c d x y u v : ℝ) (ha : ∃ m : ℤ, a = m) (hb : ∃ m : ℤ, b = m)
    (hc : ∃ m : ℤ, c = m) (hd : ∃ m : ℤ, d = m) (hN : 0 < a * d - b * c)
    (hx : |x| ≤ 1 / 2) (hu : |u| ≤ 1 / 2) (hy : 4 / 5 ≤ y) (hWitness : 4 / 5 ≤ v)
    (hReEq10 : a * x + b = c * (u * x - v * y) + d * u)
    (hMapAux4 : a * y = c * (u * y + v * x) + d * v) :
    |a| ≤ 10 * (a * d - b * c) ^ 2 ∧ |b| ≤ 10 * (a * d - b * c) ^ 2 ∧
      |c| ≤ 10 * (a * d - b * c) ^ 2 ∧ |d| ≤ 10 * (a * d - b * c) ^ 2 := by
  have hN1 : 1 ≤ a * d - b * c := by
    obtain ⟨intA, rfl⟩ := ha
    obtain ⟨intB, rfl⟩ := hb
    obtain ⟨intC, rfl⟩ := hc
    obtain ⟨intD, rfl⟩ := hd
    have e : (intA : ℝ) * intD - intB * intC = ((intA * intD - intB * intC : ℤ) : ℝ) := by push_cast; ring
    rw [e] at hN ⊢
    have h0 : (0 : ℤ) < intA * intD - intB * intC := by exact_mod_cast hN
    have h1 : (1 : ℤ) ≤ intA * intD - intB * intC := h0
    exact_mod_cast h1
  have hy0 : 0 < y := by linarith
  have hVPos : 0 < v := by linarith
  have K1 := mobius_imag_identity a b c d x y u v hReEq10 hMapAux4
  have K2 := mobius_imag_identity d (-b) (-c) a u v x y (by linear_combination -hReEq10) (by linear_combination -hMapAux4)
  generalize hDetEq8 : a * d - b * c = N at *
  have hNN : N ≤ N ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hN1 hN.le
    rw [mul_one] at h; rw [sq]; exact h
  have ArcReductionFromConstants : y * ((a - c * u) ^ 2 + (c * v) ^ 2) = N * v := by
    have e : d * a - -b * -c = N := by rw [← hDetEq8]; ring
    rw [← e, ← K2]; ring
  by_cases hc0 : c = 0
  · subst hc0
    have hN' : N = a * d := by rw [← hDetEq8]; ring
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hN'; linarith
    have hPowDvdPow : d ≠ 0 := by intro h; rw [h, mul_zero] at hN'; linarith
    have hABound := one_le_abs_of_int_ne_zero ha ha0
    have hasDerivAt_weighted_term := one_le_abs_of_int_ne_zero hd hPowDvdPow
    have hAbsMulEqN : |a| * |d| = N := by rw [← abs_mul, ← hN']; exact abs_of_pos hN
    have haN : |a| ≤ N := by
      have := le_mul_of_one_le_right (abs_nonneg a) hasDerivAt_weighted_term; linarith only [this, hAbsMulEqN]
    have hDLe3 : |d| ≤ N := by
      have := le_mul_of_one_le_left (abs_nonneg d) hABound; linarith only [this, hAbsMulEqN]
    have hb' : b = d * u - a * x := by linarith
    have hbLe4 : |b| ≤ N := by
      rw [hb']
      calc |d * u - a * x| ≤ |d * u| + |a * x| := abs_sub _ _
        _ = |d| * |u| + |a| * |x| := by rw [abs_mul, abs_mul]
        _ ≤ |d| * (1 / 2) + |a| * (1 / 2) := by gcongr
        _ ≤ N := by linarith only [haN, hDLe3]
    refine ⟨by linarith only [haN, hNN, hN1], by linarith only [hbLe4, hNN, hN1], ?_,
      by linarith only [hDLe3, hNN, hN1]⟩
    simp only [abs_zero]; positivity
  · have hc1 := one_le_abs_of_int_ne_zero hc hc0
    have hCSqGeOne : 1 ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact one_le_mul_of_one_le_of_one_le hc1 hc1
    have hcc : |c| ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact le_mul_of_one_le_left (abs_nonneg c) hc1
    have A1 : v * c ^ 2 * y * y ≤ N * y := by
      have e : v * c ^ 2 * y * y = N * y - v * (c * x + d) ^ 2 := by rw [← K1]; ring
      have := mul_nonneg hVPos.le (sq_nonneg (c * x + d))
      linarith only [e, this]
    have A2 : v * c ^ 2 * y ≤ N := le_of_mul_le_mul_right A1 hy0
    have hyv : y * v ≤ N := by
      have h := mul_le_mul_of_nonneg_left hCSqGeOne (mul_pos hy0 hVPos).le
      have e : y * v * c ^ 2 = v * c ^ 2 * y := by ring
      linarith only [h, e, A2]
    have hYVLower : 16 / 25 ≤ y * v := by
      have h := mul_le_mul hy hWitness (by norm_num) hy0.le
      linarith only [h]
    have hCSqBound : c ^ 2 ≤ 2 * N := by
      have h1 := mul_le_mul_of_nonneg_left hYVLower (sq_nonneg c)
      have e : c ^ 2 * (y * v) = v * c ^ 2 * y := by ring
      linarith
    have hNNonneg : 0 ≤ N := by linarith
    have hYLe : y ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left hWitness hy0.le
      linarith
    have hVLe : v ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left hy hVPos.le
      linarith
    have hTwoNSq : (2 * N) ^ 2 = 4 * N ^ 2 := by ring
    have hCxdSqLe : (c * x + d) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : v * (c * x + d) ^ 2 ≤ N * y := by
        have e : v * (c * x + d) ^ 2 = N * y - v * (c * y) ^ 2 := by rw [← K1]; ring
        have := mul_nonneg hVPos.le (sq_nonneg (c * y))
        linarith
      have h1 := mul_le_mul_of_nonneg_right hWitness (sq_nonneg (c * x + d))
      have h2 := mul_le_mul_of_nonneg_left hYLe hNNonneg
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [hTwoNSq]; have := sq_nonneg N; linarith
    have hACuSqLe : (a - c * u) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : y * (a - c * u) ^ 2 ≤ N * v := by
        have e : y * (a - c * u) ^ 2 = N * v - y * (c * v) ^ 2 := by rw [← ArcReductionFromConstants]; ring
        have := mul_nonneg hy0.le (sq_nonneg (c * v))
        linarith
      have h1 := mul_le_mul_of_nonneg_right hy (sq_nonneg (a - c * u))
      have h2 := mul_le_mul_of_nonneg_left hVLe hNNonneg
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [hTwoNSq]; have := sq_nonneg N; linarith
    have hNNonneg9 : 0 ≤ 2 * N := by linarith
    have hAbsCxdLe : |c * x + d| ≤ 2 * N := by
      have := sq_le_sq.mp hCxdSqLe; rwa [abs_of_nonneg hNNonneg9] at this
    have hAbsACuLe : |a - c * u| ≤ 2 * N := by
      have := sq_le_sq.mp hACuSqLe; rwa [abs_of_nonneg hNNonneg9] at this
    have hDLe3 : |d| ≤ 3 * N := by
      have e : d = (c * x + d) - c * x := by ring
      calc |d| = |(c * x + d) - c * x| := by rw [← e]
        _ ≤ |c * x + d| + |c * x| := abs_sub _ _
        _ = |c * x + d| + |c| * |x| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, hCSqBound]
    have haN : |a| ≤ 3 * N := by
      have e : a = (a - c * u) + c * u := by ring
      calc |a| = |(a - c * u) + c * u| := by rw [← e]
        _ ≤ |a - c * u| + |c * u| := abs_add_le _ _
        _ = |a - c * u| + |c| * |u| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, hCSqBound]
    have hbLe4 : |b| ≤ 10 * N ^ 2 := by
      have e : b * c = a * d - N := by rw [← hDetEq8]; ring
      have h1 : |b| ≤ |b| * |c| := le_mul_of_one_le_right (abs_nonneg b) hc1
      have h2 : |b| * |c| = |a * d - N| := by rw [← abs_mul, e]
      have h3 : |a * d - N| ≤ |a| * |d| + N := by
        calc |a * d - N| ≤ |a * d| + |N| := abs_sub _ _
          _ = |a| * |d| + N := by rw [abs_mul, abs_of_pos hN]
      have h4 : |a| * |d| ≤ 3 * N * (3 * N) := by
        apply mul_le_mul haN hDLe3 (abs_nonneg _); linarith only [hN1]
      have hNineNSq : 3 * N * (3 * N) = 9 * N ^ 2 := by ring
      linarith only [h1, h2, h3, h4, hNineNSq, hNN]
    refine ⟨by linarith only [haN, hNN, hN1], hbLe4, by linarith only [hcc, hCSqBound, hNN, hN1],
      by linarith only [hDLe3, hNN, hN1]⟩

theorem fundamental_domain_entry_bound (g : Matrix (Fin 2) (Fin 2) ℝ) (z w : ℂ) (hint : ∀ r s : Fin 2, ∃ m : ℤ, g r s = m)
    (hDetNe21 : 0 < g.det) (hzr : |z.re| ≤ 1 / 2) (hzi : Real.sqrt 3 / 2 ≤ z.im) (hwr : |w.re| ≤ 1 / 2)
    (hwi : Real.sqrt 3 / 2 ≤ w.im)
    (heq : ((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ) = w * (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)))
    (r s : Fin 2) : |g r s| ≤ 10 * g.det ^ 2 := by
  have hSqrtThreeGe : (8 / 5 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (8 / 5 : ℝ) = Real.sqrt ((8 / 5) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hy : 4 / 5 ≤ z.im := by linarith
  have hWitness : 4 / 5 ≤ w.im := by linarith
  have hReEq10 : g 0 0 * z.re + g 0 1 = g 1 0 * (w.re * z.re - w.im * z.im) + g 1 1 * w.re := by
    have := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have hMapAux4 : g 0 0 * z.im = g 1 0 * (w.re * z.im + w.im * z.re) + g 1 1 * w.im := by
    have := congrArg Complex.im heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have hdet' : g.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 := Matrix.det_fin_two g
  rw [hdet'] at hDetNe21 ⊢
  obtain ⟨h1, h2, h3, h4⟩ := int_entries_le_ten_det_sq (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.re z.im w.re w.im
    (hint 0 0) (hint 0 1) (hint 1 0) (hint 1 1) hDetNe21 hzr hwr hy hWitness hReEq10 hMapAux4
  fin_cases r <;> fin_cases s
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem matrix_entry_bound_holds : ModularFiniteness.Z.ValuationMatrixBounds :=
  ⟨10, fun g z w hint hDetNe21 hzr hzi hwr hwi heq r s => fundamental_domain_entry_bound g z w hint hDetNe21 hzr hzi hwr hwi heq r s⟩

end ModularFiniteness.Z.ArcReductionAssembly

namespace ModularFiniteness.Z.ArcReductionAssembly

open Filter

theorem eventually_const_of_finite {β : Type} [Finite β] (P : ℕ → β → Prop) (h : ∀ᶠ m in hyp, ∃ b, P m b) :
    ∃ b, ∀ᶠ m in hyp, P m b := by
  have h' : ∀ᶠ m in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      ∃ b ∈ (Set.univ : Set β), P m b := by
    filter_upwards [h] with m hm
    obtain ⟨b, hb⟩ := hm
    exact ⟨b, Set.mem_univ _, hb⟩
  obtain ⟨b, -, hb⟩ := (Ultrafilter.eventually_exists_mem_iff (f := Filter.hyperfilter ℕ)
    (P := fun b m => P m b) Set.finite_univ).1 h'
  exact ⟨b, hb⟩

theorem isModularRelated_one_self (y : ℂ) : ModularUnlikelyIntersections.IsModularRelated 1 y y := by
  obtain ⟨τ, rfl⟩ := ModularUnlikelyIntersections.J.siegel_action_properties y
  exact ⟨τ, τ, by simp, rfl, rfl⟩

theorem jComplex_coe_upper (τ : UpperHalfPlane) : ModularFiniteness.jComplex (τ : ℂ) = ModularUnlikelyIntersections.jScaled τ := by
  have h : 0 < (τ : ℂ).im := τ.im_pos
  unfold ModularFiniteness.jComplex
  rw [dif_pos h]

theorem jFunction_eq3 {z : ℂ} (hz : 0 < z.im) : ModularFiniteness.jComplex z = ModularUnlikelyIntersections.jComplex z := by
  have e : z = ((UpperHalfPlane.mk z hz : UpperHalfPlane) : ℂ) := rfl
  rw [e, jComplex_coe_upper, ModularUnlikelyIntersections.jComplex_coe]

theorem exists_fundamental_preimage (y : ℂ) :
    ∃ z : ℂ, 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖ ∧ ModularFiniteness.jComplex z = y := by
  obtain ⟨τ, rfl⟩ := ModularUnlikelyIntersections.J.siegel_action_properties y
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  refine ⟨((γ • τ : UpperHalfPlane) : ℂ), (γ • τ).im_pos, hγ.2, ?_, ?_⟩
  · have h1 : 1 ≤ Complex.normSq ((γ • τ : UpperHalfPlane) : ℂ) := hγ.1
    have h2 := Complex.sq_norm ((γ • τ : UpperHalfPlane) : ℂ)
    by_contra hlt
    rw [not_le] at hlt
    have h3 := norm_nonneg ((γ • τ : UpperHalfPlane) : ℂ)
    nlinarith
  · rw [jComplex_coe_upper]
    exact (ModularUnlikelyIntersections.J.complex_structure_of_siegel_point.2.1 γ τ).1

theorem im_ge_sqrt_three_half {z : ℂ} (hz : 0 < z.im) (hr : |z.re| ≤ 1 / 2) (hn : 1 ≤ ‖z‖) :
    Real.sqrt 3 / 2 ≤ z.im := by
  have h1 : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  have h2 : z.re ^ 2 ≤ 1 / 4 := by
    have h := sq_abs z.re
    nlinarith [abs_nonneg z.re]
  have h3 : (3 : ℝ) ≤ (2 * z.im) ^ 2 := by nlinarith
  have h4 : Real.sqrt 3 ≤ 2 * z.im := by
    calc Real.sqrt 3 ≤ Real.sqrt ((2 * z.im) ^ 2) := Real.sqrt_le_sqrt h3
      _ = 2 * z.im := Real.sqrt_sq (by linarith)
  linarith

theorem lower_left_ne_zero_of_fixed (g : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) (hz : 0 < z.im) (hp : ModularUnlikelyIntersections.J.IsPrimitiveMatrix g)
    (hm : ModularUnlikelyIntersections.IsPosDetMobiusImage g z z) (h2 : 2 ≤ g.det) : g 1 0 ≠ 0 := by
  intro h0
  obtain ⟨-, heq⟩ := hm
  rw [h0] at heq
  have hMapAux4 := congrArg Complex.im heq
  have hReEq10 := congrArg Complex.re heq
  simp only [Int.cast_zero, zero_mul, zero_add, Complex.add_im, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.add_re, Complex.mul_re] at hMapAux4 hReEq10
  have hDiagEqReal : ((g 0 0 : ℤ) : ℝ) = ((g 1 1 : ℤ) : ℝ) := by
    have h : (((g 0 0 : ℤ) : ℝ) - ((g 1 1 : ℤ) : ℝ)) * z.im = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd h hz.ne'
  have hDiagEq : g 0 0 = g 1 1 := by exact_mod_cast hDiagEqReal
  have hb : g 0 1 = 0 := by
    have h : ((g 0 1 : ℤ) : ℝ) = 0 := by rw [hDiagEqReal] at hReEq10; linarith
    exact_mod_cast h
  have hDetNe21 : g.det = g 0 0 * g 0 0 := by rw [Matrix.det_fin_two, h0, hb, ← hDiagEq]; ring
  have hu := hp (g 0 0) (fun i j => by
    fin_cases i <;> fin_cases j <;> simp [h0, hb, hDiagEq])
  rcases Int.isUnit_iff.1 hu with h | h <;> rw [hDetNe21, h] at h2 <;> norm_num at h2

end ModularFiniteness.Z.ArcReductionAssembly

namespace ModularFiniteness.Z.ArcReductionAssembly

noncomputable section

def isogenyLevelBound (c κ : ℝ) : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
    (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (ModularUnlikelyIntersections.C.DescentData t) x → IsAlgebraic (ModularUnlikelyIntersections.C.DescentData t) y →
        (minpoly (ModularUnlikelyIntersections.C.DescentData t) x).natDegree ≤ m → (minpoly (ModularUnlikelyIntersections.C.DescentData t) y).natDegree ≤ m →
          ¬ ModularUnlikelyIntersections.IsCM2 x → ModularUnlikelyIntersections.IsModularRelated N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ)) ∧
      ∀ x : ℂ, IsAlgebraic (ModularUnlikelyIntersections.C.DescentData t) x → (minpoly (ModularUnlikelyIntersections.C.DescentData t) x).natDegree ≤ m →
        ModularUnlikelyIntersections.IsCM2 x → ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ ModularUnlikelyIntersections.IsModularRelated N x x

theorem cmPointsOfDegreeLe_finite (c κ : ℝ) (hb : LevelBoundConstants c κ) (m : ℕ) : (ModularUnlikelyIntersections.C.lowDegree m).Finite := by
  obtain ⟨hκ, hc, hF⟩ := hb
  refine (Set.Finite.biUnion (Set.finite_Icc 2 ⌊c * (m : ℝ) ^ κ⌋₊)
    fun N hN => ModularUnlikelyIntersections.C.hecke_fixed_points_finite N hN.1).subset ?_
  rintro x ⟨map6, hq, hdeg⟩
  have hint : IsIntegral ℚ x := (mem_algebraicClosure_iff.1 hq).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨N, hN2, hNSpec2, hrel⟩ := (hF (IntermediateField.adjoin ℚ {x}) inferInstance).2 x
    (IntermediateField.mem_adjoin_simple_self ℚ x) map6
  rw [IntermediateField.adjoin.finrank hint] at hNSpec2
  have hle : (N : ℝ) ≤ c * (m : ℝ) ^ κ := hNSpec2.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hdeg)
      (by linarith)) (by linarith))
  exact Set.mem_biUnion ⟨hN2, Nat.le_floor hle⟩ hrel

open Polynomial IntermediateField in
theorem isogenyLevelBound_of_constants (c κ : ℝ) (hb : LevelBoundConstants c κ) : isogenyLevelBound c κ := by
  have hCAux := ModularUnlikelyIntersections.C.galois_inputs_hold
  have hGAux := ModularUnlikelyIntersections.G.hecke_relation_galois_equivariant
  have hJAux := ModularUnlikelyIntersections.J.cm_iff_self_isogeny_spec
  have hCSpec := ModularUnlikelyIntersections.C.field_embedding_transfer4
  have hCPowBound := ModularUnlikelyIntersections.C.diagonal_absolute_value_estimates2
  have hDescentAux := ModularUnlikelyIntersections.C.modular_result
  obtain ⟨hκ, hc, hF⟩ := hb
  intro r t ht m
  refine ⟨?_, ?_⟩
  · intro x y N hxa hya hdx hdy hNotCM hNArg
    classical
    have hfin := cmPointsOfDegreeLe_finite c κ ⟨hκ, hc, hF⟩ m
    let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
    have hbx : aeval x b ≠ 0 := by
      simp only [b, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro c' hc' h0
      rw [Set.Finite.mem_toFinset] at hc'
      exact hNotCM (ModularUnlikelyIntersections.C.Reduction17.cm_of_conjugate_of_cm hCAux hGAux hJAux c' x hc'.1
        (ModularUnlikelyIntersections.C.Reduction17.isIntegral_of_mem_algebraicClosure c' hc'.2.1) h0)
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        exact absurd hNArg (ModularUnlikelyIntersections.not_isModularRelated_zero _ _)
      · exact h0
    obtain ⟨q, Ψ, hΨ⟩ := hCSpec N hN
    have hxy := (hΨ x y).1 hNArg
    obtain ⟨a, x', y', hXCoord, hYCoord, hACond, hP⟩ := hCPowBound r t ht m x y hxa hya hdx hdy b hbx
    have hRelXY : ModularUnlikelyIntersections.IsModularRelated N (x' : ℂ) (y' : ℂ) := by
      refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
      have h1 := hP (ModularUnlikelyIntersections.C.Reduction17.bivariateToMvPolynomial (Ψ j)) (by
        rw [ModularUnlikelyIntersections.C.Reduction17.aeval_bivariate_eq_eval_eval]
        simpa using hxy j)
      rw [ModularUnlikelyIntersections.C.Reduction17.aeval_bivariate_eq_eval_eval] at h1
      simpa using h1
    have hNotSpecial : ¬ ModularUnlikelyIntersections.IsCM2 (x' : ℂ) := by
      intro map6
      apply hXCoord
      simp only [b, map_prod]
      refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
      rw [Set.Finite.mem_toFinset]
      exact ⟨map6, x'.2, hYCoord⟩
    have hix := ModularUnlikelyIntersections.C.Reduction17.isIntegral_of_mem_algebraicClosure (x' : ℂ) x'.2
    have hYAlg := ModularUnlikelyIntersections.C.Reduction17.isIntegral_of_mem_algebraicClosure (y' : ℂ) y'.2
    have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
    have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional hYAlg
    have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
    have hbound := (hF (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd).1 (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) hNotSpecial hRelXY
    have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
      refine (finrank_sup_le _ _).trans ?_
      rw [adjoin.finrank hix, adjoin.finrank hYAlg]
      exact Nat.mul_le_mul hYCoord hACond
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
    refine hbound.trans ?_
    rw [← ModularUnlikelyIntersections.C.Reduction17.sq_rpow_eq_rpow_two_mul]
    refine ModularUnlikelyIntersections.C.Reduction17.mul_rpow_le_of_le hc hκ (by exact_mod_cast hpos) ?_
    have : ((Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
      by exact_mod_cast hfr
    simpa [sq] using this
  · intro x hxa hdx map6
    obtain ⟨hTheta, hNNonneg9, hm0⟩ := (hJAux x).1 map6
    have hXAlg : x ∈ algebraicClosure ℚ ℂ := hDescentAux hTheta hNNonneg9 x hm0
    have hXDegree := ModularUnlikelyIntersections.C.degree_descends_of_specialization hCPowBound r t ht m x hXAlg hdx
    have hix := ModularUnlikelyIntersections.C.Reduction17.isIntegral_of_mem_algebraicClosure x hXAlg
    have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
    obtain ⟨N, hN2, hNLe27, hmN⟩ := (hF ℚ⟮x⟯ hfd).2 x (mem_adjoin_simple_self ℚ x) map6
    refine ⟨N, hN2, hNLe27.trans ?_, hmN⟩
    rw [adjoin.finrank hix]
    have hasDerivAt_weighted_term : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hasDerivAt_weighted_term.trans hXDegree
    refine (ModularUnlikelyIntersections.C.Reduction17.mul_rpow_le_of_le (M := (m : ℝ)) hc hκ (by exact_mod_cast hasDerivAt_weighted_term)
      (by exact_mod_cast hXDegree)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith))
      (by linarith)

end

end ModularFiniteness.Z.ArcReductionAssembly

namespace ModularFiniteness.Z.ArcReductionAssembly

noncomputable section

theorem exists_transcendence_basis_finset (S : Finset ℂ) : ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
    (∀ i, t i ∈ S) ∧ ∀ s ∈ S, IsAlgebraic (ModularUnlikelyIntersections.C.DescentData t) s := by
  obtain ⟨u, -, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (∅ : Set ℂ) (S : Set ℂ)
    (Set.empty_subset _) (by
      unfold AlgebraicIndepOn
      exact (algebraicIndependent_empty_iff ℚ ℂ).2 (algebraMap ℚ ℂ).injective)
  have hUSub : u ⊆ S := hu.prop.2
  have hui : AlgebraicIndepOn ℚ id u := hu.prop.1
  have hfin : u.Finite := (S.finite_toSet).subset hUSub
  obtain ⟨r, ⟨e⟩⟩ : ∃ r : ℕ, Nonempty (u ≃ Fin r) := by
    have := hfin.fintype
    exact ⟨_, ⟨Fintype.equivFin u⟩⟩
  let t : Fin r → ℂ := fun i => (e.symm i : ℂ)
  have hr : Set.range t = u := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp [t]⟩
  have hti : AlgebraicIndependent ℚ t := by
    have h1 : AlgebraicIndependent ℚ (fun i : u => (i : ℂ)) := hui
    exact h1.comp e.symm e.symm.injective
  refine ⟨r, t, hti, fun i => hUSub (e.symm i).2, fun s hs => ?_⟩
  have hFieldEq : ModularUnlikelyIntersections.C.DescentData t = IntermediateField.adjoin ℚ u := by
    unfold ModularUnlikelyIntersections.C.DescentData
    rw [hr]
  by_cases hsMem13 : s ∈ u
  · have hmem : s ∈ ModularUnlikelyIntersections.C.DescentData t := by
      rw [hFieldEq]
      exact IntermediateField.subset_adjoin ℚ u hsMem13
    exact isAlgebraic_algebraMap (⟨s, hmem⟩ : ModularUnlikelyIntersections.C.DescentData t)
  · by_contra hna
    have hTransS : Transcendental (Algebra.adjoin ℚ (id '' u)) (id s) := by
      rw [Set.image_id]
      intro halg
      apply hna
      rw [hFieldEq]
      exact (IntermediateField.isAlgebraic_adjoin_iff).2 halg
    have hIndepInsert := hui.insert hTransS
    have hle := hu.2 ⟨hIndepInsert, Set.insert_subset (Finset.mem_coe.2 hs) hUSub⟩ (Set.subset_insert s u)
    exact hsMem13 (hle (Set.mem_insert s u))

theorem exists_degree_control_fg (K0 : IntermediateField ℚ ℂ) (hK0 : K0.FG) :
    ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧ ∃ e : ℕ, 1 ≤ e ∧
      ∀ (L : IntermediateField K0 ℂ), FiniteDimensional K0 L → ∀ y ∈ L,
        IsAlgebraic (ModularUnlikelyIntersections.C.DescentData t) y ∧
          (minpoly (ModularUnlikelyIntersections.C.DescentData t) y).natDegree ≤ e * Module.finrank K0 L := by
  obtain ⟨S, hS⟩ := hK0
  obtain ⟨r, t, ht, htS, halg⟩ := exists_transcendence_basis_finset S
  subst hS
  refine ⟨r, t, ht, ?_⟩
  have hFieldLe : ModularUnlikelyIntersections.C.DescentData t ≤ IntermediateField.adjoin ℚ (S : Set ℂ) := by
    unfold ModularUnlikelyIntersections.C.DescentData
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ (htS i)
  have hFinDim : FiniteDimensional (ModularUnlikelyIntersections.C.DescentData t) (IntermediateField.extendScalars hFieldLe) := by
    rw [IntermediateField.extendScalars_adjoin hFieldLe]
    exact IntermediateField.finiteDimensional_adjoin (fun s hs => (halg s hs).isIntegral)
  set K0 := IntermediateField.adjoin ℚ (S : Set ℂ) with hK0Def
  refine ⟨IntermediateField.relfinrank (ModularUnlikelyIntersections.C.DescentData t) K0, ?_, ?_⟩
  · rw [IntermediateField.relfinrank_eq_finrank_of_le hFieldLe]
    exact Module.finrank_pos
  intro L hL y hy
  let L' : IntermediateField ℚ ℂ := L.restrictScalars ℚ
  have hKL : K0 ≤ L' := fun k hk => L.algebraMap_mem (⟨k, hk⟩ : K0)
  have hExtend9 : IntermediateField.extendScalars hKL = L := by
    ext z; exact Iff.rfl
  have hRelFinrank : IntermediateField.relfinrank K0 L' = Module.finrank K0 L := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hKL, hExtend9]
  have hmul := IntermediateField.relfinrank_mul_relfinrank hFieldLe hKL
  rw [hRelFinrank] at hmul
  have hFieldLeL : ModularUnlikelyIntersections.C.DescentData t ≤ L' := hFieldLe.trans hKL
  set B := IntermediateField.extendScalars hFieldLeL with hBDef
  have hB : Module.finrank (ModularUnlikelyIntersections.C.DescentData t) B =
      IntermediateField.relfinrank (ModularUnlikelyIntersections.C.DescentData t) K0 * Module.finrank K0 L := by
    rw [hmul, IntermediateField.relfinrank_eq_finrank_of_le hFieldLeL]
  have hRelFinPos : 0 < IntermediateField.relfinrank (ModularUnlikelyIntersections.C.DescentData t) K0 := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hFieldLe]
    exact Module.finrank_pos
  have hpos : 0 < Module.finrank (ModularUnlikelyIntersections.C.DescentData t) B := by
    rw [hB]; exact Nat.mul_pos hRelFinPos Module.finrank_pos
  have hBFiniteDim : FiniteDimensional (ModularUnlikelyIntersections.C.DescentData t) B := Module.finite_of_finrank_pos hpos
  have hYMemB : y ∈ B := hy
  let yInB : B := ⟨y, hYMemB⟩
  have hint : IsIntegral (ModularUnlikelyIntersections.C.DescentData t) yInB := IsIntegral.of_finite _ _
  have hMinpolyEq : minpoly (ModularUnlikelyIntersections.C.DescentData t) y = minpoly (ModularUnlikelyIntersections.C.DescentData t) yInB :=
    minpoly.algebraMap_eq (algebraMap B ℂ).injective yInB
  refine ⟨?_, ?_⟩
  · have h2 : IsIntegral (ModularUnlikelyIntersections.C.DescentData t) (algebraMap B ℂ yInB) := hint.algebraMap
    exact h2.isAlgebraic
  · haveI : Module.Free (ModularUnlikelyIntersections.C.DescentData t) B := Module.Free.of_divisionRing _ _
    rw [hMinpolyEq, ← hB]
    exact minpoly.natDegree_le yInB

end

end ModularFiniteness.Z.ArcReductionAssembly

namespace ModularFiniteness.Z.ArcReductionAssembly

noncomputable section

theorem trdeg_image_algHom2 {K E E' : Type} [Field K] [Field E] [Field E'] [Algebra K E] [Algebra K E']
    (f : E →ₐ[K] E') (s : Set E) : ModularFiniteness.growthRate K (f '' s) = ModularFiniteness.growthRate K s := by
  have hinj : Function.Injective f := f.toRingHom.injective
  apply le_antisymm
  · unfold ModularFiniteness.growthRate
    obtain ⟨I', hISubset2, hI', hRankLe⟩ :=
      Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K E').eRk (f '' s)))
    have heq : f '' (f ⁻¹' I' ∩ s) = I' := by
      apply le_antisymm
      · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩; exact hx
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hISubset2 hy
        exact ⟨x, ⟨hy, hx⟩, rfl⟩
    refine Matroid.le_eRk_iff.2 ⟨f ⁻¹' I' ∩ s, Set.inter_subset_right, ?_, ?_⟩
    · rw [AlgebraicIndependent.matroid_indep_iff] at hI' ⊢
      rw [← heq] at hI'
      have h1 := (algebraicIndependent_image hinj.injOn).2 hI'
      exact AlgebraicIndependent.of_comp f h1
    · rw [← hRankLe]
      calc (f ⁻¹' I' ∩ s).encard = (f '' (f ⁻¹' I' ∩ s)).encard := (hinj.encard_image _).symm
        _ = I'.encard := by rw [heq]
  · unfold ModularFiniteness.growthRate
    obtain ⟨I, hIs, hI, hIc⟩ :=
      Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K E).eRk s))
    refine Matroid.le_eRk_iff.2 ⟨f '' I, Set.image_mono hIs, ?_, by rw [hinj.encard_image, hIc]⟩
    rw [AlgebraicIndependent.matroid_indep_iff] at hI ⊢
    have h1 : AlgebraicIndependent K (fun x : I => f (x : E)) := hI.map' hinj
    exact (algebraicIndependent_image hinj.injOn).1 h1

def germMapFamily (σ : ℕ → ℂ →+* ℂ) : Germs ℂ →+* Germs ℂ where
  toFun := Filter.Germ.map' (fun f m => σ m (f m)) (by
    intro f g h
    filter_upwards [h] with m hm
    simp [hm])
  map_one' := congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_one)
  map_mul' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_mul (u m) (v m))
  map_zero' := congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_zero)
  map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_add (u m) (v m))

theorem germMapFamily_ofFun (σ : ℕ → ℂ →+* ℂ) (f : ℕ → ℂ) :
    germMapFamily σ (Filter.Germ.ofFun f : Germs ℂ) = Filter.Germ.ofFun (fun m => σ m (f m)) := rfl

theorem germTrdeg_image_conj (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ) (s : Set (Germs ℂ)) :
    germTrdeg K0 (germMapFamily (fun m => (σ m).toRingHom) '' s) = germTrdeg K0 s := by
  letI : Algebra K0 (Germs ℂ) := (constGerm.comp (algebraMap K0 ℂ)).toAlgebra
  have hcomm : ∀ k : K0, germMapFamily (fun m => (σ m).toRingHom) (algebraMap K0 (Germs ℂ) k) =
      algebraMap K0 (Germs ℂ) k := by
    intro k
    show germMapFamily (fun m => (σ m).toRingHom) (Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ k)) =
      Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ k)
    rw [germMapFamily_ofFun]
    exact congrArg Filter.Germ.ofFun (funext fun m => (σ m).commutes k)
  let Ψ : Germs ℂ →ₐ[K0] Germs ℂ := { germMapFamily (fun m => (σ m).toRingHom) with commutes' := hcomm }
  exact trdeg_image_algHom2 Ψ s

theorem range_germPoint_conj {n : ℕ} (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ)
    (x : ℕ → Fin n → ℂ) :
    Set.range (germPoint (fun m i => σ m (x m i))) =
      germMapFamily (fun m => (σ m).toRingHom) '' Set.range (germPoint x) := by
  rw [← Set.range_comp]
  rfl

theorem germTrdeg_conj {n : ℕ} (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ)
    (x : ℕ → Fin n → ℂ) :
    germTrdeg K0 (Set.range (germPoint (fun m i => σ m (x m i)))) = germTrdeg K0 (Set.range (germPoint x)) := by
  rw [range_germPoint_conj, germTrdeg_image_conj]

end

end ModularFiniteness.Z.ArcReductionAssembly

namespace ModularFiniteness.Z.ArcReductionAssembly

noncomputable section

theorem exists_rectangle_of_rank {n : ℕ} (y : Fin n → ℂ) (r : ℕ) (h : hasModularRankAtMost y r) :
    ∃ p : Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n),
      p.1.card ≤ r ∧ GradedPairingData p.1 p.2.1 p.2.2 y := by
  classical
  unfold hasModularRankAtMost ModularFiniteness.HasModularRankAtMost at h
  obtain ⟨T, hT, hi⟩ := h
  let fiberTranslationCentralizer : Finset (Fin n) := Finset.univ.filter (fun i => ModularUnlikelyIntersections.IsCM2 (y i))
  have hMemIff19 : ∀ i, i ∈ fiberTranslationCentralizer ↔ ModularUnlikelyIntersections.IsCM2 (y i) := fun i => by simp [fiberTranslationCentralizer]
  have hex : ∀ i, ∃ j, ((i ∈ fiberTranslationCentralizer ∨ i ∈ T) → j = i) ∧
      (i ∉ fiberTranslationCentralizer → j ∈ T ∧ j ∉ fiberTranslationCentralizer ∧ ∃ N : ℕ, ModularUnlikelyIntersections.IsModularRelated N (y j) (y i)) := by
    intro i
    by_cases hc : i ∈ fiberTranslationCentralizer
    · exact ⟨i, fun _ => rfl, fun h => absurd hc h⟩
    by_cases hiMem4 : i ∈ T
    · exact ⟨i, fun _ => rfl, fun _ => ⟨hiMem4, hc, 1, isModularRelated_one_self _⟩⟩
    rcases hi i with ⟨c, map6, hcProp⟩ | ⟨j, hj, N, hN⟩
    · exact absurd ((hMemIff19 i).2 (by rw [hcProp y (Set.mem_singleton y)]; exact map6)) hc
    · refine ⟨j, fun h => ?_, fun _ => ⟨hj, fun hjc => hc ((hMemIff19 i).2 ?_), N,
        hN y (Set.mem_singleton y)⟩⟩
      · rcases h with h | h
        · exact absurd h hc
        · exact absurd h hiMem4
      · exact (ModularUnlikelyIntersections.J.isogeny_preserves_cm_spec N _ _ (hN y (Set.mem_singleton y))).1 ((hMemIff19 j).1 hjc)
  choose a ha using hex
  exact ⟨⟨T, fiberTranslationCentralizer, a⟩, hT, hMemIff19, fun i hi => (ha i).1 (Or.inl hi), fun i hi => (ha i).1 (Or.inr hi),
    fun i hi => (ha i).2 hi⟩

theorem rectangle_idempotent {n : ℕ} {T fiberTranslationCentralizer : Finset (Fin n)} {a : Fin n → Fin n} {y : Fin n → ℂ}
    (h : GradedPairingData T fiberTranslationCentralizer a y) : (∀ i, a (a i) = a i) ∧ (∀ i, a i ∈ fiberTranslationCentralizer → i ∈ fiberTranslationCentralizer) := by
  obtain ⟨-, hMemIff19, hT, hoff⟩ := h
  refine ⟨fun i => ?_, fun i hai => ?_⟩
  · by_cases hi : i ∈ fiberTranslationCentralizer
    · rw [hMemIff19 i hi, hMemIff19 i hi]
    · exact hT _ (hoff i hi).1
  · by_contra hi
    exact (hoff i hi).2.1 hai

theorem rectangle_map {n : ℕ} {T fiberTranslationCentralizer : Finset (Fin n)} {a : Fin n → Fin n} {y : Fin n → ℂ}
    (σ : ℂ →+* ℂ) (h : GradedPairingData T fiberTranslationCentralizer a y) : GradedPairingData T fiberTranslationCentralizer a (fun i => σ (y i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => (h1 i).trans ((ModularFiniteness.Z.ComplexAutomorphisms2.aut_preserves_modular_holds σ).2 (y i)).symm, h2, h3, fun i hi => ?_⟩
  obtain ⟨ha, hac, N, hN⟩ := h4 i hi
  exact ⟨ha, hac, N, ((ModularFiniteness.Z.ComplexAutomorphisms2.aut_preserves_modular_holds σ).1 N _ _).2 hN⟩

def eventualVanishingIdealOf {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    Ideal (MvPolynomial (Fin n) K0) where
  carrier := eventualVanishingIdeal K0 x
  add_mem' := fun {F G} hF hG => by
    have hF' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0 := hF
    have hG' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0 := hG
    show ∀ᶠ m in hyp, MvPolynomial.aeval (x m) (F + G) = 0
    filter_upwards [hF', hG'] with m h1 h2
    rw [map_add, h1, h2, add_zero]
  zero_mem' := Filter.Eventually.of_forall fun m => map_zero _
  smul_mem' := fun c {F} hF => by
    have hF' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0 := hF
    show ∀ᶠ m in hyp, MvPolynomial.aeval (x m) (c * F) = 0
    filter_upwards [hF'] with m h
    rw [map_mul, h, mul_zero]

theorem exists_finite_generators {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    ∃ generators6 : Finset (MvPolynomial (Fin n) K0),
      ∀ F, F ∈ eventualVanishingIdeal K0 x ↔ F ∈ Ideal.span (generators6 : Set (MvPolynomial (Fin n) K0)) := by
  obtain ⟨generators6, hVanish37⟩ := IsNoetherian.noetherian (eventualVanishingIdealOf K0 x)
  refine ⟨generators6, fun F => ?_⟩
  rw [show Ideal.span (generators6 : Set (MvPolynomial (Fin n) K0)) = eventualVanishingIdealOf K0 x from hVanish37]
  exact Iff.rfl

theorem mem_commonZeros_of_vanish {n : ℕ} {K0 : IntermediateField ℚ ℂ}
    (generators6 : Finset (MvPolynomial (Fin n) K0)) (y : Fin n → ℂ)
    (h : ∀ F ∈ generators6, MvPolynomial.aeval y F = 0) : y ∈ ModularFiniteness.commonZeros (baseChangeGenerators generators6) := by
  intro F hF
  unfold baseChangeGenerators at hF
  obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hF
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  exact h G hG

theorem aeval_algHom2 {n : ℕ} {K0 : IntermediateField ℚ ℂ} (σ : ℂ →ₐ[K0] ℂ) (y : Fin n → ℂ)
    (F : MvPolynomial (Fin n) K0) :
    MvPolynomial.aeval (fun i => σ (y i)) F = σ (MvPolynomial.aeval y F) :=
  (MvPolynomial.comp_aeval_apply y σ F).symm

theorem exists_sqrt_dominated (A : ℝ) : ∃ D : ℝ, ∀ d : ℝ, D < d → A * Real.sqrt d < d := by
  refine ⟨A ^ 2 + 1, fun d hd => ?_⟩
  have hPowDvdPow : 0 < d := by nlinarith [sq_nonneg A]
  have hs : |A| < Real.sqrt d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg A) (by linarith)
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.2 hPowDvdPow
  calc A * Real.sqrt d ≤ |A| * Real.sqrt d := mul_le_mul_of_nonneg_right (le_abs_self A) hs0.le
    _ < Real.sqrt d * Real.sqrt d := mul_lt_mul_of_pos_right hs hs0
    _ = d := Real.mul_self_sqrt hPowDvdPow.le

theorem rpow_bound_rewrite (c κ e d : ℝ) (_hc : 0 ≤ c) (hκ : 0 < κ) (he : 0 ≤ e) (hd : 0 ≤ d) :
    (10 * (c * (e * d) ^ (2 * κ)) ^ 2) ^ (1 / (8 * κ)) =
      ((10 * c ^ 2) ^ (1 / (8 * κ)) * Real.sqrt e) * Real.sqrt d := by
  have hM : 0 ≤ e * d := mul_nonneg he hd
  have h1 : (c * (e * d) ^ (2 * κ)) ^ 2 = c ^ 2 * (e * d) ^ (4 * κ) := by
    rw [mul_pow, ← Real.rpow_natCast ((e * d) ^ (2 * κ)) 2, ← Real.rpow_mul hM,
      show (2 * κ * ((2 : ℕ) : ℝ)) = 4 * κ by push_cast; ring]
  rw [h1, ← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg hM _), ← Real.rpow_mul hM,
    show 4 * κ * (1 / (8 * κ)) = 1 / 2 by field_simp; ring, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul he]
  ring

theorem exists_threshold_of_level {c κ e : ℝ} (hc : 1 ≤ c) (hκ : 0 < κ) (he : 1 ≤ e) (D : ℝ) :
    ∃ B : ℕ, ∀ d : ℝ, 0 ≤ d → (B : ℝ) < c * (e * d) ^ (2 * κ) → D < d := by
  refine ⟨⌈c * (e * max D 0) ^ (2 * κ)⌉₊, fun d hd h => ?_⟩
  have h1 : c * (e * max D 0) ^ (2 * κ) < c * (e * d) ^ (2 * κ) := lt_of_le_of_lt (Nat.le_ceil _) h
  have h2 : (e * max D 0) ^ (2 * κ) < (e * d) ^ (2 * κ) := lt_of_mul_lt_mul_left h1 (by linarith)
  have h3 : e * max D 0 < e * d :=
    (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by linarith)).1 h2
  have h4 : max D 0 < d := lt_of_mul_lt_mul_left h3 (by linarith)
  exact lt_of_le_of_lt (le_max_left _ _) h4

end

end ModularFiniteness.Z.ArcReductionAssembly

namespace ModularFiniteness.Z.ArcReductionAssembly

noncomputable section

theorem exists_conj_arc_of_counting {n : ℕ} (K0 : IntermediateField ℚ ℂ) (generators6 : Finset (MvPolynomial (Fin n) K0))
    (T fiberTranslationCentralizer : Finset (Fin n)) (a : Fin n → Fin n) (ε countConstant : ℝ)
    (hCover44 : ∀ T' : ℝ, 1 ≤ T' → ∀ (N : Fin n → ℕ) (CellAssignment : Finset (Fin n → ℂ)),
      (∀ z ∈ CellAssignment, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
          (∀ i, (g i).det = N i) ∧ ModularFiniteness.IsModularIncidence (baseChangeGenerators generators6) a fiberTranslationCentralizer g z) →
      countConstant * T' ^ ε < (CellAssignment.card : ℝ) →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          IsModularCurveFamily (baseChangeGenerators generators6) a fiberTranslationCentralizer g z ∧ z 0 ∈ CellAssignment)
    (hyPos : Fin n → ℂ) (hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range hyPos)))
    (hRect3 : GradedPairingData T fiberTranslationCentralizer a hyPos) (hVanish37 : ∀ F ∈ generators6, MvPolynomial.aeval hyPos F = 0)
    (levelDet : Fin n → ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hrel : ∀ i, ModularUnlikelyIntersections.IsModularRelated (levelDet i) (hyPos (a i)) (hyPos i)) (hSqBound3 : ∀ i ∈ fiberTranslationCentralizer, 2 ≤ levelDet i)
    (hNX : ∀ i, (levelDet i : ℝ) ≤ X)
    (hineq : countConstant * (10 * X ^ 2) ^ ε <
      (Module.finrank K0 (IntermediateField.adjoin K0 (Set.range hyPos)) : ℝ)) :
    ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (hyPos i)) ∧
      ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
        IsModularCurveFamily (baseChangeGenerators generators6) a fiberTranslationCentralizer g z ∧ ModularFiniteness.jMap (z 0) = y := by
  classical
  set L := IntermediateField.adjoin K0 (Set.range hyPos) with hSlopeDef2
  have hGenMem : ∀ i, hyPos i ∈ L := fun i => IntermediateField.subset_adjoin K0 _ ⟨i, rfl⟩
  let embCoords : (L →ₐ[K0] ℂ) → Fin n → ℂ := fun ι i => ι ⟨hyPos i, hGenMem i⟩
  have hExtend9 : ∀ ι : L →ₐ[K0] ℂ, ∃ σ : ℂ →ₐ[K0] ℂ, embCoords ι = fun i => σ (hyPos i) := by
    intro ι
    have : Algebra.IsAlgebraic K0 L := Algebra.IsAlgebraic.of_finite K0 L
    obtain ⟨σ, hσ⟩ := ModularUnlikelyIntersections.C.galois_inputs_hold.1 K0 L (L.val) ι
    exact ⟨σ, funext fun i => (congrArg (fun f : L →ₐ[K0] ℂ => f ⟨hyPos i, hGenMem i⟩) hσ).symm⟩
  have hlift := fun (w : ℂ) => exists_fundamental_preimage w
  choose liftCoord2 hCoordProp hCoord4 hCoordAux6 hRightInverse using hlift
  let coordMap : (Fin n → ℂ) → (Fin n → ℂ) := fun y i => liftCoord2 (y i)
  have hLeftInv : ∀ y, ModularFiniteness.jMap (coordMap y) = y := fun y => funext fun i => hRightInverse (y i)
  let CellAssignment : Finset (Fin n → ℂ) := Finset.univ.image (fun ι => coordMap (embCoords ι))
  have hinj : Function.Injective (fun ι : L →ₐ[K0] ℂ => coordMap (embCoords ι)) := by
    intro ι ι' h
    have h1 : embCoords ι = embCoords ι' := by
      have h2 := congrArg ModularFiniteness.jMap h
      simp only [hLeftInv] at h2
      exact h2
    refine IntermediateField.algHom_ext_of_eq_adjoin (↥K0) hSlopeDef2 ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun h1 i
  have hcard : (CellAssignment.card : ℝ) = Module.finrank K0 L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card]
  have hMatrixExists : ∀ z ∈ CellAssignment, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ 10 * X ^ 2) ∧
        (∀ i, (g i).det = levelDet i) ∧ ModularFiniteness.IsModularIncidence (baseChangeGenerators generators6) a fiberTranslationCentralizer g z := by
    intro z hz
    obtain ⟨ι, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨σ, hσ⟩ := hExtend9 ι
    have hRelation : ∀ i, ModularUnlikelyIntersections.IsModularRelated (levelDet i) (embCoords ι (a i)) (embCoords ι i) := by
      intro i
      rw [hσ]
      exact ((ModularFiniteness.Z.ComplexAutomorphisms2.aut_preserves_modular_holds σ.toRingHom).1 _ _ _).2 (hrel i)
    have hg : ∀ i, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, ModularUnlikelyIntersections.J.IsPrimitiveMatrix g ∧ g.det = (levelDet i : ℤ) ∧
        ModularUnlikelyIntersections.IsPosDetMobiusImage g (coordMap (embCoords ι) (a i)) (coordMap (embCoords ι) i) := by
      intro i
      have h1 : ModularUnlikelyIntersections.IsModularRelated (levelDet i) (ModularUnlikelyIntersections.jComplex (coordMap (embCoords ι) (a i))) (ModularUnlikelyIntersections.jComplex (coordMap (embCoords ι) i)) := by
        rw [← jFunction_eq3 (hCoordProp _), ← jFunction_eq3 (hCoordProp _)]
        show ModularUnlikelyIntersections.IsModularRelated (levelDet i) (ModularFiniteness.jComplex (liftCoord2 (embCoords ι (a i)))) (ModularFiniteness.jComplex (liftCoord2 (embCoords ι i)))
        rw [hRightInverse, hRightInverse]
        exact hRelation i
      exact ModularUnlikelyIntersections.J.mobius_of_isogeny_spec (levelDet i) _ _ (hCoordProp _) (hCoordProp _) h1
    choose matInt hLiftEq26 hDetEq9 hDetPos6 using hg
    have hDetEq : ∀ i, ((matInt i).map (Int.cast : ℤ → ℝ)).det = (levelDet i : ℝ) := by
      intro i
      have h := hDetEq9 i
      rw [Matrix.det_fin_two] at h ⊢
      simp only [Matrix.map_apply]
      have h' : (((matInt i 0 0 * matInt i 1 1 - matInt i 0 1 * matInt i 1 0 : ℤ)) : ℝ) = ((levelDet i : ℤ) : ℝ) := by
        rw [h]
      push_cast at h'
      exact h'
    have heqR : ∀ i, ((((matInt i).map (Int.cast : ℤ → ℝ)) 0 0 : ℝ) : ℂ) * coordMap (embCoords ι) (a i) +
        ((((matInt i).map (Int.cast : ℤ → ℝ)) 0 1 : ℝ) : ℂ) =
        coordMap (embCoords ι) i * (((((matInt i).map (Int.cast : ℤ → ℝ)) 1 0 : ℝ) : ℂ) * coordMap (embCoords ι) (a i) +
          ((((matInt i).map (Int.cast : ℤ → ℝ)) 1 1 : ℝ) : ℂ)) := by
      intro i
      have h := (hDetPos6 i).2
      simp only [Matrix.map_apply, Complex.ofReal_intCast]
      exact h
    refine ⟨fun i => (matInt i).map (Int.cast : ℤ → ℝ), fun i r s => ⟨⟨matInt i r s, rfl⟩, ?_⟩,
      hDetEq, ?_, fun i => ⟨hCoord4 _, hCoordAux6 _, hCoordProp _, ?_, heqR i, fun hi => ⟨hRect3.2.1 i hi, ?_⟩⟩⟩
    · have hb := fundamental_domain_entry_bound ((matInt i).map (Int.cast : ℤ → ℝ)) (coordMap (embCoords ι) (a i)) (coordMap (embCoords ι) i)
        (fun r s => ⟨matInt i r s, rfl⟩) (by rw [hDetEq]; exact_mod_cast (by
          have := (hDetPos6 i).1; rw [hDetEq9 i] at this; exact_mod_cast this))
        (hCoord4 _) (im_ge_sqrt_three_half (hCoordProp _) (hCoord4 _) (hCoordAux6 _)) (hCoord4 _)
        (im_ge_sqrt_three_half (hCoordProp _) (hCoord4 _) (hCoordAux6 _)) (heqR i) r s
      rw [hDetEq] at hb
      have hNNonneg9 : (0 : ℝ) ≤ levelDet i := Nat.cast_nonneg _
      have hsq : (levelDet i : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hNNonneg9 (hNX i) 2
      linarith
    · exact mem_commonZeros_of_vanish generators6 _ (by
        rw [hLeftInv, hσ]
        intro F hF
        rw [aeval_algHom2, hVanish37 F hF, map_zero])
    · rw [hDetEq]
      have := (hDetPos6 i).1
      rw [hDetEq9 i] at this
      exact_mod_cast this
    · have hai := hRect3.2.1 i hi
      have hM := hDetPos6 i
      rw [hai] at hM
      have h2 : (2 : ℤ) ≤ (matInt i).det := by rw [hDetEq9 i]; exact_mod_cast hSqBound3 i hi
      have := lower_left_ne_zero_of_fixed (matInt i) (coordMap (embCoords ι) i) (hCoordProp _) (hLiftEq26 i) hM h2
      simp only [Matrix.map_apply]
      exact_mod_cast this
  have hOneLeTenXSq : (1 : ℝ) ≤ 10 * X ^ 2 := by nlinarith
  have hlt : countConstant * (10 * X ^ 2) ^ ε < (CellAssignment.card : ℝ) := by rw [hcard]; exact hineq
  obtain ⟨g, z, hgMem6, hZProp⟩ := hCover44 _ hOneLeTenXSq levelDet CellAssignment hMatrixExists hlt
  obtain ⟨ι, -, hι⟩ := Finset.mem_image.1 hZProp
  obtain ⟨σ, hσ⟩ := hExtend9 ι
  refine ⟨embCoords ι, ⟨σ, hσ⟩, g, z, hgMem6, ?_⟩
  rw [← hι, hLeftInv]

end

end ModularFiniteness.Z.ArcReductionAssembly

namespace ModularFiniteness.Z.ArcReductionAssembly

noncomputable section

theorem arc_reduction_holds : ModularFiniteness.Z.ArcReductionFromConstants := by
  intro c κ hb hCountBound n K0 hK0 x r hrn hXProp halg
  classical
  have hκ : 1 ≤ κ := hb.1
  have hc : 1 ≤ c := hb.2.1
  have hL := isogenyLevelBound_of_constants c κ hb
  obtain ⟨hTower, t, ht, e, he1, hdeg⟩ := exists_degree_control_fg K0 hK0
  obtain ⟨generators6, hVanish37⟩ := exists_finite_generators K0 x
  have hEventuallyVanish2 : ∀ᶠ m in hyp, ∀ F ∈ generators6, MvPolynomial.aeval (x m) F = 0 :=
    (Filter.eventually_all_finset generators6).2 fun F hF => (hVanish37 F).2 (Ideal.subset_span hF)
  have hEventuallyPerm : ∀ᶠ m in hyp, ∃ p : Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n),
      p.1.card ≤ r ∧ GradedPairingData p.1 p.2.1 p.2.2 (x m) := by
    filter_upwards [hXProp.1] with m hm
    exact exists_rectangle_of_rank (x m) r hm.1
  obtain ⟨⟨T, fiberTranslationCentralizer, a⟩, hTripleSpec⟩ := eventually_const_of_finite _ hEventuallyPerm
  obtain ⟨m0, hm0⟩ := hTripleSpec.exists
  have hTCardLe : T.card ≤ r := hm0.1
  obtain ⟨hIndepT, hCountInput3⟩ := rectangle_idempotent hm0.2
  let degreeSeq : ℕ → ℕ := fun m => Module.finrank K0 (IntermediateField.adjoin K0 (Set.range (x m)))
  let scaledDegree : ℕ → ℕ := fun m => e * degreeSeq m
  have hEventuallyFiniteDim : ∀ᶠ m in hyp,
      FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range (x m))) := by
    filter_upwards [halg] with m hm
    refine IntermediateField.finiteDimensional_adjoin (fun y hy => ?_)
    obtain ⟨i, rfl⟩ := hy
    exact (hm i).isIntegral
  have hEventuallyRel : ∀ᶠ m in hyp, ∀ i, ∃ N : ℕ, ModularUnlikelyIntersections.IsModularRelated N (x m (a i)) (x m i) ∧
      (i ∈ fiberTranslationCentralizer → 2 ≤ N) ∧ (N : ℝ) ≤ c * (scaledDegree m : ℝ) ^ (2 * κ) := by
    filter_upwards [hEventuallyFiniteDim, hTripleSpec] with m hfd hRect3
    obtain ⟨-, hMemIff, hSpecMid, -, hoff⟩ := hRect3
    intro i
    have hd := fun j => hdeg _ hfd (x m j) (IntermediateField.subset_adjoin K0 _ ⟨j, rfl⟩)
    by_cases hi : i ∈ fiberTranslationCentralizer
    · have hai : a i = i := hSpecMid i hi
      obtain ⟨N, hN2, hNLe27, hNProp⟩ :=
        (hL hTower t ht (scaledDegree m)).2 (x m i) (hd i).1 (hd i).2 ((hMemIff i).1 hi)
      exact ⟨N, by rw [hai]; exact hNProp, fun _ => hN2, hNLe27⟩
    · obtain ⟨-, hac, N, hN⟩ := hoff i hi
      have hNotCM : ¬ ModularUnlikelyIntersections.IsCM2 (x m (a i)) := fun h => hac ((hMemIff (a i)).2 h)
      exact ⟨N, hN, fun h => absurd h hi,
        (hL hTower t ht (scaledDegree m)).1 _ _ N (hd (a i)).1 (hd i).1 (hd (a i)).2 (hd i).2 hNotCM hN⟩
  obtain ⟨i0, -, hI0NotMem⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), i ∉ T :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hEventuallyLarge : ∀ B : ℕ, ∀ᶠ m in hyp, (B : ℝ) < c * (scaledDegree m : ℝ) ^ (2 * κ) := by
    intro B
    by_contra hB
    have hB' : ∀ᶠ m in hyp, c * (scaledDegree m : ℝ) ^ (2 * κ) ≤ B := by
      have h1 := (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 hB
      filter_upwards [h1] with m hm
      exact not_lt.1 hm
    have hfix : ∀ᶠ m in hyp, ∃ N : Fin (B + 1),
        ModularUnlikelyIntersections.IsModularRelated (N : ℕ) (x m (a i0)) (x m i0) ∧ (i0 ∈ fiberTranslationCentralizer → 2 ≤ (N : ℕ)) := by
      filter_upwards [hEventuallyRel, hB'] with m hN hb'
      obtain ⟨N, h1, h2, h3⟩ := hN i0
      have h4 : (N : ℝ) ≤ B := h3.trans hb'
      have h5 : N ≤ B := by exact_mod_cast h4
      exact ⟨⟨N, by omega⟩, h1, h2⟩
    obtain ⟨N, hN⟩ := eventually_const_of_finite _ hfix
    have hNontriv : a i0 ≠ i0 ∨ 2 ≤ (N : ℕ) := by
      by_cases hi : i0 ∈ fiberTranslationCentralizer
      · obtain ⟨m1, hm1⟩ := hN.exists
        exact Or.inr (hm1.2 hi)
      · left
        intro h
        have h1 : a i0 ∈ T := (hm0.2.2.2.2 i0 hi).1
        rw [h] at h1
        exact hI0NotMem h1
    have hno := hXProp.2 (N : ℕ) (a i0) i0 hNontriv
    obtain ⟨m1, hm1, hNo⟩ := (hN.and hno).exists
    exact hNo hm1.1
  have hKappaPos : 0 < κ := by linarith
  obtain ⟨countConstant, hCountEstimate⟩ := hCountBound n (baseChangeGenerators generators6) a fiberTranslationCentralizer hIndepT hCountInput3 (1 / (8 * κ)) (by positivity)
  obtain ⟨D, hD⟩ := exists_sqrt_dominated (countConstant * ((10 * c ^ 2) ^ (1 / (8 * κ)) * Real.sqrt e))
  obtain ⟨B, hB⟩ := exists_threshold_of_level hc hKappaPos (show (1 : ℝ) ≤ e by exact_mod_cast he1) D
  have hEventuallyCountLt : ∀ᶠ m in hyp,
      countConstant * (10 * (c * (scaledDegree m : ℝ) ^ (2 * κ)) ^ 2) ^ (1 / (8 * κ)) < (degreeSeq m : ℝ) := by
    filter_upwards [hEventuallyLarge B] with m hm
    have hScaledDegEq : (scaledDegree m : ℝ) = (e : ℝ) * (degreeSeq m : ℝ) := by
      show ((e * degreeSeq m : ℕ) : ℝ) = _
      push_cast
      ring
    rw [hScaledDegEq] at hm ⊢
    have hBBound := hB (degreeSeq m) (Nat.cast_nonneg _) hm
    rw [rpow_bound_rewrite c κ e (degreeSeq m) (by linarith) hKappaPos (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_assoc]
    exact hD _ hBBound
  have hP : ∀ᶠ m in hyp, ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (x m i)) ∧
      ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
        IsModularCurveFamily (baseChangeGenerators generators6) a fiberTranslationCentralizer g z ∧ ModularFiniteness.jMap (z 0) = y := by
    filter_upwards [hEventuallyFiniteDim, hTripleSpec, hEventuallyVanish2, hEventuallyRel, hEventuallyCountLt] with m hfd hRect3 hgs hN hBounds2
    choose levelDet hXAux10 hIndexProp2 hOffDiag4 using hN
    have hX : (1 : ℝ) ≤ c * (scaledDegree m : ℝ) ^ (2 * κ) := by
      have hasDerivAt_weighted_term : 0 < degreeSeq m := Module.finrank_pos
      have hScaledPos : 0 < scaledDegree m := Nat.mul_pos (by omega) hasDerivAt_weighted_term
      have hM1 : (1 : ℝ) ≤ (scaledDegree m : ℝ) := by exact_mod_cast hScaledPos
      have h1 := Real.one_le_rpow hM1 (by linarith : (0 : ℝ) ≤ 2 * κ)
      nlinarith
    exact exists_conj_arc_of_counting K0 generators6 T fiberTranslationCentralizer a (1 / (8 * κ)) countConstant hCountEstimate (x m) hfd hRect3.2 hgs levelDet _ hX hXAux10
      (fun i hi => hIndexProp2 i hi) hOffDiag4 hBounds2
  have hex : ∀ m, ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (x m i)) ∧
      ((∃ y' : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y' = fun i => σ (x m i)) ∧
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          IsModularCurveFamily (baseChangeGenerators generators6) a fiberTranslationCentralizer g z ∧ ModularFiniteness.jMap (z 0) = y') →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          IsModularCurveFamily (baseChangeGenerators generators6) a fiberTranslationCentralizer g z ∧ ModularFiniteness.jMap (z 0) = y) := by
    intro m
    by_cases h : ∃ y' : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y' = fun i => σ (x m i)) ∧
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          IsModularCurveFamily (baseChangeGenerators generators6) a fiberTranslationCentralizer g z ∧ ModularFiniteness.jMap (z 0) = y'
    · obtain ⟨y', hWitnessSpec6, hy'⟩ := h
      exact ⟨y', hWitnessSpec6, fun _ => hy'⟩
    · exact ⟨x m, ⟨AlgHom.id K0 ℂ, rfl⟩, fun h' => absurd h' h⟩
  choose x' hSigmaExists hAlongExists using hex
  choose σ hσ using hSigmaExists
  have hXPrimeEq : x' = fun m i => σ m (x m i) := funext fun m => hσ m
  refine ⟨x', T, fiberTranslationCentralizer, a, generators6, fun m => ⟨σ m, hσ m⟩, ?_, ?_, hTCardLe, ?_, ?_⟩
  · rw [hXPrimeEq]
    exact (ModularFiniteness.Z.ComplexAutomorphisms2.conjugation_invariance_holds n K0 x r 0 σ).1 hXProp
  · rw [hXPrimeEq]
    exact germTrdeg_conj K0 σ x
  · intro F
    rw [hXPrimeEq, (ModularFiniteness.Z.ComplexAutomorphisms2.conjugation_invariance_holds n K0 x r 0 σ).2]
    exact hVanish37 F
  · filter_upwards [hP, hTripleSpec] with m hg hRect3
    obtain ⟨g, z, hgMem6, hz⟩ := hAlongExists m hg
    refine ⟨?_, g, z, hgMem6, hz⟩
    rw [hσ m]
    exact rectangle_map (σ m).toRingHom hRect3.2

theorem operator_anticommutators_holds : ModularFiniteness.Z.OperatorAnticommutators := ModularFiniteness.Z.arc_reduction_of_level_bounds ModularUnlikelyIntersections.G.uniform_level_bound_holds2 arc_reduction_holds

end

end ModularFiniteness.Z.ArcReductionAssembly
