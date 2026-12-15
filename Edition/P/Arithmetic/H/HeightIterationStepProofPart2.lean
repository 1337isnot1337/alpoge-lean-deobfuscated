/- Reading edition
Proves the height iteration step proposition by unpacking a weighted copy family
hypothesis and combining curve, degree, model and coefficient axioms at a chosen place.
-/

import P.Arithmetic.L.LeadingCoefficientFiltration

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Height

open Module Conjugation LeadingCoefficient
open scoped NNReal Classical

theorem point_height_increment_bound : PointHeightIncrementCriterion := by
  intro hC hA hB hBound2 hL L Ω F _ _ _ _ _ _ t ht hg C x h hh E hE
  obtain ⟨μ, hμ, hMuSpec, rfl⟩ := hh
  have hM := hA.mean L Ω t ht
  have hDegree := hA.degree L Ω t ht F F F
  have hg2 : (2 : ℤ) ≤ genus2 Ω F := by exact_mod_cast hg
  have hExNonneg : 0 ≤ E x := Finsupp.le_def.mp hE x
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = 2 + E.indexWeight.natAbs + 2 * genus2 Ω F := ⟨_, rfl⟩
  have hDegBound : ∀ m ≥ N, 2 * (genus2 Ω F : ℤ) ≤ (m • C.X.K + -E).indexWeight := by
    intro m hm
    rw [Divisor2.degree_add3, Divisor2.degree_zsmul, Divisor2.degree_neg2, hC.degreeAdd Ω F C.X]
    have : E.indexWeight ≤ (E.indexWeight.natAbs : ℤ) := Int.le_natAbs
    nlinarith
  choose u hu hl using fun r : ℕ => exists_leading_coeff_ne_zero hC hBound2 C.X x (N + r) E (hDegBound _ (by omega))
  refine ⟨∑ r ∈ Finset.range 3, |((N + r : ℤ) : ℝ) * mean2 (fun b => size2 (μ b)) - vectorDegree (C.ν (N + r)) (u r)|,
    N, fun n hn => ?_⟩
  obtain ⟨r, j, hr, rfl⟩ : ∃ r j : ℕ, r < 3 ∧ n = N + r + 3 * j :=
    ⟨((n - N) % 3).toNat, ((n - N) / 3).toNat, by omega, by omega⟩
  have hc : ((N + r : ℤ) : ℝ) * mean2 (fun b => size2 (μ b)) - vectorDegree (C.ν (N + r)) (u r) ≤
      ∑ r ∈ Finset.range 3, |((N + r : ℤ) : ℝ) * mean2 (fun b => size2 (μ b)) - vectorDegree (C.ν (N + r)) (u r)| :=
    (le_abs_self _).trans (Finset.single_le_sum
      (f := fun r : ℕ => |((N + r : ℤ) : ℝ) * mean2 (fun b => size2 (μ b)) - vectorDegree (C.ν (N + r)) (u r)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hr))
  have hUpper := hu r
  have hLower := hl r
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = N + r := ⟨_, rfl⟩
  rw [← hm] at hc hUpper hLower ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = differentialCoeff C.X m x.uniformizer5 x (E x) (u r) := ⟨_, rfl⟩
  rw [← ha] at hLower
  have hMTwo : 2 ≤ m := by omega
  have hu0 : u r ∈ C.X.R m 0 := R_neg_le_R_zero hC C.X m hE hUpper
  obtain ⟨lm, hlm⟩ := exists_linear_leading_coeff hC hBound2 C.X x m (E x)
  have huNonzero : u r ≠ 0 := fun h0 => hLower (by rw [ha, ← hlm, h0, map_zero])
  have hμ0 : ∀ b, μ b ≠ 0 := fun b hb => by
    obtain ⟨s, -, -, hs⟩ := (hμ b).unit
    rw [hb] at hs
    simp at hs
  have hba : ∀ b : NormalizedPlace L t, b.1 a ≠ 0 := fun b => (map_ne_zero b.1).mpr hLower
  have hNuNonzero : ∀ b, C.ν m b (u r) ≠ 0 := by
    intro b h0
    have hUpperBound := (hμ b).upper m (by omega) (E x).toNat (u r) hu0 (by
      rw [Int.toNat_of_nonneg hExNonneg]
      exact (upperTail_congr (by simp; ring)).mp (((mem_section_space_iff hC C.X m (-E) (u r)).mp hUpper) x))
    rw [Int.toNat_of_nonneg hExNonneg, ← ha] at hUpperBound
    change _ ≤ C.ν m b (u r) at hUpperBound
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at hUpperBound
    rcases hUpperBound with h1 | h1
    · exact hba b h1
    · exact zpow_ne_zero _ (hμ0 b) h1
  obtain ⟨φ, hφ⟩ : ∃ φ : NormalizedPlace L t → ℝ≥0, φ = fun b => C.ν m b (u r) * (μ b ^ 3) ^ j * (b.1 a)⁻¹ :=
    ⟨_, rfl⟩
  have hPhiNonzero : ∀ b, φ b ≠ 0 := fun b => by
    rw [hφ]
    exact mul_ne_zero (mul_ne_zero (hNuNonzero b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b)))) (inv_ne_zero (hba b))
  have hDimEq12 : (fun b => size2 (φ b)) =
      fun b => size2 (C.ν m b (u r)) + (3 * j : ℝ) * size2 (μ b) + (-1) * size2 (b.1 a) := by
    funext b
    rw [hφ, neg_log_mul (mul_ne_zero (hNuNonzero b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b)))) (inv_ne_zero (hba b)),
      neg_log_mul (hNuNonzero b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b))), neg_log_pow, neg_log_pow, neg_log_inv]
    push_cast
    ring
  have hMeanLine : IsAdmissiblePlaceFunction fun b => size2 (C.ν m b (u r)) :=
    (hDegree.line (C.ν m) (C.X.R m 0) (u r) (hB L Ω F t ht hg C m hMTwo).1 hu0 huNonzero).1
  have hProduct := (hM.product a hLower).1
  have sM : IsAdmissiblePlaceFunction ((3 * j : ℝ) • fun b : NormalizedPlace L t => size2 (μ b)) :=
    hM.map₂ (fun p _ => (3 * j : ℝ) * p) _ _ (by simp) hMuSpec hMuSpec
  have hNegSteps : IsAdmissiblePlaceFunction ((-1 : ℝ) • fun b : NormalizedPlace L t => size2 (b.1 a)) :=
    hM.map₂ (fun p _ => (-1) * p) _ _ (by simp) hProduct hProduct
  have hSumSteps : IsAdmissiblePlaceFunction ((fun b => size2 (C.ν m b (u r))) + (3 * j : ℝ) • fun b : NormalizedPlace L t => size2 (μ b)) :=
    hM.map₂ (· + ·) _ _ (by simp) hMeanLine sM
  have hDecomp : (fun b => size2 (φ b)) = ((fun b => size2 (C.ν m b (u r))) + (3 * j : ℝ) • fun b : NormalizedPlace L t => size2 (μ b)) +
      (-1 : ℝ) • fun b : NormalizedPlace L t => size2 (b.1 a) := by
    rw [hDimEq12]
    funext b
    simp [smul_eq_mul]
  have hPhiMean : IsAdmissiblePlaceFunction fun b => size2 (φ b) := by
    rw [hDecomp]
    exact hM.map₂ (· + ·) _ _ (by simp) hSumSteps hNegSteps
  have hMeanEq : mean2 (fun b => size2 (φ b)) = vectorDegree (C.ν m) (u r) + (3 * j : ℝ) * mean2 (fun b => size2 (μ b)) := by
    rw [hDecomp, hM.linear2.add _ _ hSumSteps hNegSteps, hM.linear2.add _ _ hMeanLine sM, hM.linear2.smul _ _ hMuSpec,
      hM.linear2.smul _ _ hProduct, (hM.product a hLower).2]
    simp [vectorDegree]
  obtain ⟨l, hlq⟩ := exists_linear_leading_coeff hC hBound2 C.X x (m + 3 * j) (E x)
  have hRMem6 : ∀ b : NormalizedPlace L t, ∀ n ≥ (2 : ℤ), ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R 3 0,
      C.ν (n + 3) b (q * q') ≤ C.ν n b q * C.ν 3 b q' := fun b n hn q hq q' hq' =>
    ((hB L Ω F t ht hg C n hn).2.2.2.2 3 (by norm_num) b q hq q' hq').1
  have hwit : ∀ b : NormalizedPlace L t, ∃ v ∈ C.X.R (m + 3 * j) (-E), l v ≠ 0 ∧
      C.ν (m + 3 * j) b v ≤ b.1 (l v) * φ b := by
    intro b
    obtain ⟨s, hs, hs1, hsμ⟩ := (hμ b).unit
    obtain ⟨hMem, hBound, hEq⟩ := jet_and_norm_mul_pow hC hBound2 C.X x (fun n q => C.ν n b q) (hRMem6 b) hMTwo hE hUpper hs j
    rw [← ha] at hBound
    have hcs : b.1 (differentialCoeff C.X 3 x.uniformizer5 x 0 s) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hsμ
      exact zero_ne_one hsμ
    refine ⟨u r * s ^ j, hMem, ?_, ?_⟩
    · rw [hlq, hBound]
      exact mul_ne_zero hLower (pow_ne_zero _ fun h0 => hcs (by rw [h0, map_zero]))
    · rw [hlq, hBound]
      have e1 : b.1 a * (b.1 a)⁻¹ = 1 := mul_inv_cancel₀ (hba b)
      calc C.ν (m + 3 * j) b (u r * s ^ j) ≤ C.ν m b (u r) * C.ν 3 b s ^ j := hEq
        _ ≤ C.ν m b (u r) := mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hs1)
        _ = C.ν m b (u r) * (b.1 (differentialCoeff C.X 3 x.uniformizer5 x 0 s) * μ b ^ 3) ^ j * (b.1 a * (b.1 a)⁻¹) := by
          rw [hsμ, one_pow, mul_one, e1, mul_one]
        _ = b.1 (a * differentialCoeff C.X 3 x.uniformizer5 x 0 s ^ j) * φ b := by
          rw [hφ, map_mul, map_pow]
          ring
  have hDiff13 := hDegree.sub (C.ν (m + 3 * j)) _ _ (hB L Ω F t ht hg C (m + 3 * j) (by omega)).1 (R_neg_le_R_zero hC C.X _ hE)
  have hex : ∃ v ∈ C.X.R (m + 3 * j) (-E), l v ≠ 0 := by
    obtain ⟨v, hvMem, hv'⟩ := exists_leading_coeff_ne_zero hC hBound2 C.X x (m + 3 * j) E (hDegBound _ (by omega))
    exact ⟨v, hvMem, by rw [hlq]; exact hv'⟩
  have key := ((hL L Ω t ht F (C.ν (m + 3 * j)) _ l φ hDiff13 hex hPhiNonzero).2 hPhiMean).2 hwit
  have hKerEq : C.X.R (m + 3 * j) (-E) ⊓ LinearMap.ker l = C.X.R (m + 3 * j) (-(E + Finsupp.single x 1)) := by
    ext q
    rw [Submodule.mem_inf, LinearMap.mem_ker, hlq, mem_R_add_single_iff_leading_zero hC hBound2]
  rw [hKerEq, hMeanEq] at key
  unfold vanishingSpaceDegree
  push_cast at hc ⊢
  linarith

end ArithmeticCore.ValuedFunctionFields.Height
