/- Reading edition
Uses telescoping drop sums, an arithmetic series identity, and strict Riemann–Roch drops
at a point to bound the quadratic height coefficient by 4g(g−1) times a height parameter.
-/

import P.Arithmetic.H.HeightInequalityFramework
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Height

open Module

namespace GapSequenceBound

theorem sub_le_sum_of_successive_sub_le (d a : ℕ → ℝ) {k J : ℕ} (hkLeJ : k ≤ J) (h1 : ∀ j < k, d j - d (j + 1) ≤ a j)
    (h2 : ∀ j, d j - d (j + 1) ≤ 0) : d 0 - d J ≤ ∑ j ∈ Finset.range k, a j := by
  have e := Finset.sum_range_sub' d J
  rw [← Finset.sum_range_add_sum_Ico _ hkLeJ] at e
  have hA : ∑ j ∈ Finset.range k, (d j - d (j + 1)) ≤ ∑ j ∈ Finset.range k, a j :=
    Finset.sum_le_sum fun j hj => h1 j (Finset.mem_range.1 hj)
  have hB : ∑ j ∈ Finset.Ico k J, (d j - d (j + 1)) ≤ 0 := Finset.sum_nonpos fun j _ => h2 j
  linarith

theorem sum_range_add_nat_eq (n : ℝ) (k : ℕ) : ∑ j ∈ Finset.range k, (n + j) = k * n + k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem quadratic_coefficient_le {la twelveLambdaSubMeanDelta h g : ℝ}
    (H : ∀ m : ℕ, 1 ≤ m → la + ((m : ℝ) + 1) * m / 2 * twelveLambdaSubMeanDelta ≤ h * (g * m * ((2 * g - 2) * m - 1))) :
    twelveLambdaSubMeanDelta ≤ 4 * g * (g - 1) * h := by
  by_contra hlt
  rw [not_le] at hlt
  have hδ : 0 < twelveLambdaSubMeanDelta / 2 - 2 * g * (g - 1) * h := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((|twelveLambdaSubMeanDelta / 2 + h * g| + |la|) / (twelveLambdaSubMeanDelta / 2 - 2 * g * (g - 1) * h) + 1)
  have hq : 0 ≤ (|twelveLambdaSubMeanDelta / 2 + h * g| + |la|) / (twelveLambdaSubMeanDelta / 2 - 2 * g * (g - 1) * h) := by positivity
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hAbsBound : |twelveLambdaSubMeanDelta / 2 + h * g| + |la| < m * (twelveLambdaSubMeanDelta / 2 - 2 * g * (g - 1) * h) := by
    have := (div_lt_iff₀ hδ).1 (by linarith : (|twelveLambdaSubMeanDelta / 2 + h * g| + |la|) / (twelveLambdaSubMeanDelta / 2 - 2 * g * (g - 1) * h) < m)
    linarith
  have key := H m (by exact_mod_cast hm1)
  have h1 : -(m * (twelveLambdaSubMeanDelta / 2 + h * g)) ≤ m * |twelveLambdaSubMeanDelta / 2 + h * g| := by
    nlinarith [neg_le_abs (twelveLambdaSubMeanDelta / 2 + h * g)]
  have h2 : |la| ≤ m * |la| := by nlinarith [abs_nonneg la]
  have h3 : m * (|twelveLambdaSubMeanDelta / 2 + h * g| + |la|) < m * (m * (twelveLambdaSubMeanDelta / 2 - 2 * g * (g - 1) * h)) :=
    mul_lt_mul_of_pos_left hAbsBound (by linarith)
  nlinarith [neg_le_abs la]

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] {t : Ω}

theorem indexWeight_canonical_sub_single (X : Frame Ω F) (hK : canonicalDegree) (n j : ℤ) (x : Place5 Ω F) :
    (n • X.K + -Finsupp.single x j).indexWeight = n * (2 * genus2 Ω F - 2) - j := by
  rw [Divisor2.degree_add3, Divisor2.degree_neg2, Divisor2.degree_zsmul, hK Ω F X]
  simp [Divisor2.indexWeight, Finsupp.sum_single_index]
  ring

theorem bound15 (hStdFiltrationSpan : FunctionFieldInputs) (X : Frame Ω F) (x : Place5 Ω F) (n : ℤ) (j : ℕ)
    (hj : 2 * (genus2 Ω F : ℤ) ≤ n * (2 * genus2 Ω F - 2) - j) :
    X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ X.R n (-Finsupp.single x (j : ℤ)) := by
  intro heq
  have h := hStdFiltrationSpan.weightSpec2 Ω F (n • X.K + -Finsupp.single x (j : ℤ)) x
    (by rw [indexWeight_canonical_sub_single X hStdFiltrationSpan.degreeAdd]; exact hj)
  have e : n • X.K + -Finsupp.single x (j : ℤ) - Finsupp.single x 1 =
      n • X.K + -Finsupp.single x ((j : ℤ) + 1) := by
    rw [Finsupp.single_add]; abel
  rw [e] at h
  change riemannRochSpace2 Ω _ = riemannRochSpace2 Ω _ at heq
  rw [heq] at h
  omega

theorem degree_single_eq_zero_of_large (hStdFiltrationSpan : FunctionFieldInputs) (hSlopeBound2 : SlopeBoundAxioms) (hB : FunctionFieldBase L t) (C : WeightedCopyFamily L F t) {n : ℤ}
    (hGenFamily : HasGaloisOrthonormalBasis (C.ν n) (C.X.R n 0)) (x : Place5 Ω F) (J : ℕ)
    (hIndexJ : n * (2 * genus2 Ω F - 2) < J) : vanishingSpaceDegree C n (Finsupp.single x (J : ℤ)) = 0 := by
  have h0 : C.X.R n (-Finsupp.single x (J : ℤ)) = ⊥ := by
    show riemannRochSpace2 Ω (n • C.X.K + -Finsupp.single x (J : ℤ)) = ⊥
    exact hStdFiltrationSpan.weightGluing Ω F _ (by rw [indexWeight_canonical_sub_single C.X hStdFiltrationSpan.degreeAdd]; linarith)
  unfold vanishingSpaceDegree
  rw [h0]
  exact (hSlopeBound2 L Ω t hB F (C.ν n) (C.X.R n 0) 0 hGenFamily).1

end GapSequenceBound

open GapSequenceBound in
theorem quadratic_height_bound_holds : NonpositiveHeightStep := by
  intro hStdFiltrationSpan hHAux grid_ext_aux hSlopeBound2 hSU L Ω F _ _ _ _ _ _ t hB hg C x h hx hh
  apply quadratic_coefficient_le (la := C.la)
  intro m hm
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = m + 1 := ⟨_, rfl⟩
  have hn2 : (2 : ℤ) ≤ n := by omega
  have hGenFamily := (hHAux L Ω F t hB hg C n hn2).1
  have hDegreeProp := (grid_ext_aux L Ω F t hB hg C).2.2 n hn2
  have hg1 : (2 : ℤ) ≤ genus2 Ω F := by exact_mod_cast hg
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = 2 * ((genus2 Ω F : ℤ) - 1) * m - 1 :=
    ⟨_, Int.toNat_of_nonneg (by nlinarith)⟩
  have hJump : ∀ j : ℕ, C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ C.X.R n (-Finsupp.single x (j : ℤ)) →
      vanishingSpaceDegree C n (Finsupp.single x (j : ℤ)) - vanishingSpaceDegree C n (Finsupp.single x ((j : ℤ) + 1)) ≤ ((n : ℝ) + j) * h :=
    fun j hj => hSU L Ω F t hB hg C x h hx n hn2 j hj
  have hSumBound := sub_le_sum_of_successive_sub_le (fun j : ℕ => vanishingSpaceDegree C n (Finsupp.single x (j : ℤ))) (fun j => ((n : ℝ) + j) * h)
    (k := k) (J := k + 2 * genus2 Ω F) (by omega)
    (fun j hj => by
      have hj' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hj
      simpa using hJump j (bound15 hStdFiltrationSpan C.X x n j (by rw [hn]; nlinarith)))
    (fun j => by
      by_cases he : C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) = C.X.R n (-Finsupp.single x (j : ℤ))
      · simp only [vanishingSpaceDegree, Nat.cast_add, Nat.cast_one, he, sub_self, le_refl]
      · have hnj : (0 : ℝ) ≤ (n : ℝ) + j := by
          have : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
          positivity
        simpa using (hJump j he).trans (mul_nonpos_of_nonneg_of_nonpos hnj hh))
  have hApplyBound := degree_single_eq_zero_of_large hStdFiltrationSpan hSlopeBound2 hB C hGenFamily x (k + 2 * genus2 Ω F) (by push_cast; rw [hn]; nlinarith)
  simp only [Nat.cast_zero, Finsupp.single_zero] at hSumBound
  rw [hApplyBound, ← Finset.sum_mul, sum_range_add_nat_eq] at hSumBound
  have hDegreeZero : vanishingSpaceDegree C n 0 = avgLogCovolume (C.ν n) (C.X.R n 0) := by simp [vanishingSpaceDegree]
  rw [hDegreeZero, hDegreeProp] at hSumBound
  have hnR : (n : ℝ) = m + 1 := by rw [hn]; push_cast; ring
  have hkEq : (k : ℝ) = 2 * ((genus2 Ω F : ℝ) - 1) * m - 1 := by exact_mod_cast hk
  rw [hnR, hkEq] at hSumBound
  nlinarith [hSumBound]

end ArithmeticCore.ValuedFunctionFields.Height
