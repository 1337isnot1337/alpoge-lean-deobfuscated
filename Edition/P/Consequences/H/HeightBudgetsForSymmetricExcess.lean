/- Reading edition
Bounds summed heights of coordinates and pairwise differences, then combines a point
selection hypothesis with a local excess comparison to obtain the parameterized estimate.
-/

module

public import P.Consequences.S.SymmetricExcessReductionParameters
public import P.Consequences.N.NormalizedNumberFieldHeights

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open NumberField Module Real StatementData Height ArithmeticResults.QuadraticModelGenusFormula ArithmeticResults.ConjugateSquareBounds

variable {K : Type} [Field K] [NumberField K] {M : ℕ}

private lemma ht_sub_le_add_one (x y : K) : ht (x - y) ≤ ht x + ht y + 1 :=
  (ht_sub_le4 x y).trans (by linarith [log_two_lt_d9])

private lemma sum_ht_pair_differences_le (f : Fin M → K) :
    ∑ p : Fin M × Fin M, ht (f p.1 - f p.2) ≤ 2 * M * rootHeightSum f + M ^ 2 := by
  calc ∑ p : Fin M × Fin M, ht (f p.1 - f p.2)
      ≤ ∑ p : Fin M × Fin M, (ht (f p.1) + ht (f p.2) + 1) :=
        Finset.sum_le_sum fun p _ ↦ ht_sub_le_add_one _ _
    _ = 2 * M * rootHeightSum f + M ^ 2 := by
        simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
          rootHeightSum, ← Finset.mul_sum]
        ring

private lemma sum_ht_fixed_coordinates_le (e e' : Fin M → K) :
    ∑ j, ht (fixedCoordinates e e' j) ≤
      (2 * M + 1) * (rootHeightSum e + rootHeightSum e') + 2 * M ^ 2 := by
  simp only [fixedCoordinates, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h := sum_ht_pair_differences_le e
  have h' := sum_ht_pair_differences_le e'
  simp only [rootHeightSum] at h h' ⊢
  linarith

private lemma sum_ht_moving_coordinates_le (e : Fin M → K) (x : K) :
    ∑ l, ht (movingCoordinates e x l) ≤ (M + 1) * ht x + rootHeightSum e + M := by
  simp only [movingCoordinates, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.univ_unique, Finset.sum_singleton]
  calc ht x + ∑ a, ht (x - e a) ≤ ht x + ∑ a, (ht x + ht (e a) + 1) := by
        gcongr with a
        exact ht_sub_le_add_one _ _
    _ = (M + 1) * ht x + rootHeightSum e + M := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, rootHeightSum]
        ring

private lemma log_abs_discr_nonneg16 : 0 ≤ log |(discr K : ℝ)| :=
  log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

theorem excess_estimate_of_selection_and_bound : ExcessEstimateFromSelection := by
  intro hFiberSum hMono G M t hM hG K _ _ e e' T hK he hE2 hT
  have hComplexityLe : 2 * M ^ 2 + 3 * M + 2 ≤ excessComplexity M t := Nat.le_add_left _ _
  obtain ⟨x, hxMem, hx, hS⟩ :=
    hFiberSum G (excessComplexity M t) M K e e' T hG hComplexityLe (by rw [hK]; omega) hT
  refine ⟨x, hxMem, hx, ?_⟩
  have hE := hMono M K e e' x _ hM he hE2 hx hS
  have hLogHeightEq : ∀ y : K, logHeight₁ y = 2 * ht y := fun y ↦ by
    rw [ht, hK, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  simp only [hLogHeightEq, ← Finset.mul_sum, hK, Nat.cast_ofNat] at hE
  have hP := sum_ht_fixed_coordinates_le e e'
  have hQ := sum_ht_moving_coordinates_le e x
  set S := ht x + rootHeightSum e + rootHeightSum e'
  set A := ∑ j, ht (fixedCoordinates e e' j) + ∑ l, ht (movingCoordinates e x l)
  set L := log |(discr K : ℝ)|
  have hL : 0 ≤ L := log_abs_discr_nonneg16
  have hS0 : 0 ≤ S := by
    have := ht_nonneg x
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ ht_nonneg (e a)
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ ht_nonneg (e' a)
    simp only [S, rootHeightSum]
    linarith
  have hA : A ≤ (2 * M + 2) * S + (2 * M ^ 2 + M) := by
    have := ht_nonneg x
    have : 0 ≤ rootHeightSum e' := Finset.sum_nonneg fun a _ ↦ ht_nonneg (e' a)
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    nlinarith
  have hg : (excessComplexity M t : ℝ) = (2 * M + 2) * (t + 1) + (2 * M ^ 2 + 3 * M + 2) := by
    simp [excessComplexity]
  have htPos : (0 : ℝ) < t + 1 := by positivity
  have hg1 : (0 : ℝ) < excessComplexity M t + 1 := by positivity
  have h1 : A / (excessComplexity M t + 1) ≤ S / (t + 1) + 1 := by
    rw [div_le_iff₀ hg1]
    have hSt : S / (t + 1) * ((2 * M + 2) * (t + 1)) = (2 * M + 2) * S := by
      field_simp
    have : S / (t + 1) * ((2 * M + 2) * (t + 1)) ≤ S / (t + 1) * (excessComplexity M t + 1) :=
      mul_le_mul_of_nonneg_left (by rw [hg]; nlinarith) (by positivity)
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    nlinarith
  have h2 : L / (excessComplexity M t + 1) ≤ L / (t + 1) :=
    div_le_div_of_nonneg_left hL htPos (by rw [hg]; nlinarith [(M.cast_nonneg : (0 : ℝ) ≤ M)])
  have hsplit : 1 / ((excessComplexity M t : ℝ) + 1) * (2 * ∑ j, ht (fixedCoordinates e e' j) +
      2 * ∑ l, ht (movingCoordinates e x l)) = 2 * (A / (excessComplexity M t + 1)) := by
    simp only [A]; ring
  have hgoal : 1 / ((t : ℝ) + 1) * (ht x + rootHeightSum e + rootHeightSum e' + L) =
      S / (t + 1) + L / (t + 1) := by
    simp only [S]; ring
  have hGNonneg : (0 : ℝ) ≤ G (excessComplexity M t) := Nat.cast_nonneg _
  have hL' : 0 ≤ L / (t + 1) := div_nonneg hL htPos.le
  rw [hgoal]
  push_cast
  linarith

end ArithmeticResults.HyperellipticHeights
