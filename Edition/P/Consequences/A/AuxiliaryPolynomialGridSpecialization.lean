/- Reading edition
Selects a finite grid avoiding prescribed points and specializes a nonzero polynomial
without vanishing to obtain auxiliary bounds with explicit parameter increases.
-/

module

public import P.Consequences.C.CrossRatioSmallHeightCover
public import P.Consequences.N.NormalizedNumberFieldHeights
public import Mathlib.Combinatorics.Nullstellensatz

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open NumberField Module Real StatementData ArithmeticResults.QuadraticModelGenusFormula ArithmeticResults.ConjugateSquareBounds

private lemma exists_nonzero_eval_on_grid {K : Type} [Field K] {k n : ℕ}
    (G : MvPolynomial (Fin k) K) (hG : G ≠ 0) (hIndexWeightEq : G.totalDegree ≤ n) (s : Finset K)
    (hs : n + 1 ≤ s.card) : ∃ x : Fin k → K, (∀ i, x i ∈ s) ∧ MvPolynomial.eval x G ≠ 0 := by
  by_contra! h
  refine hG (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset G (fun _ ↦ s) (fun i ↦ ?_) h)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le ((G.degreeOf_le_totalDegree i).trans hIndexWeightEq)) hs

private lemma exists_finset_avoiding_samples {K : Type} {M n : ℕ} (e : Fin M → K) (T : Set K)
    (hT : ((n + M : ℕ) : ℕ∞) < T.encard) :
    ∃ s : Finset K, n + 1 ≤ s.card ∧ ∀ x ∈ s, x ∈ T ∧ ∀ a, x ≠ e a := by
  classical
  obtain ⟨U, hUT, hU⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hT)
  obtain ⟨u, rfl⟩ := (Set.finite_of_encard_eq_coe (k := n + M + 1) hU).exists_finset_coe
  rw [Set.encard_coe_eq_coe_finsetCard] at hU
  have hu : u.card = n + M + 1 := by exact_mod_cast hU
  have hsub : (u.filter fun x ↦ ¬ ∀ a, x ≠ e a) ⊆ Finset.univ.image e := by
    intro x hx
    obtain ⟨-, hx⟩ := Finset.mem_filter.1 hx
    push Not at hx
    obtain ⟨a, rfl⟩ := hx
    exact Finset.mem_image_of_mem e (Finset.mem_univ a)
  have hNonzero := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_fin M).le)
  refine ⟨u.filter fun x ↦ ∀ a, x ≠ e a, ?_, fun x hx ↦ ?_⟩
  · have := Finset.card_filter_add_card_filter_not (s := u) fun x ↦ ∀ a, x ≠ e a
    omega
  · obtain ⟨hxu, hxe⟩ := Finset.mem_filter.1 hx
    exact ⟨hUT hxu, hxe⟩

theorem auxiliary_bounds_of_grid_specialization : DegreeAndConstantBoundReduction := by
  intro hL hWMem M d t n C hF K _ _ e e' T hd he heBound hT
  obtain ⟨G, hGNonneg, hDegreeEq, hGSpec17⟩ := hF K hd e he
  obtain ⟨s, hs, hSqrtBound⟩ := exists_finset_avoiding_samples e T hT
  obtain ⟨x, hxs, hGAtX⟩ := exists_nonzero_eval_on_grid G hGNonneg hDegreeEq s hs
  have hxe : ∀ i a, x i ≠ e a := fun i ↦ (hSqrtBound _ (hxs i)).2
  obtain ⟨hLLeft, hLRight⟩ := hL K M _ e e' x he heBound hxe
  have hGAtXSpec := hGSpec17 x hxe hGAtX
  have hb := hWMem K M e he
  have hb' := hWMem K M e' heBound
  rw [Finset.sum_sub_distrib] at hLLeft
  have hRootSumNonneg : 0 ≤ rootHeightSum e := Finset.sum_nonneg fun a _ ↦ ht_nonneg (e a)
  have hJ' : 0 ≤ rootHeightSum e' := Finset.sum_nonneg fun a _ ↦ ht_nonneg (e' a)
  have hD : 0 ≤ log |(discr K : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hOneLeD : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast finrank_pos
  have hDiscDivLe : log |(discr K : ℝ)| / d ≤ log |(discr K : ℝ)| := div_le_self hD hOneLeD
  set ε : ℝ := 1 / ((t : ℝ) + 1) with hε
  have htPos : (0 : ℝ) < t + 1 := by positivity
  have hε0 : 0 ≤ ε := by positivity
  have hEpsLeOne : ε ≤ 1 := by
    rw [hε, div_le_one htPos]
    linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  set X := rootHeightSum e + rootHeightSum e' + log |(discr K : ℝ)| with hX
  set B : ℝ := 4 * M ^ 2 + C with hB
  have hsum : ∑ i, (heightMinusMass e e' (x i) - ε * ht (x i)) ≤ (4 * M + 3) * X + B := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hεp := mul_le_mul_of_nonneg_left hLRight hε0
    have hEpsMulLe : ε * rootHeightSum e ≤ rootHeightSum e := mul_le_of_le_one_left hRootSumNonneg hEpsLeOne
    have hMDiscNonneg : 0 ≤ (M : ℝ) * log |(discr K : ℝ)| := mul_nonneg (Nat.cast_nonneg M) hD
    linarith
  have hk : (1 : ℝ) ≤ ((4 * M + 3) * (t + 1) : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hCountPos : (0 : ℝ) < ((4 * M + 3) * (t + 1) : ℕ) := zero_lt_one.trans_le hk
  have hSumConst : ∑ _i : Fin ((4 * M + 3) * (t + 1)),
      ((4 * M + 3) * X + B) / ((4 * M + 3) * (t + 1) : ℕ) = (4 * M + 3) * X + B := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hCountPos.ne']
  have hNonzero : (Finset.univ : Finset (Fin ((4 * M + 3) * (t + 1)))).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨0, by positivity⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le hNonzero (hsum.trans_eq hSumConst.symm)
  refine ⟨x i, (hSqrtBound _ (hxs i)).1, hxe i, ?_⟩
  have hEpsMulCount : ε * ((4 * M + 3) * (t + 1) : ℕ) = 4 * M + 3 := by
    rw [hε]
    push_cast
    field_simp
  have hBLeMul : B ≤ B * ((4 * M + 3) * (t + 1) : ℕ) := le_mul_of_one_le_right (by positivity) hk
  have hq : ((4 * M + 3) * X + B) / ((4 * M + 3) * (t + 1) : ℕ) ≤ ε * X + B := by
    rw [div_le_iff₀ hCountPos]
    have hExpand : (ε * X + B) * ((4 * M + 3) * (t + 1) : ℕ) =
        ε * ((4 * M + 3) * (t + 1) : ℕ) * X + B * ((4 * M + 3) * (t + 1) : ℕ) := by ring
    rw [hExpand, hEpsMulCount]
    linarith
  push_cast
  linarith

end ArithmeticResults.HyperellipticHeights
