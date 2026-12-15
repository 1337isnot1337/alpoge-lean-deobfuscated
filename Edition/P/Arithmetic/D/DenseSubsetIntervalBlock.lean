/- Reading edition
Partitions an interval into blocks of length J and controls the remainder to find a block
containing at least J/7 − 1 selected integers.
-/

module
public import P.Arithmetic.S.SquarefreeGapMomentReductions

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

namespace DenseSubintervalSelection

private lemma block_bounds_of_div_eq {J i y : ℕ} (hIndexJ : 0 < J) (hi : 1 ≤ i) (h : (i - 1) / J = y) :
    y * J < i ∧ i ≤ y * J + J := by
  subst h
  have h1 := Nat.div_mul_le_self (i - 1) J
  have h2 := Nat.lt_div_mul_add (a := i - 1) hIndexJ
  omega

private lemma card_lt_complete_blocks_card_add {J t : ℕ} (hIndexJ : 0 < J) (S : Finset ℕ)
    (hS : ∀ i ∈ S, 1 ≤ i ∧ i ≤ t) :
    S.card < (S.filter (fun i => i ≤ t / J * J)).card + J := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun i => i ≤ t / J * J)
  have hsub : S.filter (fun i => ¬ i ≤ t / J * J) ⊆ Finset.Ioc (t / J * J) t := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_Ioc]
    exact ⟨by omega, (hS i hi.1).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at hcard
  have h2 := Nat.lt_div_mul_add (a := t) hIndexJ
  omega

end DenseSubintervalSelection

open DenseSubintervalSelection in
theorem exists_dense_interval_block : DenseSubintervalSelection := by
  intro J t S hIndexJ hJt hS hcard
  have hJPos : 0 < J := hIndexJ
  set B := t / J with hBDef
  have hJB : J ≤ B := by
    rw [hBDef, Nat.le_div_iff_mul_le hJPos]
    nlinarith
  have hB0 : 0 < B := lt_of_lt_of_le hJPos hJB
  have hBJLe : B * J ≤ t := Nat.div_mul_le_self t J
  set S' := S.filter (fun i => i ≤ B * J) with hSumPrimeDef
  have hlt : S.card < S'.card + J := card_lt_complete_blocks_card_add hJPos S hS
  have hmaps : ∀ i ∈ S', (i - 1) / J ∈ Finset.range B := by
    intro i hi
    rw [hSumPrimeDef, Finset.mem_filter] at hi
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hJPos]
    have := (hS i hi.1).1
    omega
  have hRangeNonempty : (Finset.range B).Nonempty := Finset.nonempty_range_iff.mpr hB0.ne'
  have hmul : (Finset.range B).card • ((S'.card : ℝ) / B) ≤ (S'.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul]
    have hBPos14 : (0 : ℝ) < B := by exact_mod_cast hB0
    rw [mul_div_cancel₀ _ hBPos14.ne']
  obtain ⟨y, hy, hFiberCard⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hRangeNonempty hmul
  rw [Finset.mem_range] at hy
  refine ⟨y * J, ?_, ?_⟩
  · have : (y + 1) * J ≤ B * J := Nat.mul_le_mul_right J hy
    nlinarith
  · have hsub : S'.filter (fun i => (i - 1) / J = y) ⊆
        S.filter (fun i => y * J < i ∧ i ≤ y * J + J) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      have hiS : i ∈ S := (Finset.mem_filter.mp hi.1).1
      exact ⟨hiS, block_bounds_of_div_eq hJPos (hS i hiS).1 hi.2⟩
    have hle : ((S'.filter (fun i => (i - 1) / J = y)).card : ℝ) ≤
        ((S.filter (fun i => y * J < i ∧ i ≤ y * J + J)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    refine le_trans ?_ (le_trans hFiberCard hle)
    have hBPos14 : (0 : ℝ) < B := by exact_mod_cast hB0
    rw [le_div_iff₀ hBPos14]
    have hJBReal : (J : ℝ) ≤ B := by exact_mod_cast hJB
    have hBJReal : (B : ℝ) * J ≤ t := by exact_mod_cast hBJLe
    have hCardLtReal : (S.card : ℝ) < S'.card + J := by exact_mod_cast hlt
    have hMulExpand : ((J : ℝ) / 7 - 1) * B = (B * J) / 7 - B := by ring
    rw [hMulExpand]
    linarith

end ArithmeticCore.ExplicitTowerInstances
