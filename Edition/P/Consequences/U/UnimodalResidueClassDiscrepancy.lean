/- Reading edition
Splits a nonnegative unimodal weight bounded by M into monotone pieces to bound the
discrepancy of each residue class sum from its average by 4M.
-/

module

public import P.Consequences.L.LatticeCountsAndLocalDensityStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open Finset

private noncomputable def centeredResidueIndicator (m : ℕ) (a A : ℤ) : ℝ :=
  (if A ≡ a [ZMOD m] then 1 else 0) - 1 / (m : ℝ)

private theorem centered_residue_interval_sum_le {m : ℕ} (hm : 1 ≤ m) (a p q : ℤ) :
    |∑ A ∈ Icc p q, centeredResidueIndicator m a A| ≤ 1 := by
  unfold centeredResidueIndicator
  rcases lt_or_ge q p with hqp | hpq
  · simp [Icc_eq_empty_of_lt hqp]
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hcard := Int.Ico_filter_modEq_card p (q + 1) hm' a
  rw [Ico_add_one_right_eq_Icc] at hcard
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hceil : ⌈((p : ℚ) - a) / m⌉ ≤ ⌈((q : ℚ) + 1 - a) / m⌉ :=
    Int.ceil_mono (by gcongr; linarith)
  have hN : ((#{A ∈ Icc p q | A ≡ a [ZMOD m]} : ℕ) : ℤ) =
      ⌈((q : ℚ) + 1 - a) / m⌉ - ⌈((p : ℚ) - a) / m⌉ := by
    rw [hcard]
    push_cast
    exact max_eq_left (sub_nonneg.2 hceil)
  have hCountEq : ((#{A ∈ Icc p q | A ≡ a [ZMOD m]} : ℕ) : ℚ) =
      ⌈((q : ℚ) + 1 - a) / m⌉ - ⌈((p : ℚ) - a) / m⌉ := by
    exact_mod_cast hN
  have hlen : ((q : ℚ) + 1 - a) / m - ((p : ℚ) - a) / m = ((q : ℚ) + 1 - p) / m := by ring
  have hQ : |((#{A ∈ Icc p q | A ≡ a [ZMOD m]} : ℕ) : ℚ) - ((q : ℚ) + 1 - p) / m| ≤ 1 := by
    rw [hCountEq, abs_le]
    constructor <;> linarith [Int.le_ceil (((q : ℚ) + 1 - a) / m),
      Int.ceil_lt_add_one (((q : ℚ) + 1 - a) / m), Int.le_ceil (((p : ℚ) - a) / m),
      Int.ceil_lt_add_one (((p : ℚ) - a) / m)]
  have hR := (Rat.cast_le (K := ℝ)).2 hQ
  push_cast at hR
  have hToNat : ((q + 1 - p).toNat : ℝ) = (q : ℝ) + 1 - p := by
    have : ((q + 1 - p).toNat : ℤ) = q + 1 - p := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [sum_sub_distrib, sum_boole, sum_const, Int.card_Icc, nsmul_eq_mul]
  convert hR using 2
  rw [hToNat]
  ring

private theorem monotone_weighted_sum_le {f h : ℤ → ℝ} {M : ℝ}
    (hf : ∀ A, 0 ≤ f A ∧ f A ≤ M) (hh : ∀ p q, |∑ A ∈ Icc p q, h A| ≤ 1) {l r : ℤ}
    (hmono : ∀ A B, l ≤ A → A ≤ B → B ≤ r → f A ≤ f B) :
    |∑ A ∈ Icc l r, f A * h A| ≤ 2 * M := by
  rcases lt_or_ge r l with hRLtL | hlr
  · simp only [Icc_eq_empty_of_lt hRLtL, sum_empty, abs_zero]
    linarith [hf l]
  have key : ∀ n, l ≤ n → n ≤ r →
      |∑ A ∈ Icc l n, f A * h A - f n * ∑ A ∈ Icc l n, h A| ≤ f n - f l := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => simp
    | succ n hn ih =>
      intro hnr
      have hDiffNonneg := sub_nonneg.2 (hmono n (n + 1) hn (by omega) hnr)
      have hIH := ih (by omega)
      have hAbsLe19 : |(f (n + 1) - f n) * ∑ A ∈ Icc l n, h A| ≤ f (n + 1) - f n := by
        rw [abs_mul, abs_of_nonneg hDiffNonneg]
        exact mul_le_of_le_one_right hDiffNonneg (hh l n)
      rw [← insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by rw [mem_Icc]; omega),
        sum_insert (by rw [mem_Icc]; omega)]
      rw [abs_le] at hIH hAbsLe19 ⊢
      constructor <;> linarith
  have hr := key r hlr le_rfl
  have hLast : |f r * ∑ A ∈ Icc l r, h A| ≤ f r := by
    rw [abs_mul, abs_of_nonneg (hf r).1]
    exact mul_le_of_le_one_right (hf r).1 (hh l r)
  rw [abs_le] at hr hLast ⊢
  constructor <;> linarith [hf l, hf r]

private theorem sum_neg_interval (F : ℤ → ℝ) (p q : ℤ) :
    ∑ A ∈ Icc p q, F (-A) = ∑ A ∈ Icc (-q) (-p), F A :=
  sum_nbij' (fun A ↦ -A) (fun A ↦ -A)
    (fun A hA ↦ by simp only [mem_Icc] at hA ⊢; omega)
    (fun A hA ↦ by simp only [mem_Icc] at hA ⊢; omega)
    (fun A _ ↦ neg_neg A) (fun A _ ↦ neg_neg A) fun _ _ ↦ rfl

private theorem antitone_weighted_sum_le {f h : ℤ → ℝ} {M : ℝ}
    (hf : ∀ A, 0 ≤ f A ∧ f A ≤ M) (hh : ∀ p q, |∑ A ∈ Icc p q, h A| ≤ 1) {l r : ℤ}
    (hanti : ∀ A B, l ≤ A → A ≤ B → B ≤ r → f B ≤ f A) :
    |∑ A ∈ Icc l r, f A * h A| ≤ 2 * M := by
  have hrefl := sum_neg_interval (fun A ↦ f A * h A) (-r) (-l)
  simp only [neg_neg] at hrefl
  rw [← hrefl]
  refine monotone_weighted_sum_le (f := fun A ↦ f (-A)) (h := fun A ↦ h (-A))
    (fun A ↦ hf (-A)) (fun p q ↦ ?_) fun A B hA hAB hB ↦
      hanti (-B) (-A) (by omega) (by omega) (by omega)
  simp only [sum_neg_interval h]
  exact hh _ _

theorem unimodal_residue_sum_bound : UnimodalResidueSumBound := by
  intro g M c hg hAbsLe19 hgMono m hm a l r
  have hsum : ∑ A ∈ Icc l r with A ≡ a [ZMOD m], g A - (∑ A ∈ Icc l r, g A) / m =
      ∑ A ∈ Icc l r, g A * centeredResidueIndicator m a A := by
    rw [sum_filter, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun A _ ↦ ?_
    unfold centeredResidueIndicator
    split_ifs <;> ring
  have hFilterLe : (Icc l r).filter (· ≤ ⌊c⌋) = Icc l (min r ⌊c⌋) := by
    ext A
    simp only [mem_filter, mem_Icc]
    omega
  have hFilterGt : (Icc l r).filter (fun A ↦ ¬A ≤ ⌊c⌋) = Icc (max l (⌊c⌋ + 1)) r := by
    ext A
    simp only [mem_filter, mem_Icc]
    omega
  have hsplit : ∑ A ∈ Icc l r, g A * centeredResidueIndicator m a A =
      ∑ A ∈ Icc l (min r ⌊c⌋), g A * centeredResidueIndicator m a A +
        ∑ A ∈ Icc (max l (⌊c⌋ + 1)) r, g A * centeredResidueIndicator m a A := by
    rw [← sum_filter_add_sum_filter_not (Icc l r) (· ≤ ⌊c⌋), hFilterLe, hFilterGt]
  have hh := centered_residue_interval_sum_le hm a
  have hgBounds : ∀ A : ℤ, 0 ≤ g A ∧ g A ≤ M := fun A ↦ hg A
  have h1 := monotone_weighted_sum_le (f := fun A : ℤ ↦ g A) hgBounds hh
    (l := l) (r := min r ⌊c⌋) fun A B _ hAB hB ↦
      hAbsLe19 (Set.mem_Iic.2 (Int.le_floor.1 (by omega))) (Set.mem_Iic.2 (Int.le_floor.1 (by omega)))
        (by exact_mod_cast hAB)
  have h2 := antitone_weighted_sum_le (f := fun A : ℤ ↦ g A) hgBounds hh
    (l := max l (⌊c⌋ + 1)) (r := r) fun A B hA hAB _ ↦
      hgMono (Set.mem_Ici.2 (Int.floor_lt.1 (by omega)).le)
        (Set.mem_Ici.2 (Int.floor_lt.1 (by omega)).le) (by exact_mod_cast hAB)
  rw [hsum, hsplit]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

end ArithmeticResults.ConductorCount2
