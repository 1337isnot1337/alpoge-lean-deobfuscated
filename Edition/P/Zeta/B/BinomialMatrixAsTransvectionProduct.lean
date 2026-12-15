/- Reading edition
Factors the binomial matrix into adjacent transvections through truncated multichoose
matrices, giving an induction principle for properties stable under left multiplication by
transvections.
-/

module
public import P.Zeta.B.BinomialShellPointDefinitions

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.BinomialTransvectionFactor
open Matrix

variable {R : Type*} [CommRing R] (r : ℕ)

private def truncatedBinomialMatrix (x : R) (m : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => if (i : ℕ) ≤ l then ((Nat.multichoose (min m ((i : ℕ) + 1)) ((l : ℕ) - i) : ℕ) : R) *
    x ^ ((l : ℕ) - i) else 0

private def partialBinomialMatrix (x : R) (m j : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => if j ≤ (i : ℕ) then truncatedBinomialMatrix r x (m + 1) i l else truncatedBinomialMatrix r x m i l

private lemma truncated_binomial_zero (x : R) : truncatedBinomialMatrix r x 0 = 1 := by
  ext i l
  simp only [truncatedBinomialMatrix, Matrix.one_apply, Nat.zero_min]
  by_cases hIL : (i : ℕ) ≤ l
  · rw [if_pos hIL]
    rcases Nat.eq_or_lt_of_le hIL with h | h
    · have : i = l := Fin.ext h
      subst this
      simp
    · obtain ⟨k, hk⟩ : ∃ k, (l : ℕ) - i = k + 1 := ⟨(l : ℕ) - i - 1, by omega⟩
      have hNonzero : i ≠ l := fun h' => by subst h'; omega
      rw [hk, Nat.multichoose_zero_succ, if_neg hNonzero]
      simp
  · rw [if_neg hIL]
    have hNonzero : i ≠ l := fun h' => by subst h'; omega
    rw [if_neg hNonzero]

private lemma truncated_binomial_full (x : R) : truncatedBinomialMatrix r x (r + 1) = pascalShiftMatrix r x := by
  ext i l
  simp only [truncatedBinomialMatrix, pascalShiftMatrix]
  have hi : min (r + 1) ((i : ℕ) + 1) = (i : ℕ) + 1 := Nat.min_eq_right (by have := i.isLt; omega)
  rw [hi]
  by_cases hIL : (i : ℕ) ≤ l
  · rw [if_pos hIL, Nat.multichoose_eq]
    have h1 : (i : ℕ) + 1 + ((l : ℕ) - i) - 1 = l := by omega
    rw [h1, Nat.choose_symm hIL]
  · rw [if_neg hIL, Nat.choose_eq_zero_of_lt (by omega)]
    simp

private lemma partial_binomial_last (x : R) (m : ℕ) : partialBinomialMatrix r x m r = truncatedBinomialMatrix r x m := by
  ext i l
  simp only [partialBinomialMatrix]
  split_ifs with h
  · have hi : (i : ℕ) = r := by have := i.isLt; omega
    simp only [truncatedBinomialMatrix]
    by_cases hIL : (i : ℕ) ≤ l
    · have hl : (l : ℕ) - i = 0 := by have := l.isLt; omega
      simp [hIL, hl]
    · simp [hIL]
  · rfl

private lemma partial_binomial_at_level (x : R) (m : ℕ) : partialBinomialMatrix r x m m = truncatedBinomialMatrix r x (m + 1) := by
  ext i l
  simp only [partialBinomialMatrix]
  split_ifs with h
  · rfl
  · simp only [truncatedBinomialMatrix]
    have h1 : min m ((i : ℕ) + 1) = (i : ℕ) + 1 := by omega
    have h2 : min (m + 1) ((i : ℕ) + 1) = (i : ℕ) + 1 := by omega
    rw [h1, h2]

private lemma partial_binomial_transvection_step (x : R) (m : ℕ) (j : Fin r) (hMLeJ : m ≤ (j : ℕ)) :
    partialBinomialMatrix r x m j = transvection j.castSucc j.succ x * partialBinomialMatrix r x m ((j : ℕ) + 1) := by
  ext i l
  by_cases hij : i = j.castSucc
  · subst hij
    rw [Matrix.transvection_mul_apply_same]
    simp only [partialBinomialMatrix, Fin.val_castSucc, Fin.val_succ, le_refl, ↓reduceIte,
      show ¬ ((j : ℕ) + 1 ≤ j) from by omega, ↓reduceIte]
    simp only [truncatedBinomialMatrix, Fin.val_castSucc, Fin.val_succ]
    have e1 : min m ((j : ℕ) + 1) = m := by omega
    have e2 : min (m + 1) ((j : ℕ) + 1) = m + 1 := by omega
    have hMinEqMSucc : min (m + 1) ((j : ℕ) + 1 + 1) = m + 1 := by omega
    rw [e1, e2, hMinEqMSucc]
    by_cases hjl : (j : ℕ) ≤ l
    · rcases Nat.eq_or_lt_of_le hjl with h | h
      · have hn : ¬ ((j : ℕ) + 1 ≤ l) := by omega
        simp [← h]
      · have hn : (j : ℕ) + 1 ≤ l := by omega
        obtain ⟨k, hk⟩ : ∃ k, (l : ℕ) - j = k + 1 := ⟨(l : ℕ) - j - 1, by omega⟩
        have hk' : (l : ℕ) - ((j : ℕ) + 1) = k := by omega
        rw [if_pos hjl, if_pos hjl, if_pos hn, hk, hk', Nat.multichoose_succ_succ]
        push_cast
        ring
    · have hn : ¬ ((j : ℕ) + 1 ≤ l) := by omega
      simp [hjl, hn]
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hij]
    simp only [partialBinomialMatrix]
    have : ((j : ℕ) ≤ i) ↔ ((j : ℕ) + 1 ≤ i) := by
      constructor
      · intro h
        rcases Nat.eq_or_lt_of_le h with h' | h'
        · exact absurd (Fin.ext (by simp [h'])) hij
        · omega
      · intro h; omega
    by_cases h : (j : ℕ) + 1 ≤ i
    · rw [if_pos (this.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

theorem binomial_matrix_induction (Q : Matrix (Fin (r + 1)) (Fin (r + 1)) R → Prop) (h1 : Q 1)
    (hTransvectionMul : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (i : Fin r) (x : R),
      Q M → Q (transvection i.castSucc i.succ x * M)) (x : R) : Q (pascalShiftMatrix r x) := by
  have hStep22 : ∀ m, m ≤ r → Q (truncatedBinomialMatrix r x m) → Q (truncatedBinomialMatrix r x (m + 1)) := by
    intro m hInduction hm
    have key : ∀ d, m + d ≤ r → Q (partialBinomialMatrix r x m (r - d)) := by
      intro d
      induction d with
      | zero => intro _; simpa [partial_binomial_last] using hm
      | succ d ih =>
        intro hd
        have hlt : r - (d + 1) < r := by omega
        have hStep := partial_binomial_transvection_step r x m ⟨r - (d + 1), hlt⟩ (by simp; omega)
        have e : r - (d + 1) + 1 = r - d := by omega
        simp only at hStep
        rw [e] at hStep
        rw [hStep]
        exact hTransvectionMul _ _ x (ih (by omega))
    have := key (r - m) (by omega)
    rwa [show r - (r - m) = m by omega, partial_binomial_at_level] at this
  have hQUpToSucc : ∀ m, m ≤ r + 1 → Q (truncatedBinomialMatrix r x m) := by
    intro m
    induction m with
    | zero => intro _; rw [truncated_binomial_zero]; exact h1
    | succ m ih => intro hm; exact hStep22 m (by omega) (ih (by omega))
  rw [← truncated_binomial_full]
  exact hQUpToSucc (r + 1) le_rfl

end ZetaTheory.ProjectiveLineShells.BinomialTransvectionFactor
