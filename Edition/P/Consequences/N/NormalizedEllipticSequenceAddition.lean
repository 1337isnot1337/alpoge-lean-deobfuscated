/- Reading edition
Derives the elliptic addition identity from even and odd recurrences by simultaneous
induction and establishes it for normalized elliptic divisibility sequences over arbitrary
commutative rings.
-/

module
public import P.Consequences.D.DivisionPolynomialStatements

@[expose] public section

namespace ArithmeticResults

open MvPolynomial

theorem is_elliptic_sequence_of_addition {R : Type*} [CommRing R] (W : ℤ → R)
    (h : ∀ k l : ℤ, W (k + l) * W (k - l) =
      W (k + 1) * W (k - 1) * W l ^ 2 - W (l + 1) * W (l - 1) * W k ^ 2) :
    IsEllipticSequence W := by
  intro p q r
  simp only [IsEllipticNet.rel, add_zero]
  linear_combination W r ^ 2 * h p q - W q ^ 2 * h p r + W p ^ 2 * h q r

section Induction

variable {R : Type*} [CommRing R]

private def AdditionIdentity (W : ℤ → R) (k l : ℤ) : Prop :=
  W (k + l) * W (k - l) = W (k + 1) * W (k - 1) * W l ^ 2 - W (l + 1) * W (l - 1) * W k ^ 2

private def ShiftedAdditionIdentity (W : ℤ → R) (x y : ℤ) : Prop :=
  W 2 * (W (x + y + 1) * W (x - y)) =
    W (x + 2) * W (x - 1) * (W (y + 1) * W y) - W (x + 1) * W x * (W (y + 2) * W (y - 1))

private structure EllipticRecurrenceData (W : ℤ → R) : Prop where
  zero : W 0 = 0
  one : W 1 = 1
  neg : ∀ n, W (-n) = -W n
  even : ∀ m, W (2 * m) * W 2 =
    W (m - 1) ^ 2 * W m * W (m + 2) - W (m - 2) * W m * W (m + 1) ^ 2
  odd : ∀ m, W (2 * m + 1) = W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3

private lemma addition_neg_right_iff {W : ℤ → R} (hW : EllipticRecurrenceData W) (k l : ℤ) :
    AdditionIdentity W k (-l) ↔ AdditionIdentity W k l := by
  unfold AdditionIdentity
  rw [show k + -l = k - l by ring, show k - -l = k + l by ring, show -l + 1 = -(l - 1) by ring,
    show -l - 1 = -(l + 1) by ring, hW.neg, hW.neg, hW.neg]
  constructor <;> intro h <;> linear_combination h

private lemma addition_swap_iff {W : ℤ → R} (hW : EllipticRecurrenceData W) (k l : ℤ) :
    AdditionIdentity W l k ↔ AdditionIdentity W k l := by
  unfold AdditionIdentity
  rw [show l + k = k + l by ring, show l - k = -(k - l) by ring, hW.neg]
  constructor <;> intro h <;> linear_combination -h

private lemma shifted_addition_swap_iff {W : ℤ → R} (hW : EllipticRecurrenceData W) (x y : ℤ) :
    ShiftedAdditionIdentity W y x ↔ ShiftedAdditionIdentity W x y := by
  unfold ShiftedAdditionIdentity
  rw [show y + x + 1 = x + y + 1 by ring, show y - x = -(x - y) by ring, hW.neg]
  constructor <;> intro h <;> linear_combination -h

private lemma shifted_addition_reflect_right_iff {W : ℤ → R} (hW : EllipticRecurrenceData W) (x y : ℤ) :
    ShiftedAdditionIdentity W x (-1 - y) ↔ ShiftedAdditionIdentity W x y := by
  unfold ShiftedAdditionIdentity
  rw [show x + (-1 - y) + 1 = x - y by ring, show x - (-1 - y) = x + y + 1 by ring,
    show -1 - y + 1 = -y by ring, show -1 - y + 2 = -(y - 1) by ring,
    show -1 - y - 1 = -(y + 2) by ring, show -1 - y = -(y + 1) by ring,
    hW.neg, hW.neg, hW.neg, hW.neg]
  constructor <;> intro h <;> linear_combination h

private lemma addition_induction_step [IsDomain R] {W : ℤ → R} (hW : EllipticRecurrenceData W) (hb : W 2 ≠ 0)
    (n : ℕ)
    (ihEven : ∀ k l : ℤ, |k| + |l| < (n : ℤ) → AdditionIdentity W k l)
    (ihOdd : ∀ x y : ℤ, |2 * x + 1| + |2 * y + 1| < 2 * (n : ℤ) → ShiftedAdditionIdentity W x y)
    (k l : ℤ) (hl : 0 ≤ l) (hlk : l ≤ k) (hn : k + l ≤ n) : AdditionIdentity W k l := by
  have hm1 : W (-1) = -1 := by rw [hW.neg, hW.one]
  rcases (show l = 0 ∨ l = 1 ∨ k = l ∨ k = l + 1 ∨ k = l + 2 ∨
      (2 ≤ l ∧ l + 3 ≤ k) by omega) with
    h | h | h | h | h | ⟨h2, h3⟩
  · subst h; unfold AdditionIdentity
    ring_nf; simp only [hW.zero, hW.one, hm1, mul_one]; ring_nf
  · subst h; unfold AdditionIdentity
    ring_nf; simp only [hW.zero, hW.one, mul_zero, zero_mul]; ring_nf
  · subst h; unfold AdditionIdentity
    ring_nf; simp only [hW.zero, mul_zero]
  · subst h; unfold AdditionIdentity
    linear_combination (norm := ring_nf) hW.odd l + W (2 * l + 1) * hW.one
  · subst h; unfold AdditionIdentity
    linear_combination (norm := ring_nf) hW.even (l + 1)
  · rcases Int.even_or_odd (k + l) with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, k = m + n' ∧ l = m - n' :=
        ⟨j, j - l, by omega, by omega⟩
      have g1 := ihOdd m n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have g2 := ihOdd (m - 1) (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have hPrev := ihOdd m (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have hPrevM := ihOdd (m - 1) n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold ShiftedAdditionIdentity at g1 g2 hPrev hPrevM
      unfold AdditionIdentity
      apply mul_left_cancel₀ (pow_ne_zero 2 hb)
      linear_combination (norm := ring_nf) (W (2 * n') * W 2) * hW.even m +
        (W (m - 1) ^ 2 * W m * W (m + 2) - W (m - 2) * W m * W (m + 1) ^ 2) * hW.even n' -
        (W 2 * (W (m + n' - 1) * W (m - n'))) * g1 -
        (W (m + 2) * W (m - 1) * (W (n' + 1) * W n') -
          W (m + 1) * W m * (W (n' + 2) * W (n' - 1))) * g2 +
        (W 2 * (W (m + n') * W (m - n' - 1))) * hPrev +
        (W (m + 2) * W (m - 1) * (W (n' - 1 + 1) * W (n' - 1)) -
          W (m + 1) * W m * (W (n' - 1 + 2) * W (n' - 1 - 1))) * hPrevM
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, k = m + n' + 1 ∧ l = m - n' :=
        ⟨j, j - l, by omega, by omega⟩
      have e1 := ihEven (m + 1) (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e2 := ihEven m n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have ihStep3 := ihEven (m + 1) n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have ihShift := ihEven m (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold AdditionIdentity at e1 e2 ihStep3 ihShift ⊢
      linear_combination (norm := ring_nf) W (2 * n' + 1) * hW.odd m +
        (W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3) * hW.odd n' -
        (W (m + n') * W (m - n')) * e1 -
        (W (m + 1 + 1) * W (m + 1 - 1) * W (n' + 1) ^ 2 -
          W (n' + 1 + 1) * W (n' + 1 - 1) * W (m + 1) ^ 2) * e2 +
        (W (m + n' + 1) * W (m - n' - 1)) * ihStep3 +
        (W (m + 1 + 1) * W (m + 1 - 1) * W n' ^ 2 - W (n' + 1) * W (n' - 1) * W (m + 1) ^ 2) * ihShift

private lemma shifted_addition_induction_step {W : ℤ → R} (hW : EllipticRecurrenceData W) (n : ℕ)
    (ihEven : ∀ k l : ℤ, |k| + |l| < (n : ℤ) → AdditionIdentity W k l)
    (x y : ℤ) (hy : 0 ≤ y) (hyx : y ≤ x) (hn : x + y < n) : ShiftedAdditionIdentity W x y := by
  have hm1 : W (-1) = -1 := by rw [hW.neg, hW.one]
  rcases (show y = 0 ∨ y = 1 ∨ x = y ∨ x = y + 1 ∨ (2 ≤ y ∧ y + 2 ≤ x) by omega) with
    h | h | h | h | ⟨h2, h3⟩
  · subst h; unfold ShiftedAdditionIdentity
    ring_nf; simp only [hW.zero, hW.one, hm1, mul_zero, mul_one]; ring_nf
  · subst h; unfold ShiftedAdditionIdentity
    ring_nf; simp only [hW.zero, hW.one, mul_zero, mul_one]; ring_nf
  · subst h; unfold ShiftedAdditionIdentity
    ring_nf; simp only [hW.zero, mul_zero]
  · subst h; unfold ShiftedAdditionIdentity
    linear_combination (norm := ring_nf) hW.even (y + 1) + W 2 * W (2 * y + 2) * hW.one
  · rcases Int.even_or_odd (x + y) with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, x = m + n' ∧ y = m - n' :=
        ⟨j, j - y, by omega, by omega⟩
      have e1 := ihEven (m + 1) (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e2 := ihEven m (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have ihStep3 := ihEven m (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have ihShift := ihEven (m + 1) (n' - 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold AdditionIdentity at e1 e2 ihStep3 ihShift
      unfold ShiftedAdditionIdentity
      linear_combination (norm := ring_nf) (W 2 * W (2 * n')) * hW.odd m +
        (W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3) * hW.even n' -
        (W (m + n' - 1) * W (m - n' + 1)) * e1 -
        (W (m + 1 + 1) * W (m + 1 - 1) * W (n' + 1) ^ 2 -
          W (n' + 1 + 1) * W (n' + 1 - 1) * W (m + 1) ^ 2) * e2 +
        (W (m + n') * W (m - n' + 2)) * ihStep3 +
        (W (m + 1) * W (m - 1) * W (n' + 1) ^ 2 - W (n' + 1 + 1) * W (n' + 1 - 1) * W m ^ 2) * ihShift
    · obtain ⟨m, n', rfl, rfl⟩ : ∃ m n' : ℤ, x = m + n' + 1 ∧ y = m - n' :=
        ⟨j, j - y, by omega, by omega⟩
      have e1 := ihEven (m + 2) (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have e2 := ihEven m n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have ihStep3 := ihEven (m + 2) n' (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      have ihShift := ihEven m (n' + 1) (by
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega)
      unfold AdditionIdentity at e1 e2 ihStep3 ihShift
      unfold ShiftedAdditionIdentity
      linear_combination (norm := ring_nf) W (2 * n' + 1) * hW.even (m + 1) +
        (W (m + 1 - 1) ^ 2 * W (m + 1) * W (m + 1 + 2) -
          W (m + 1 - 2) * W (m + 1) * W (m + 1 + 1) ^ 2) * hW.odd n' -
        (W (m + n') * W (m - n')) * e1 -
        (W (m + 2 + 1) * W (m + 2 - 1) * W (n' + 1) ^ 2 -
          W (n' + 1 + 1) * W (n' + 1 - 1) * W (m + 2) ^ 2) * e2 +
        (W (m + n' + 1) * W (m - n' - 1)) * ihStep3 +
        (W (m + 2 + 1) * W (m + 2 - 1) * W n' ^ 2 - W (n' + 1) * W (n' - 1) * W (m + 2) ^ 2) * ihShift

private lemma addition_of_elliptic_recurrences [IsDomain R] {W : ℤ → R} (hW : EllipticRecurrenceData W) (hb : W 2 ≠ 0)
    (k l : ℤ) : AdditionIdentity W k l := by
  have key : ∀ n : ℕ, (∀ k l : ℤ, |k| + |l| < (n : ℤ) → AdditionIdentity W k l) ∧
      (∀ x y : ℤ, |2 * x + 1| + |2 * y + 1| < 2 * (n : ℤ) → ShiftedAdditionIdentity W x y) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun k l h ↦ ?_, fun x y h ↦ ?_⟩
      · have := abs_nonneg k; have := abs_nonneg l; push_cast at h; omega
      · have := abs_nonneg (2 * x + 1); have := abs_nonneg (2 * y + 1); push_cast at h; omega
    | succ n ih =>
      obtain ⟨ihEven, ihOdd⟩ := ih
      have hE : ∀ k l : ℤ, 0 ≤ l → l ≤ k → k + l ≤ (n : ℤ) → AdditionIdentity W k l :=
        fun k l h1 h2 h3 ↦ addition_induction_step hW hb n ihEven ihOdd k l h1 h2 h3
      have hO : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → x + y < (n : ℤ) → ShiftedAdditionIdentity W x y := by
        intro x y hx hy hs
        rcases le_total y x with h' | h'
        · exact shifted_addition_induction_step hW n ihEven x y hy h' hs
        · exact (shifted_addition_swap_iff hW _ _).mpr (shifted_addition_induction_step hW n ihEven y x hx h' (by omega))
      refine ⟨fun k l h ↦ ?_, fun x y h ↦ ?_⟩
      · have habs : AdditionIdentity W |k| |l| := by
          have := abs_nonneg k; have := abs_nonneg l
          rcases le_total |l| |k| with h' | h'
          · exact hE _ _ (abs_nonneg _) h' (by push_cast at h; omega)
          · exact (addition_swap_iff hW _ _).mpr (hE _ _ (abs_nonneg _) h' (by push_cast at h; omega))
        have hneg : ∀ a b, AdditionIdentity W (-a) b ↔ AdditionIdentity W a b := fun a b ↦ by
          rw [← addition_swap_iff hW, addition_neg_right_iff hW, addition_swap_iff hW]
        rcases le_or_gt 0 k with hk | hk <;> rcases le_or_gt 0 l with hl | hl
        · rwa [abs_of_nonneg hk, abs_of_nonneg hl] at habs
        · rwa [abs_of_nonneg hk, abs_of_neg hl, addition_neg_right_iff hW] at habs
        · rwa [abs_of_neg hk, abs_of_nonneg hl, hneg] at habs
        · rwa [abs_of_neg hk, abs_of_neg hl, hneg, addition_neg_right_iff hW] at habs
      · push_cast at h
        rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
        · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)] at h
          exact hO x y hx hy (by omega)
        · rw [abs_of_nonneg (by omega), abs_of_neg (by omega)] at h
          have := (shifted_addition_reflect_right_iff hW x (-1 - y)).mpr (hO x (-1 - y) hx (by omega) (by omega))
          rwa [show -1 - (-1 - y) = y by ring] at this
        · rw [abs_of_neg (by omega), abs_of_nonneg (by omega)] at h
          have := (shifted_addition_reflect_right_iff hW y (-1 - x)).mpr (hO y (-1 - x) hy (by omega) (by omega))
          rw [show -1 - (-1 - x) = x by ring] at this
          exact (shifted_addition_swap_iff hW _ _).mpr this
        · rw [abs_of_neg (by omega), abs_of_neg (by omega)] at h
          have := (shifted_addition_reflect_right_iff hW (-1 - x) (-1 - y)).mpr
            (hO (-1 - x) (-1 - y) (by omega) (by omega) (by omega))
          rw [show -1 - (-1 - y) = y by ring] at this
          have := (shifted_addition_reflect_right_iff hW y (-1 - x)).mpr ((shifted_addition_swap_iff hW _ _).mpr this)
          rw [show -1 - (-1 - x) = x by ring] at this
          exact (shifted_addition_swap_iff hW _ _).mpr this
  exact (key ((|k| + |l|).toNat + 1)).1 k l (by
    have := abs_nonneg k; have := abs_nonneg l; push_cast; omega)

end Induction

theorem normEDS_addition_identity {R : Type*} [CommRing R] (b c d : R) (k l : ℤ) :
    normEDS b c d (k + l) * normEDS b c d (k - l) =
      normEDS b c d (k + 1) * normEDS b c d (k - 1) * normEDS b c d l ^ 2 -
        normEDS b c d (l + 1) * normEDS b c d (l - 1) * normEDS b c d k ^ 2 := by
  have hU := addition_of_elliptic_recurrences (W := normEDS (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
    ⟨by simp, by simp, fun n ↦ by simp,
      fun m ↦ by rw [normEDS_two]; exact normEDS_even _ _ _ m,
      fun m ↦ normEDS_odd _ _ _ m⟩ (by rw [normEDS_two]; exact X_ne_zero 0) k l
  unfold AdditionIdentity at hU
  have := congrArg (aeval ![b, c, d]) hU
  simpa only [map_mul, map_sub, map_pow, map_normEDS, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using this

theorem normEDS_two_step_identity {R : Type*} [CommRing R] (b c d : R) (m : ℤ) :
    normEDS b c d (m + 2) * normEDS b c d (m - 2) =
      b ^ 2 * normEDS b c d (m + 1) * normEDS b c d (m - 1) - c * normEDS b c d m ^ 2 := by
  have h := normEDS_addition_identity b c d m 2
  rw [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, normEDS_two,
    normEDS_three, normEDS_one] at h
  linear_combination h

theorem normEDS_is_elliptic_sequence : NormEDSIsElliptic :=
  fun _ _ b c d ↦ is_elliptic_sequence_of_addition _ (normEDS_addition_identity b c d)

end ArithmeticResults
