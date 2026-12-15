import RationalAbc.Weights.DegreeBound

/-!
# The extra factor of the Witt level

Project 11, Q.M54411. The bound at index j is now (γ + j) pʲ. Addition
can be checked one truncation at a time using the earlier degree bound.
For products in characteristic p, write both inputs as sums of vectors
supported at one level each. Levels i and l produce a single term at i + l,
and the cross powers of p give exactly the required filtration index.

The same multiplication rule proves that raising a vector with first
coefficient 1 to pᵐ gives 1 after truncation at length m + 1.
-/

noncomputable section

namespace RationalAbcReading.WeightedCount.Support

-- Project 11 · Q.M54411 · lines 11–52 · adapted
-- Use ite_eq_left and ite_eq_right for the coefficient cases.
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : Filtration S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

namespace Digits

-- Shift [x] to level i by applying Verschiebung i times.
def digit (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] (i : ℕ) (x : S) : WittVector p S :=
  (⇑(WittVector.verschiebung (p := p) (R := S)))^[i] (WittVector.teichmuller p x)

theorem coeff_digit (i : ℕ) (x : S) (j : ℕ) : (digit p i x).coeff j = if j = i then x else 0 := by
  unfold digit
  rcases lt_trichotomy j i with h | h | h
  · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, ite_eq_right h.ne]
  · subst h
    have := WittVector.iterate_verschiebung_coeff (WittVector.teichmuller p x) j 0
    rw [zero_add] at this
    rw [this, ite_eq_left rfl, WittVector.teichmuller_coeff_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, j = (k + 1) + i := ⟨j - i - 1, by omega⟩
    rw [WittVector.iterate_verschiebung_coeff, ite_eq_right (by omega)]
    exact WittVector.teichmuller_coeff_pos (p := p) x (k + 1) (Nat.succ_pos k)

-- The digits have disjoint support, so there is no carry in the partial sum.
theorem coeff_sum_digits (a : WittVector p S) (k j : ℕ) :
    (∑ i ∈ Finset.range k, digit p i (a.coeff i)).coeff j = if j < k then a.coeff j else 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have hd : ∀ n, (∑ i ∈ Finset.range k, digit p i (a.coeff i)).coeff n = 0 ∨
        (digit p k (a.coeff k)).coeff n = 0 := by
      intro n
      rw [ih, coeff_digit]
      by_cases hn : n < k
      · right; rw [ite_eq_right (by omega)]
      · left; rw [ite_eq_right hn]
    rw [Finset.sum_range_succ, WittVector.coeff_add_of_disjoint (h := hd), ih, coeff_digit]
    rcases lt_trichotomy j k with h | h | h
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left (by omega), add_zero]
    · subst h; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), zero_add]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

theorem truncate_eq_sum_digits (a : WittVector p S) (m : ℕ) : WittVector.truncate (m + 1) a =
    WittVector.truncate (m + 1) (∑ i ∈ Finset.range (m + 1), digit p i (a.coeff i)) := by
  refine TruncatedWittVector.ext fun i => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, coeff_sum_digits, ite_eq_left i.isLt]

-- Project 11 · Q.M54411 · lines 54–80
theorem frobenius_iterate_teichmuller [CharP S p] (l : ℕ) (u : S) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[l] (WittVector.teichmuller p u) =
      WittVector.teichmuller p (u ^ p ^ l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, WittVector.frobenius_eq_map_frobenius,
      WittVector.map_teichmuller, frobenius_def, ← pow_mul, pow_succ]

-- In characteristic p, a level i digit times a level l digit lives at level i + l.
theorem digit_mul [CharP S p] (i l : ℕ) (u w : S) :
    digit p i u * digit p l w = digit p (i + l) (u ^ p ^ l * w ^ p ^ i) := by
  unfold digit
  rw [WittVector.iterate_verschiebung_mul, frobenius_iterate_teichmuller, frobenius_iterate_teichmuller, map_mul]

theorem levelBound_digit {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + i) * (p : ℤ) ^ i)) : LevelBound Φ γ m (digit p i x) := by
  intro j _
  rw [coeff_digit]
  split_ifs with h
  · subst h; exact hx
  · exact zero_mem _

theorem levelBound_of_truncate_eq (ha : LevelBound Φ γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : LevelBound Φ γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]; exact ha j hj

-- Project 11 · Q.M54411 · lines 82–113
def VanishesBelow (n : ℕ) (x : WittVector p S) : Prop := ∀ j < n, x.coeff j = 0

theorem VanishesBelow.mul [CharP S p] {i l : ℕ} {x y : WittVector p S} (hx : VanishesBelow i x) (hy : VanishesBelow l y) :
    VanishesBelow (i + l) (x * y) := by
  intro j hj
  have ex := WittVector.eq_iterate_verschiebung hx
  have ey := WittVector.eq_iterate_verschiebung hy
  rw [ex, ey, WittVector.iterate_verschiebung_mul]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

-- Each p-th power adds at least one initial zero to the difference from 1.
theorem unit_power_vanishes [CharP S p] (h : a.coeff 0 = 1) (k : ℕ) : VanishesBelow (k + 1) (a ^ p ^ k - 1) := by
  have hc : ∀ r : ℕ, WittVector.constantCoeff (a ^ r) = 1 := fun r => by
    rw [map_pow, show WittVector.constantCoeff a = 1 from h, one_pow]
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    show WittVector.constantCoeff (a ^ p ^ 0 - 1) = 0
    rw [map_sub, hc, map_one, sub_self]
  | succ k ih =>
    -- The constant coefficient of the geometric sum is p, which is zero in S.
    have hg : VanishesBelow 1 (∑ r ∈ Finset.range p, (a ^ p ^ k) ^ r) := by
      intro j hj
      obtain rfl : j = 0 := by omega
      show WittVector.constantCoeff _ = 0
      rw [map_sum]
      simp_rw [← pow_mul, hc]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, CharP.cast_eq_zero]
    have := VanishesBelow.mul ih hg
    rw [mul_geom_sum, ← pow_mul, ← pow_succ] at this
    exact this

end Digits

-- Project 11 · Q.M54411 · lines 115–138
-- Retain the original prime instance even for the two order comparisons.
theorem DegreeBound.toLevelBound {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
    {Φ : Filtration S} {γ : ℤ} {m : ℕ} {a : WittVector p S}
    (hm : Monotone Φ.F) (ha : DegreeBound Φ γ m a) : LevelBound Φ γ m a := fun j hj =>
  hm (by
    rw [add_mul]
    have : (0 : ℤ) ≤ (j : ℤ) * (p : ℤ) ^ j := by positivity
    linarith) (ha j hj)

theorem LevelBound.toDegreeBound {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]
    {Φ : Filtration S} {γ : ℤ} {m : ℕ} {a : WittVector p S}
    (hm : Monotone Φ.F) (ha : LevelBound Φ γ m a) : DegreeBound Φ (γ + m) m a := fun j hj =>
  hm (mul_le_mul_of_nonneg_right (by
    have : (j : ℤ) ≤ m := by exact_mod_cast hj
    linarith) (by positivity)) (ha j hj)

-- To control index j, use the uniform bound γ + j on just the first j + 1 coefficients.
theorem LevelBound.add (hm : Monotone Φ.F) (ha : LevelBound Φ γ m a) (hb : LevelBound Φ γ m b) :
    LevelBound Φ γ m (a + b) := by
  intro j hj
  have key : ∀ {c : WittVector p S}, LevelBound Φ γ m c → DegreeBound Φ (γ + j) j c := fun hc i hi =>
    hm (mul_le_mul_of_nonneg_right (by
      have : (i : ℤ) ≤ j := by exact_mod_cast hi
      linarith) (by positivity)) (hc i (hi.trans hj))
  exact (DegreeBound.add (key ha) (key hb)) j le_rfl

theorem LevelBound.sum (hm : Monotone Φ.F) {ι : Type*} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, LevelBound Φ γ m (c i)) : LevelBound Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => intro j _; rw [Finset.sum_empty, WittVector.zero_coeff]; exact zero_mem _
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact LevelBound.add hm (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

-- Project 11 · Q.M54411 · lines 139–170
-- Expand both factors in digits, multiply termwise and transfer back by truncation.
theorem LevelBound.mul [CharP S p] (hm : Monotone Φ.F) (ha : LevelBound Φ γ m a) (hb : LevelBound Φ δ m b) :
    LevelBound Φ (γ + δ) m (a * b) := by
  refine Digits.levelBound_of_truncate_eq (a := (∑ i ∈ Finset.range (m + 1), Digits.digit p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), Digits.digit p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine LevelBound.sum hm fun i hi => LevelBound.sum hm fun l hl => ?_
    rw [Digits.digit_mul]
    apply Digits.levelBound_digit
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    -- The two indices are (γ+i) pⁱ pˡ and (δ+l) pˡ pⁱ. Their sum is (γ+δ+i+l) p^(i+l).
    have h1 := Φ.pow (ha i hi') (p ^ l)
    have h2 := Φ.pow (hb l hl') (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast; ring
  · rw [map_mul, map_mul, ← Digits.truncate_eq_sum_digits, ← Digits.truncate_eq_sum_digits]

theorem LevelBound.pow [CharP S p] (hm : Monotone Φ.F) (ha : LevelBound Φ 0 m a) (r : ℕ) : LevelBound Φ 0 m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact DegreeBound.toLevelBound hm DegreeBound.one
  | succ r ih => rw [pow_succ]; simpa using LevelBound.mul hm ih ha
-- A matrix entry contributes level bound zero, so the vector keeps its bound.
theorem LevelBound.applyFrame [CharP S p] (hm : Monotone Φ.F) {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, LevelBound Φ γ m (z i)) (i : Fin n) :
    LevelBound Φ γ m (applyFrame B z i) := by
  simp only [RationalAbcReading.WeightedCount.Support.applyFrame, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact LevelBound.sum hm fun j _ => by
    simpa using LevelBound.mul hm ((DegreeBound.mapCoefficients hk (B i j)).toLevelBound hm) (hz j)

theorem truncate_unit_pow [CharP S p] (h : a.coeff 0 = 1) :
    WittVector.truncate (m + 1) (a ^ p ^ m) = 1 := by
  have hz := Digits.unit_power_vanishes h m
  have : WittVector.truncate (m + 1) (a ^ p ^ m - 1) = 0 :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, hz i i.isLt, TruncatedWittVector.coeff_zero]
  rwa [map_sub, map_one, sub_eq_zero] at this

end RationalAbcReading.WeightedCount.Support
