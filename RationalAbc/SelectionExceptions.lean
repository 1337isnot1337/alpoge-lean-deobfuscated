import Mathlib.Data.ZMod.Units
import RationalAbc.WitnessSelection

/-!
# Keeping one prime outside all exceptional sets

Each condition may exclude a controlled number of primes. The
exception bounds add under conjunction, and for a list the cost
is proportional to the sum of the sizes. Prime divisors of a nonzero
integer M of absolute value at most exp(T) cost at most 2T.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

-- Project 11 · P.M58324 · lines 29–43
theorem primeFactor_count {u : ℤ} (h0 : u ≠ 0) {T : ℝ} (hu : (|u| : ℝ) ≤ Real.exp T) :
    (u.natAbs.primeFactors.card : ℝ) ≤ 2 * T := by
  have hpos : 0 < u.natAbs := Int.natAbs_pos.2 h0
  have hprod : ((∏ P ∈ u.natAbs.primeFactors, P : ℕ) : ℝ) ≤ Real.exp T := by
    refine le_trans (Nat.cast_le.2 (Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd _))) ?_
    rwa [Nat.cast_natAbs, Int.cast_abs]
  have hne : ∀ P ∈ u.natAbs.primeFactors, (P : ℝ) ≠ 0 := fun P hP => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hP).ne_zero
  have hlog : ∑ P ∈ u.natAbs.primeFactors, Real.log P ≤ T := by
    rw [← Real.log_prod hne, Real.log_le_iff_le_exp (lt_of_le_of_ne (by positivity) (Finset.prod_ne_zero_iff.2 hne).symm)]
    rwa [Nat.cast_prod] at hprod
  have hcard := Finset.card_nsmul_le_sum u.natAbs.primeFactors (fun P => Real.log P) (1 / 2)
    fun P hP => half_le_log_prime (Nat.prime_of_mem_primeFactors hP)
  rw [nsmul_eq_mul] at hcard
  linarith

-- Project 11 · P.M89334 · lines 7–102
def ExceptionMono : Prop := ∀ {A : ArithmeticData} {n : ℕ} (S : SizeWitness A n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.exceptAtMost m q → m ≤ m' → (∀ P ∈ S.primes, q P → q' P) →
  S.exceptAtMost m' q'

def ExceptionAnd : Prop := ∀ {A : ArithmeticData} {n : ℕ} (S : SizeWitness A n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.exceptAtMost m q → S.exceptAtMost m' q' →
  S.exceptAtMost (m + m') fun P => q P ∧ q' P

def ExceptionFamily : Prop := ∀ {A : ArithmeticData} {n : ℕ} (S : SizeWitness A n)
  {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.exceptAtMost m (r i)) →
  S.exceptAtMost (s.card * m) fun P => ∀ i ∈ s, r i P

def ExceptionExists : Prop := ∀ {A : ArithmeticData} {n : ℕ} (S : SizeWitness A n) (m : ℝ)
  (q : Nat.Primes → Prop), S.exceptAtMost m q → m < S.primes.card → ∃ P ∈ S.primes, q P

def ExceptionNone : Prop := ∀ {A : ArithmeticData} {n : ℕ} (S : SizeWitness A n)
  (q : Nat.Primes → Prop), (∀ P ∈ S.primes, q P) → S.exceptAtMost 0 q

def ExceptionLarge : Prop := ∀ {A : ArithmeticData} {n : ℕ} (S : SizeWitness A n)
  (f : Nat.Primes → ℝ) (T ε : ℝ), (∀ P, 0 ≤ f P) → 0 < ε →
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.exceptAtMost (2 * T / ε) fun P => f P ≤ ε

def ExceptionDivisor : Prop := ∀ {A : ArithmeticData} {n : ℕ} (S : SizeWitness A n) (u : ℤ)
  (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.exceptAtMost (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

theorem exception_mono : ExceptionMono := by
  rintro A n S m m' q q' ⟨B, hB, hq⟩ hm himp
  exact ⟨B, hB.trans hm, fun P hP hgood => himp P hP (hq P hP hgood)⟩

theorem exception_and : ExceptionAnd := by
  rintro A n S m m' q q' ⟨B, hB, hq⟩ ⟨B', hB', hq'⟩
  refine ⟨B ∪ B', ?_, fun P hP hgood => ?_⟩
  · have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := mod_cast Finset.card_union_le B B'
    linarith
  · rw [Finset.mem_union, not_or] at hgood
    exact ⟨hq P hP hgood.1, hq' P hP hgood.2⟩

theorem exception_family : ExceptionFamily := by
  intro A n S ι s m r h
  choose! B hB hr using h
  refine ⟨s.biUnion B, ?_, fun P hP hgood i hi =>
    hr i hi P hP fun hPi => hgood (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
  calc ((s.biUnion B).card : ℝ) ≤ ∑ i ∈ s, ((B i).card : ℝ) := mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
    _ = s.card * m := by rw [Finset.sum_const, nsmul_eq_mul]

theorem exception_exists : ExceptionExists := by
  rintro A n S m q ⟨B, hB, hq⟩ hm
  have hlt : B.card < S.primes.card := mod_cast hB.trans_lt hm
  obtain ⟨P, hP, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨P, hP, hq P hP hgood⟩

theorem exception_none : ExceptionNone :=
  fun _S _q h => ⟨∅, by simp, fun P hP _ => h P hP⟩

private theorem large_card (s : Finset Nat.Primes) (f : Nat.Primes → ℝ)
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ} (hε : 0 < ε)
    (h : ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) :
    ((s.filter fun P => ε < f P).card : ℝ) ≤ 2 * T / ε := by
  rw [le_div_iff₀ hε]
  have hsum : (s.filter fun P => ε < f P).card • (ε / 2) ≤
      ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) :=
    Finset.card_nsmul_le_sum _ _ _ fun P hP => by
      have := half_le_log_prime P.2
      have hP := (Finset.mem_filter.1 hP).2
      nlinarith
  have hsub : ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) ≤
      ∑ P ∈ s, f P * Real.log (P : ℕ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
      mul_nonneg (hf P) (Real.log_natCast_nonneg _)
  rw [nsmul_eq_mul] at hsum
  linarith

theorem exception_large : ExceptionLarge := by
  intro A n S f T ε hf hε hT
  exact ⟨S.primes.filter fun P => ε < f P,
    large_card S.primes f hf hε (hT S.primes),
    fun P hP hgood => not_lt.1 fun h => hgood (Finset.mem_filter.2 ⟨hP, h⟩)⟩

theorem exception_divisor : ExceptionDivisor := by
  intro A n S u T hu hu_size
  refine ⟨S.primes.filter fun P => ((P : ℕ) : ℤ) ∣ u, ?_, fun P hP hgood => ?_⟩
  · have hc : (S.primes.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u).card ≤
        u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_)
        fun _ _ _ _ h => Subtype.ext h
      exact Nat.mem_primeFactors.2 ⟨P.2, Int.natCast_dvd.1 (Finset.mem_filter.1 hP).2,
        Int.natAbs_ne_zero.2 hu⟩
    exact (Nat.cast_le.2 hc).trans (primeFactor_count hu hu_size)
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => hgood (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 P.2).coprime_iff_not_dvd.2 hnd).pow_left

variable {A : ArithmeticData} {n : ℕ}

-- Project 11 · P.M99090 · lines 129–146
theorem exception_list (S : SizeWitness A n) {α : Type} (sz : α → ℕ) (c : ℝ)
    (r : α → Nat.Primes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.exceptAtMost (sz x * c) (r x)) →
      S.exceptAtMost ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P := by
  intro l
  induction l with
  | nil =>
    intro _
    refine exception_mono S 0 _ _ _ (exception_none S (fun _ => True) fun _ _ => trivial) (by simp) ?_
    simp
  | cons x l ih =>
    intro hl
    refine exception_mono S _ _ _ _ (exception_and S _ _ _ _ (hl x List.mem_cons_self)
      (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))) (by simp [add_mul]) ?_
    rintro P - ⟨hx, hl⟩ y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hx, hl y hy]

end Selection

end RationalAbcReading.Preliminary
