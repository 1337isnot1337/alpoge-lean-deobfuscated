/- Reading edition
Clears rational denominators by their product, bounds the logarithmic heights of the
resulting integers and excludes primes at which all entries are integral.
-/

module
public import P.Arithmetic.W.WittIntegerSpecializationAssemblyPart2

@[expose] public section

open scoped BigOperators

namespace ArithmeticCore.UniformSelection.HasSmallRelation3

def commonDenominator3 {ι : Type} [Fintype ι] (t : ι → ℚ) : ℕ := ∏ l, (t l).den

def clearedNumerator {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) : ℤ :=
  (t l).num * ∏ l' ∈ Finset.univ.erase l, ((t l').den : ℤ)

def coordHeight {ι : Type} (t : ι → ℚ) (l : ι) : ℕ := max (t l).num.natAbs (t l).den

theorem log_height_factor_eq_log_height {ι : Type} (t : ι → ℚ) (l : ι) :
    Real.log (coordHeight t l : ℝ) = Height.logHeight₁ (t l) :=
  (Rat.logHeight₁_eq_log_max (t l)).symm

theorem integer_log_height_le_log3 (a : ℤ) (P : ℕ) (hP : 1 ≤ P) (h : a.natAbs ≤ P) :
    integerLogHeight a ≤ Real.log (P : ℝ) := by
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have ha : |(a : ℝ)| ≤ P := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hP' ha)

theorem logHeight_sum_le {ι : Type} [Fintype ι] (t : ι → ℚ) (B : ℝ)
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) :
    Real.log ((∏ l, coordHeight t l : ℕ) : ℝ) ≤ Fintype.card ι * B := by
  have hpos : ∀ l, (coordHeight t l : ℝ) ≠ 0 := fun l => by
    have : 1 ≤ coordHeight t l := le_trans (t l).den_pos (le_max_right _ _)
    positivity
  push_cast
  rw [Real.log_prod (fun l _ => hpos l)]
  calc ∑ l, Real.log (coordHeight t l : ℝ) ≤ ∑ _l : ι, B :=
        Finset.sum_le_sum fun l _ => (log_height_factor_eq_log_height t l).le.trans (hB l)
    _ = Fintype.card ι * B := by simp

theorem one_le_prod_denominators {ι : Type} [Fintype ι] (t : ι → ℚ) : 1 ≤ ∏ l, coordHeight t l :=
  Finset.one_le_prod' fun l _ => le_trans (t l).den_pos (le_max_right _ _)

theorem logHeight_sum_le2 {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) :
    (clearedNumerator t l : ℚ) = (commonDenominator3 t : ℤ) * t l := by
  rw [clearedNumerator, commonDenominator3]
  push_cast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  rw [← Rat.mul_den_eq_num (t l)]
  ring

theorem padicValRat_neg_of_dvd_den (q : ℕ) (hq : q.Prime) (r : ℚ) (h : q ∣ r.den) :
    padicValRat q r < 0 := by
  haveI := Fact.mk hq
  have hnum : ¬ (q : ℤ) ∣ r.num := by
    intro hn
    have h1 : q ∣ r.num.natAbs := Int.natCast_dvd.mp hn
    have h2 : q ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h1 h
    rw [r.reduced] at h2
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
  have h0 : padicValInt q r.num = 0 := padicValInt.eq_zero_of_not_dvd hnum
  have h3 : 1 ≤ padicValNat q r.den := one_le_padicValNat_of_dvd r.den_nz h
  rw [padicValRat, h0]
  omega

theorem common_denominator_bound2 : CommonDenominatorBound := by
  intro ι _ t B hB _
  classical
  refine ⟨(commonDenominator3 t : ℤ), clearedNumerator t, ?_, fun l => logHeight_sum_le2 t l, ?_, fun l => ?_, ?_⟩
  · have : 0 < commonDenominator3 t := Finset.prod_pos fun l _ => (t l).den_pos
    exact_mod_cast this
  · refine (integer_log_height_le_log3 _ _ (one_le_prod_denominators t) ?_).trans (logHeight_sum_le t B hB)
    rw [Int.natAbs_natCast, commonDenominator3]
    exact Finset.prod_le_prod' fun l _ => le_max_right _ _
  · refine (integer_log_height_le_log3 _ _ (one_le_prod_denominators t) ?_).trans (logHeight_sum_le t B hB)
    rw [clearedNumerator, Int.natAbs_mul, ← Nat.cast_prod, Int.natAbs_natCast,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact Nat.mul_le_mul (le_max_left _ _) (Finset.prod_le_prod' fun l' _ => le_max_right _ _)
  · intro q hq hqProp hqDvd
    have hDvdDenom : q ∣ commonDenominator3 t := by exact_mod_cast hqDvd
    rw [commonDenominator3] at hDvdDenom
    obtain ⟨l, -, hl⟩ := (Prime.dvd_finset_prod_iff hq.prime _).mp hDvdDenom
    exact absurd (hqProp l) (not_le.mpr (padicValRat_neg_of_dvd_den q hq (t l) hl))

end ArithmeticCore.UniformSelection.HasSmallRelation3
