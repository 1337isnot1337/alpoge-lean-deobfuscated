/- Reading edition
Combines logarithmic coefficient and evaluation estimates with radical height and
separability hypotheses to exclude three sufficiently separated large prime square
divisibility events in a short window.
-/

module
public import P.Arithmetic.E.ExplicitWindowCountingDefinitions
public import P.Arithmetic.D.DegreeOfTranslateProducts
public import P.Arithmetic.E.EvaluationOfTranslateProducts
public import P.Arithmetic.H.HomogenizationAtOne
public import P.Arithmetic.R.RadicalBoundFromPrimeSquareDivisors

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial ArithmeticCore.PolynomialValues2

namespace SeparatedTripleExclusion

theorem abs_eval_le_coeffSum_mul_one_add_pow2 (f : ℤ[X]) (y : ℕ) :
    |((f.eval (y : ℤ) : ℤ) : ℝ)| ≤
      (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|) * (1 + (y : ℝ)) ^ f.natDegree := by
  rw [eval_eq_sum_range, Int.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  push_cast
  rw [abs_mul, abs_pow, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  calc (y : ℝ) ^ i ≤ (1 + y) ^ i := pow_le_pow_left₀ hy (by linarith) _
    _ ≤ (1 + y) ^ f.natDegree := pow_le_pow_right₀ (by linarith) hi'

theorem log_abs_eval_le (f : ℤ[X]) (m y : ℕ) (hm : 1 ≤ m) (hy : y ≤ 2 * m)
    (h : f.eval (y : ℤ) ≠ 0) :
    Real.log |((f.eval (y : ℤ) : ℤ) : ℝ)| ≤
      Real.log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|) +
        f.natDegree * (Real.log 3 + Real.log m) := by
  have hb := abs_eval_le_coeffSum_mul_one_add_pow2 f y
  have hpos : 0 < |((f.eval (y : ℤ) : ℤ) : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr h)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hy' : 1 + (y : ℝ) ≤ 3 * m := by
    have : (y : ℝ) ≤ 2 * m := by exact_mod_cast hy
    linarith
  have hSumNonneg40 : 0 ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hb2 := hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hy' f.natDegree) hSumNonneg40)
  have hL : 0 < ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)| := by
    rcases hSumNonneg40.lt_or_eq with hL | hL
    · exact hL
    · rw [← hL, zero_mul] at hb2
      linarith
  calc Real.log |((f.eval (y : ℤ) : ℤ) : ℝ)|
      ≤ Real.log ((∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|) * (3 * m) ^ f.natDegree) :=
        Real.log_le_log hpos hb2
    _ = _ := by
      rw [Real.log_mul hL.ne' (by positivity), Real.log_pow, Real.log_mul (by norm_num) (by positivity)]

theorem log_coeff_sum_le_of_coeff_bound (f : ℤ[X]) (H : ℕ) (hf : ∀ i, |f.coeff i| ≤ (H : ℤ)) :
    Real.log (∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|) ≤
      Real.log (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) := by
  have hSumNonneg40 : 0 ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hle : ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)| ≤
      (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) := by
    calc ∑ i ∈ Finset.range (f.natDegree + 1), |(f.coeff i : ℝ)|
        ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), (H : ℝ) :=
          Finset.sum_le_sum fun i _ => by
            have := hf i
            rw [← Int.cast_abs]
            exact_mod_cast this
      _ = (f.natDegree + 1) * (H : ℝ) := by simp
      _ ≤ (((f.natDegree + 1) * (H + 1) : ℕ) : ℝ) := by
        push_cast
        nlinarith [(Nat.cast_nonneg f.natDegree : (0 : ℝ) ≤ f.natDegree)]
  rcases hSumNonneg40.lt_or_eq with hL | hL
  · exact Real.log_le_log hL hle
  · rw [← hL, Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))

theorem mul_windowExponent_le (r : ℕ) (A : ℝ) (hr : 1 ≤ r) : 3 * r * |A| * windowExponent r A ≤ 3 / 8 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA := abs_nonneg A
  unfold windowExponent
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem windowExponent_mem_unitInterval (r : ℕ) (A : ℝ) (hr : 1 ≤ r) : 0 ≤ windowExponent r A ∧ windowExponent r A ≤ 1 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA := abs_nonneg A
  unfold windowExponent
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  nlinarith

end SeparatedTripleExclusion

open SeparatedTripleExclusion in
theorem separated_triple_exclusion (hC : TranslateProductLogCoeffBound) (hL : WindowThresholdLogBounds) : SeparatedTripleExclusion := by
  intro f H A l₀ _ hr hCoeffBound hIterCard hSepSet m s t hm hs hst ht hBadTriple
  set r := f.natDegree with hrDef
  set P : ℝ := (((r + 1) * (H + 1) : ℕ) : ℝ) with hP
  set L : ℝ := ∑ i ∈ Finset.range (r + 1), |(f.coeff i : ℝ)| with hLDef
  set C₁ : ℝ := 3 * Real.log P with hC₁
  set K₁ : ℝ := (A : ℝ) * (1 + C₁ + 3 * r * Real.log 2) with hK₁
  set K₂ : ℝ := 12 * Real.log P + 12 * r * Real.log 3 + 1 with hK₂
  obtain ⟨⟨h0, p₀, hp₀, hpFirstSpec, hd₀⟩, ⟨h1, p₁, hp₁, hpSecondSpec, hd₁⟩, ⟨h2, p₂, hp₂, hpThirdSpec, hd₂⟩⟩ := hBadTriple
  have hstart : 0 < windowThreshold r H A := by unfold windowThreshold; positivity
  have hOneLeM : 1 ≤ m := le_trans hstart hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hOneLeM
  have hm0 : (0 : ℝ) < m := by linarith
  have hLogLeLogM : Real.log (windowThreshold r H A) ≤ Real.log m :=
    Real.log_le_log (by exact_mod_cast hstart) (by exact_mod_cast hm)
  obtain ⟨hL₁, hL₂⟩ := hL r H A hr
  have hTwoKOneLt : 2 * K₁ < Real.log m := by
    rw [hK₁, hC₁]
    linarith
  have hKTwoLt : K₂ < Real.log m := by
    rw [hK₂]
    linarith
  have hLogMNonneg : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hP1 : (1 : ℝ) ≤ P := by
    rw [hP]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hCOneNonneg : 0 ≤ C₁ := by
    rw [hC₁]
    have := Real.log_nonneg hP1
    linarith
  obtain ⟨hExpNonneg, hExpLeOne⟩ := windowExponent_mem_unitInterval r A hr
  have hOneLeMPow : (1 : ℝ) ≤ (m : ℝ) ^ windowExponent r A := Real.one_le_rpow hm1 hExpNonneg
  have htm : t ≤ m := by
    have : (t : ℝ) ≤ m := ht.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hm1 hExpLeOne)
    exact_mod_cast this
  set S : Finset ℤ := {0, (s : ℤ), (t : ℤ)} with hS
  have hcard : S.card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨0, s, t, by omega, by omega, by omega, rfl⟩
  have hSeparated : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (l₀ : ℤ) < |a - b| := by
    intro a ha b hb hab
    simp only [hS, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rw [lt_abs] <;> omega
  have hW : ∀ a ∈ S, |a| ≤ (t : ℤ) := by
    intro a ha
    simp only [hS, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> rw [abs_le] <;> omega
  set g := shiftedProduct f S with hg
  have hDegreeG : g.natDegree = 3 * r := by rw [hg, translate_product_degree, hcard]
  have hB : ∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ C₁ + 3 * r * Real.log (1 + t) := by
    intro i
    have := hC f H 3 hCoeffBound S t hcard.le hW i
    simp only [Nat.cast_ofNat] at this
    exact this
  set N : ℤ := f.eval ((m : ℕ) : ℤ) * f.eval ((m + s : ℕ) : ℤ) * f.eval ((m + t : ℕ) : ℤ) with hN
  have hValueEqN : ArithmeticResults.homogenizedEval2 g m 1 = N := by
    have hZeroNotMem : (0 : ℤ) ∉ ({(s : ℤ), (t : ℤ)} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    rw [homogenization_at_one, hg, translate_product_eval, hS, Finset.prod_insert hZeroNotMem, Finset.prod_pair (by omega), hN]
    push_cast
    ring_nf
  have hNNeZero : N ≠ 0 := mul_ne_zero (mul_ne_zero h0 h1) h2
  have hScaledBoundLeLogM : (A : ℝ) * (1 + (C₁ + 3 * r * Real.log (1 + t))) ≤ Real.log m := by
    have hTNonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hlt : Real.log (1 + t) ≤ Real.log 2 + windowExponent r A * Real.log m := by
      rw [← Real.log_rpow hm0, ← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by linarith) (by linarith)
    have hTripleRLogBound : 3 * (r : ℝ) * Real.log (1 + t) ≤ 3 * r * (Real.log 2 + windowExponent r A * Real.log m) :=
      mul_le_mul_of_nonneg_left hlt (by positivity)
    have hScaledExponentBound := mul_le_mul_of_nonneg_right (mul_windowExponent_le r A hr) hLogMNonneg
    have hAbsCastA : |(A : ℝ)| = A := Nat.abs_cast A
    rw [hAbsCastA] at hScaledExponentBound
    have hANonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    calc (A : ℝ) * (1 + (C₁ + 3 * r * Real.log (1 + t)))
        ≤ (A : ℝ) * (1 + C₁ + 3 * r * (Real.log 2 + windowExponent r A * Real.log m)) :=
          mul_le_mul_of_nonneg_left (by linarith) hANonneg
      _ = K₁ + 3 * r * A * windowExponent r A * Real.log m := by rw [hK₁]; ring
      _ ≤ Real.log m := by linarith
  have hmax : max |(((m : ℕ) : ℤ) : ℝ)| |((1 : ℤ) : ℝ)| = m := by
    rw [Int.cast_natCast, Int.cast_one, abs_one, Nat.abs_cast]
    exact max_eq_left hm1
  have key := hIterCard g hDegreeG (hSepSet S hSeparated) _ hB (m : ℤ) 1 isCoprime_one_right
    (by rw [one_mul, hValueEqN]; exact hNNeZero) (by rw [hmax]; exact hScaledBoundLeLogM)
  rw [hmax, one_mul, hValueEqN] at key
  push_cast at key
  have hRadMulPrimesLeNatAbs : StatementData.abcRadical N.natAbs * (p₀ * p₁ * p₂) ≤ N.natAbs := by
    have := radical_product_prime_square_bound 3
      ![f.eval ((m : ℕ) : ℤ), f.eval ((m + s : ℕ) : ℤ), f.eval ((m + t : ℕ) : ℤ)] ![p₀, p₁, p₂]
      (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
      (fun i => by fin_cases i <;> assumption)
    simpa only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hN] using this
  have hRadPos : 0 < StatementData.abcRadical N.natAbs := by
    unfold StatementData.abcRadical
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hpos : ∀ p : ℕ, p.Prime → (0 : ℝ) < p := fun p hp => by exact_mod_cast hp.pos
  have hRadMulPrimesLeAbs : (StatementData.abcRadical N.natAbs : ℝ) * ((p₀ : ℝ) * p₁ * p₂) ≤ |(N : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hRadMulPrimesLeNatAbs
  have hq₀ := hpos _ hp₀
  have hq₁ := hpos _ hp₁
  have hq₂ := hpos _ hp₂
  have hRadCastPos : (0 : ℝ) < StatementData.abcRadical N.natAbs := by exact_mod_cast hRadPos
  have hLogRadProductLe := Real.log_le_log (by positivity) hRadMulPrimesLeAbs
  have hEvalMNeZero : ((f.eval ((m : ℕ) : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
  have hv1 : ((f.eval ((m + s : ℕ) : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1
  have hEvalMTNeZero : ((f.eval ((m + t : ℕ) : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h2
  rw [Real.log_mul hRadCastPos.ne' (by positivity), Real.log_mul (by positivity) hq₂.ne',
    Real.log_mul hq₀.ne' hq₁.ne', hN, Int.cast_mul, Int.cast_mul, abs_mul, abs_mul,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)] at hLogRadProductLe
  have hLogMLtTwiceLogPrime : ∀ (p k : ℕ), p.Prime → m ≤ k → k < p ^ 2 → Real.log m < 2 * Real.log p := by
    intro p k hp hk hkp
    have : (m : ℝ) < (p : ℝ) ^ 2 := by exact_mod_cast (lt_of_le_of_lt hk hkp)
    have := Real.log_lt_log hm0 this
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have hl₀ := hLogMLtTwiceLogPrime p₀ m hp₀ le_rfl hpFirstSpec
  have hl₁ := hLogMLtTwiceLogPrime p₁ (m + s) hp₁ (by omega) hpSecondSpec
  have hl₂ := hLogMLtTwiceLogPrime p₂ (m + t) hp₂ (by omega) hpThirdSpec
  have hLogEvalMBound := log_abs_eval_le f m m hOneLeM (by omega) h0
  have hu₁ := log_abs_eval_le f m (m + s) hOneLeM (by omega) h1
  have hu₂ := log_abs_eval_le f m (m + t) hOneLeM (by omega) h2
  have hLogLLeLogP : Real.log L ≤ Real.log P := log_coeff_sum_le_of_coeff_bound f H hCoeffBound
  have h3 : (0 : ℝ) ≤ r * Real.log 3 := by positivity
  rw [hK₂] at hKTwoLt
  nlinarith

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
