/- Reading edition
Defines explicit natural number constants for support size and height estimates, proves
they are primitive recursive, and deduces a computable height bound from a computable
input bound.
-/

module
public import P.AbelianHeights.M.MarkedChartSystemComputableBounds
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Height Module IsDedekindDomain

section EffectiveMixedShimuraModelForm

variable {K : Type} [Field K] [NumberField K]

private lemma logHeight_natCast_le7 (n : ℕ) :
    logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := by
  have hn : ((n : ℕ) : K) = ∑ _i ∈ Finset.range n, (1 : K) := by simp
  rw [hn]
  refine (logHeight₁_sum_le _ _).trans ?_
  simp [logHeight₁_one, totalWeight_eq_finrank]

private lemma log_height_one_int_cast_le (c : ℤ) :
    logHeight₁ (c : K) ≤ finrank ℚ K * Real.log c.natAbs := by
  rcases Int.natAbs_eq c with h | h <;> rw [h] <;>
    simpa using logHeight_natCast_le7 (K := K) c.natAbs

private lemma log_natCast_mono2 {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

private lemma log_height_one_rat_cast_le (c : ℚ) :
    logHeight₁ (c : K) ≤ 2 * finrank ℚ K * logHeight₁ c := by
  have hc : (c : K) = (c.num : K) * ((c.den : ℤ) : K)⁻¹ := by
    rw [Rat.cast_def]; push_cast; ring
  rw [hc]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  have h1 := log_height_one_int_cast_le (K := K) c.num
  have h2 := log_height_one_int_cast_le (K := K) (c.den : ℤ)
  have hm := Rat.logHeight₁_eq_log_max c
  have hnum : Real.log (c.num.natAbs : ℝ) ≤ logHeight₁ c := by
    rw [hm]; exact log_natCast_mono2 (le_max_left _ _)
  have hden : Real.log ((c.den : ℤ).natAbs : ℝ) ≤ logHeight₁ c := by
    rw [hm, Int.natAbs_natCast]; exact log_natCast_mono2 (le_max_right _ _)
  have hw : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hnum hw, mul_le_mul_of_nonneg_left hden hw]

private lemma log_height_one_aeval_rat_polynomial_le (p : Polynomial ℚ) (θ : K) :
    logHeight₁ (Polynomial.aeval θ p) ≤ finrank ℚ K * Real.log (p.natDegree + 1) +
      ∑ i ∈ Finset.range (p.natDegree + 1),
        (2 * finrank ℚ K * logHeight₁ (p.coeff i) + i * logHeight₁ θ) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank, Finset.card_range]
  push_cast
  gcongr with i hi
  rw [Algebra.smul_def, eq_ratCast]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_pow]
  gcongr
  exact log_height_one_rat_cast_le _

private lemma logHeight_mvPoly_aeval_le {ι : Type} [Fintype ι] (P : MvPolynomial ι ℤ) (x : ι → K)
    (B : ℝ) (hx : ∀ i, logHeight₁ (x i) ≤ B) :
    logHeight₁ (MvPolynomial.aeval x P) ≤ finrank ℚ K * (Real.log P.support.card +
      ∑ m ∈ P.support, Real.log (P.coeff m).natAbs) +
      (∑ m ∈ P.support, ∑ i, (m i : ℝ)) * B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have key : ∀ m ∈ P.support, logHeight₁ (algebraMap ℤ K (P.coeff m) * ∏ i, x i ^ m i) ≤
      finrank ℚ K * Real.log (P.coeff m).natAbs + (∑ i, (m i : ℝ)) * B := by
    intro m _
    refine (logHeight₁_mul_le _ _).trans (add_le_add ?_ ?_)
    · rw [eq_intCast]; exact log_height_one_int_cast_le _
    · refine (logHeight₁_prod_le _ _).trans ?_
      rw [Finset.sum_mul]
      gcongr with i
      rw [logHeight₁_pow]
      exact mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg _)
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  have := logHeight₁_sum_le (K := K) P.support
    (fun m => algebraMap ℤ K (P.coeff m) * ∏ i, x i ^ m i)
  rw [totalWeight_eq_finrank] at this
  linarith

private lemma logHeight_le_of_projective_bound {β : K} {B : ℝ}
    (h : logHeight ![(1 : K), β] / finrank ℚ K ≤ B) : logHeight₁ β ≤ finrank ℚ K * B := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  have hpos : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rwa [div_le_iff₀ hpos, mul_comm] at h

end EffectiveMixedShimuraModelForm

section Primes

private lemma sum_log_prime_factors_le_log {N : ℕ} (hN : N ≠ 0) :
    ∑ q ∈ N.primeFactors, Real.log q ≤ Real.log N := by
  calc ∑ q ∈ N.primeFactors, Real.log q = Real.log ((∏ q ∈ N.primeFactors, q : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_prod]
        intro q hq
        exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
    _ ≤ Real.log N :=
        log_natCast_mono2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd _))

private lemma sum_union_le_add_of_nonneg {s t : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ s ∪ t, f q ≤ ∑ q ∈ s, f q + ∑ q ∈ t, f q := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => hf q)

private lemma sum_bi_union_le_sum_of_nonneg {α : Type} (s : Finset α)
    (F : α → Finset ℕ) {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ s.biUnion F, f q ≤ ∑ a ∈ s, ∑ q ∈ F a, f q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [sum_union_le_add_of_nonneg (s := F a) (t := s.biUnion F) hf]

variable {K : Type} [Field K] [NumberField K]

private def denominatorPrimes (β : K) : Finset ℕ := (Algebra.natDenominator β).primeFactors

private lemma natDenominator_ne_zero2 (β : K) : Algebra.natDenominator β ≠ 0 := by
  obtain ⟨n, hn, -, hint⟩ := NumberField.exists_nat_le_mulHeight₁ β
  rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff] at hint
  intro h
  rw [h] at hint
  exact hn (Nat.eq_zero_of_zero_dvd hint)

private lemma sum_log_denominatorPrimes_le (β : K) :
    ∑ q ∈ denominatorPrimes β, Real.log q ≤ logHeight₁ β := by
  have h0 := natDenominator_ne_zero2 β
  refine (sum_log_prime_factors_le_log h0).trans ?_
  rw [logHeight₁_eq_log_mulHeight₁]
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0)
    (natDenominator_le_mulHeight₁ β)

omit [NumberField K] in
private lemma natCast_not_mem_of_not_dvd (w : HeightOneSpectrum (𝓞 K)) {q m : ℕ} (hq : q.Prime)
    (hqm : ¬ q ∣ m) (hw : (q : 𝓞 K) ∈ w.asIdeal) : (m : 𝓞 K) ∉ w.asIdeal := by
  intro hm
  have hcop : IsCoprime (q : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqm)
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : (a : 𝓞 K) * q + b * m = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at this
    exact this
  have : (1 : 𝓞 K) ∈ w.asIdeal := h1 ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hw)
    (w.asIdeal.mul_mem_left _ hm)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

private lemma valuation_le_one_of_integral_mul (w : HeightOneSpectrum (𝓞 K)) {q m : ℕ}
    {β : K} (hq : q.Prime) (hqm : ¬ q ∣ m) (hw : (q : 𝓞 K) ∈ w.asIdeal)
    (hint : IsIntegral ℤ ((m : K) * β)) : w.valuation K β ≤ 1 := by
  have h1 : w.valuation K ((m : K) * β) ≤ 1 := by
    have : (m : K) * β = algebraMap (𝓞 K) K (⟨(m : K) * β, hint⟩ : 𝓞 K) := rfl
    rw [this]
    exact w.valuation_le_one _
  have h2 : w.valuation K (m : K) = 1 := by
    have : (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) := by simp
    rw [this]
    exact w.valuation_eq_one_iff_notMem.2 (natCast_not_mem_of_not_dvd w hq hqm hw)
  rwa [map_mul, h2, one_mul] at h1

private lemma valuation_le_one_of_good_prime (w : HeightOneSpectrum (𝓞 K)) {q : ℕ} {β : K}
    (hq : q.Prime) (hw : (q : 𝓞 K) ∈ w.asIdeal) (hNotPrimeFactor : q ∉ denominatorPrimes β) :
    w.valuation K β ≤ 1 := by
  refine valuation_le_one_of_integral_mul w hq (m := Algebra.natDenominator β) ?_ hw ?_
  · exact fun h => hNotPrimeFactor (Nat.mem_primeFactors.2 ⟨hq, h, natDenominator_ne_zero2 β⟩)
  · rw [← nsmul_eq_mul]; exact Algebra.isIntegral_natDenominator_smul β

private lemma valuation_algebraMap_le_one5 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L')) {q : ℕ} {β : L}
    (hq : q.Prime) (hw : (q : 𝓞 L') ∈ w.asIdeal) (hNotPrimeFactor : q ∉ denominatorPrimes β) :
    w.valuation L' (algebraMap L L' β) ≤ 1 := by
  refine valuation_le_one_of_integral_mul w hq (m := Algebra.natDenominator β) ?_ hw ?_
  · exact fun h => hNotPrimeFactor (Nat.mem_primeFactors.2 ⟨hq, h, natDenominator_ne_zero2 β⟩)
  · have hint := Algebra.isIntegral_natDenominator_smul β
    rw [nsmul_eq_mul] at hint
    have := hint.map (algebraMap L L').toIntAlgHom
    simpa using this

private lemma valuation_eq_one_of_both_le_one (w : HeightOneSpectrum (𝓞 K)) {β : K} (hβ : β ≠ 0)
    (h1 : w.valuation K β ≤ 1) (h2 : w.valuation K β⁻¹ ≤ 1) : w.valuation K β = 1 := by
  rw [map_inv₀] at h2
  have hpos : 0 < w.valuation K β := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hβ
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

end Primes

section Bounds

private lemma logHeight_minpoly_derivative_le {L : Type} [Field L] [NumberField L] {θ : L} {d : ℕ}
    {B SubmoduleSystems : ℝ} (hd : finrank ℚ L ≤ d) (hθ : logHeight₁ θ ≤ B)
    (hc : ∀ k, logHeight₁ ((minpoly ℚ θ).coeff k) ≤ SubmoduleSystems) (hB : 0 ≤ B) (hBc : 0 ≤ SubmoduleSystems) :
    logHeight₁ (Polynomial.aeval θ (Polynomial.derivative (minpoly ℚ θ))) ≤
      finrank ℚ L * Real.log (d + 1) +
        (d + 1) * (2 * finrank ℚ L * (SubmoduleSystems + Real.log (d + 1)) + d * B) := by
  set p := Polynomial.derivative (minpoly ℚ θ) with hp
  have hN : p.natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans
      ((minpoly.natDegree_le θ).trans hd))
  have hw : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hLogNonneg2 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  refine (log_height_one_aeval_rat_polynomial_le p θ).trans ?_
  have hN' : (p.natDegree : ℝ) ≤ d := by exact_mod_cast hN
  have hCoeffTermBound : ∀ i ∈ Finset.range (p.natDegree + 1),
      2 * (finrank ℚ L : ℝ) * logHeight₁ (p.coeff i) + i * logHeight₁ θ ≤
        2 * finrank ℚ L * (SubmoduleSystems + Real.log (d + 1)) + d * B := by
    intro i hi
    have hi' : (i : ℝ) ≤ d := by
      have := Finset.mem_range.1 hi
      exact_mod_cast (Nat.lt_succ_iff.1 this).trans hN
    have hcoeff : logHeight₁ (p.coeff i) ≤ SubmoduleSystems + Real.log (d + 1) := by
      rw [hp, Polynomial.coeff_derivative]
      refine (logHeight₁_mul_le _ _).trans (add_le_add (hc _) ?_)
      have h1 := logHeight_natCast_le7 (K := ℚ) (i + 1)
      rw [Module.finrank_self, Nat.cast_one, one_mul] at h1
      push_cast at h1
      exact h1.trans (Real.log_le_log (by positivity) (by linarith))
    have hDegTermLe : (i : ℝ) * logHeight₁ θ ≤ d * B :=
      mul_le_mul hi' hθ (zero_le_logHeight₁ θ) hdNonneg
    nlinarith [mul_le_mul_of_nonneg_left hcoeff (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ L)]
  have hsum := Finset.sum_le_sum hCoeffTermBound
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hτ : 0 ≤ 2 * (finrank ℚ L : ℝ) * (SubmoduleSystems + Real.log (d + 1)) + d * B := by positivity
  have h1 : (finrank ℚ L : ℝ) * Real.log (p.natDegree + 1) ≤ finrank ℚ L * Real.log (d + 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hw
  have h2 : ((p.natDegree + 1 : ℕ) : ℝ) * (2 * (finrank ℚ L : ℝ) * (SubmoduleSystems + Real.log (d + 1)) + d * B)
      ≤ (d + 1) * (2 * finrank ℚ L * (SubmoduleSystems + Real.log (d + 1)) + d * B) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) hτ
  linarith

private lemma derivative_bound_arith {w d T P C' size2 : ℝ} (hw : 0 ≤ w) (hWLe15 : w ≤ d) (hT : 1 ≤ T)
    (hP : 0 ≤ P) (hC' : 0 ≤ C') (hlg : 0 ≤ size2) :
    w * size2 + (d + 1) * (2 * w * (C' * (w * (P * T) + 1) + size2) + d * (w * (P * T))) ≤
      w * ((size2 + (d + 1) * (2 * (C' * (d * P + 1) + size2) + d * P)) * T) := by
  have hd : 0 ≤ d := hw.trans hWLe15
  have hPTNonneg : 0 ≤ P * T := mul_nonneg hP (by linarith)
  have e1 : w * size2 ≤ w * (size2 * T) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlg hT) hw
  have e2 : C' * (w * (P * T) + 1) ≤ C' * ((d * P + 1) * T) := by
    refine mul_le_mul_of_nonneg_left ?_ hC'
    have := mul_le_mul_of_nonneg_right hWLe15 hPTNonneg
    linarith
  have hMulBound : 2 * w * (C' * (w * (P * T) + 1) + size2) ≤ 2 * w * (C' * ((d * P + 1) * T) + size2 * T) :=
    mul_le_mul_of_nonneg_left (add_le_add e2 (le_mul_of_one_le_right hlg hT)) (by linarith)
  have hAddBound := mul_le_mul_of_nonneg_left (add_le_add_left hMulBound (d * (w * (P * T))))
    (by linarith : (0 : ℝ) ≤ d + 1)
  have hSumBound : w * (size2 * T) + (d + 1) * (d * (w * (P * T)) + 2 * w * (C' * ((d * P + 1) * T) +
      size2 * T)) = w * ((size2 + (d + 1) * (2 * (C' * (d * P + 1) + size2) + d * P)) * T) := by ring
  have hExpandEq : (d + 1) * (2 * w * (C' * (w * (P * T) + 1) + size2) + d * (w * (P * T))) =
      (d + 1) * (d * (w * (P * T)) + 2 * w * (C' * (w * (P * T) + 1) + size2)) := by ring
  linarith

private lemma linear_bound_arith {w K1 K2 P T B : ℝ} (hw : 0 ≤ w) (hK1 : 0 ≤ K1) (hT : 1 ≤ T)
    (hB : K1 + K2 * P ≤ B) : w * K1 + K2 * (w * (P * T)) ≤ w * (B * T) := by
  have h1 : w * K1 ≤ w * K1 * T := le_mul_of_one_le_right (mul_nonneg hw hK1) hT
  have h2 : w * T * (K1 + K2 * P) ≤ w * T * B :=
    mul_le_mul_of_nonneg_left hB (mul_nonneg hw (by linarith))
  linarith

private lemma combined_bound_arith {ln P T A w w' d N : ℝ} (hln : ln ≤ P * T) (hATNonneg : 0 ≤ A * T)
    (hw' : w' ≤ d) (hw : w ≤ d) (hN : 0 ≤ N) :
    ln + N * (w' * (A * T)) + 2 * (w * (A * T)) ≤ (P + d * A * (N + 2)) * T := by
  have t1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw' hATNonneg) hN
  have t2 := mul_le_mul_of_nonneg_right hw hATNonneg
  linarith

end Bounds

private def supportCardBound (N : ℕ) : ℕ := (N + 1) ^ (2 * N)

private def polynomialHeightBound3 (N : ℕ) : ℕ := supportCardBound N * (1 + N + N * N)

private def derivativeHeightConst (c N : ℕ) : ℕ :=
  (N + 1) + (N + 1) * (2 * (c * (N * N + 1) + (N + 1)) + N * N)

private def totalHeightConst (c N : ℕ) : ℕ := N + polynomialHeightBound3 N + derivativeHeightConst c N

private def finalHeightBound (c N : ℕ) : ℕ := N + N * totalHeightConst c N * (3 * N + 6)

private lemma primrec_finalHeightBound : Primrec fun x : ℕ × ℕ => finalHeightBound x.1 x.2 := by
  have add {f g : ℕ × ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x + g x :=
    Primrec.nat_add.comp hf hg
  have mul {f g : ℕ × ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x * g x :=
    Primrec.nat_mul.comp hf hg
  have hN : Primrec fun x : ℕ × ℕ => x.2 := Primrec.snd
  have hk (k : ℕ) : Primrec fun _ : ℕ × ℕ => k := Primrec.const k
  have hS : Primrec fun x : ℕ × ℕ => supportCardBound x.2 :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (add hN (hk 1)) (mul (hk 2) hN)
  have hNN : Primrec fun x : ℕ × ℕ => x.2 * x.2 := mul hN hN
  have hN1 : Primrec fun x : ℕ × ℕ => x.2 + 1 := add hN (hk 1)
  have hD : Primrec fun x : ℕ × ℕ => derivativeHeightConst x.1 x.2 :=
    add hN1 (mul hN1 (add (mul (hk 2) (add (mul Primrec.fst (add hNN (hk 1))) hN1)) hNN))
  have hA : Primrec fun x : ℕ × ℕ => totalHeightConst x.1 x.2 :=
    add (add hN (mul hS (add (add (hk 1) hN) hNN))) hD
  exact add hN (mul (mul hN hA) (add (mul (hk 3) hN) (hk 6)))

private lemma computable_finalHeightBound_comp {G : ℕ → ℕ} (hG : Computable G) :
    Computable fun N => finalHeightBound (G N) N :=
  primrec_finalHeightBound.to_comp.comp (Computable.pair hG Computable.id)

private lemma card_support_le_of_total_degree_le16 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {N : ℕ}
    (h : P.totalDegree ≤ N) : P.support.card ≤ (N + 1) ^ Fintype.card σ := by
  classical
  have hle : ∀ m ∈ P.support, ∀ i, m i ≤ N := fun m hm i =>
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans
      ((MvPolynomial.degreeOf_le_totalDegree P i).trans h)
  calc P.support.card ≤ (Finset.univ : Finset (σ → Fin (N + 1))).card := by
        refine Finset.card_le_card_of_injOn
          (fun m i => (⟨min (m i) N, by omega⟩ : Fin (N + 1))) (fun _ _ => Finset.mem_univ _) ?_
        intro m hm m' hm' heq
        ext i
        have h1 := hle m (Finset.mem_coe.1 hm) i
        have h2 := hle m' (Finset.mem_coe.1 hm') i
        have h3 := congrArg Fin.val (congrFun heq i)
        simp only at h3
        omega
    _ = (N + 1) ^ Fintype.card σ := by simp

private lemma log_support_coeff_degree_sum_le {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {N : ℕ}
    (hσ : Fintype.card σ ≤ 2 * N) (hIndexWeightEq : P.totalDegree ≤ N) (hCoeffLe15 : ∀ a, |P.coeff a| ≤ N) :
    Real.log P.support.card + ∑ m ∈ P.support, Real.log (P.coeff m).natAbs +
      (∑ m ∈ P.support, ∑ i, (m i : ℝ)) * N ≤ (polynomialHeightBound3 N : ℝ) := by
  have hS : (P.support.card : ℝ) ≤ supportCardBound N := by
    exact_mod_cast (card_support_le_of_total_degree_le16 P hIndexWeightEq).trans
      (Nat.pow_le_pow_right (Nat.succ_pos N) hσ)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : Real.log P.support.card ≤ P.support.card := Real.log_le_self (Nat.cast_nonneg _)
  have h2 : ∑ m ∈ P.support, Real.log (P.coeff m).natAbs ≤ P.support.card * (N : ℝ) := by
    refine (Finset.sum_le_card_nsmul _ _ (N : ℝ) fun m _ => ?_).trans (nsmul_eq_mul _ _).le
    have hc : ((P.coeff m).natAbs : ℤ) ≤ N := by rw [Int.natCast_natAbs]; exact hCoeffLe15 m
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast hc)
  have h3 : ∑ m ∈ P.support, ∑ i, (m i : ℝ) ≤ P.support.card * (N : ℝ) := by
    refine (Finset.sum_le_card_nsmul _ _ (N : ℝ) fun m hm => ?_).trans (nsmul_eq_mul _ _).le
    have hd := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)] at hd
    exact_mod_cast hd.trans hIndexWeightEq
  have hMulLe := mul_le_mul_of_nonneg_right h3 hN
  have h4 : (P.support.card : ℝ) * N ≤ supportCardBound N * N := mul_le_mul_of_nonneg_right hS hN
  have h5 : (P.support.card : ℝ) * N * N ≤ supportCardBound N * N * N :=
    mul_le_mul_of_nonneg_right h4 hN
  have hF : (polynomialHeightBound3 N : ℝ) = supportCardBound N * (1 + N + N * N) := by
    simp only [polynomialHeightBound3]; push_cast; ring
  rw [hF]
  nlinarith

theorem computable_height_bound_of_computable : GoodPrimeSetFromInputs := by
  rintro ⟨G, hGAux, hCAux⟩
  refine ⟨fun N => finalHeightBound (G N) N, computable_finalHeightBound_comp hGAux, ?_⟩
  intro 𝒞 N g d squareCoords C₀ a₀ α hsize hgEq hDLe hKN hStepAux
  obtain ⟨-, -, -, -, -, -, hThetaMulLower, hGenNotMem, hPhiDegreeLt, -, -, -, hWBound, -, -⟩ := hsize
  have hCAuxApplied := hCAux N d hDLe
  set P : ℝ := (N : ℝ) with hPDef8
  set C' : ℝ := (G N : ℝ) with hScaleDef2
  have hP : 0 ≤ P := Nat.cast_nonneg N
  have hC0LeP : (C₀ : ℝ) ≤ P := by rw [hPDef8]; exact_mod_cast hStepAux
  have hC' : 0 ≤ C' := Nat.cast_nonneg _
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdLeN : (d : ℝ) ≤ N := by exact_mod_cast hDLe
  have hlg : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith only [hdNonneg])
  have hK1 : ∀ f, 0 ≤ Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs := fun f =>
    add_nonneg (Real.log_natCast_nonneg _) (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
  set boundN : ℝ := (polynomialHeightBound3 N : ℝ) with hSizeTermEq
  have hLogBound : ∀ f, (Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs) +
      (∑ m ∈ (𝒞.W f).support, ∑ i, (m i : ℝ)) * P ≤ boundN := fun f =>
    log_support_coeff_degree_sum_le (𝒞.W f) (by rw [Fintype.card_sum]; omega) (hWBound f).1 (hWBound f).2
  set logBudget : ℝ := Real.log ((d : ℝ) + 1) +
      (d + 1) * (2 * (C' * (d * P + 1) + Real.log ((d : ℝ) + 1)) + d * P) with hLogCeilBound2
  have hLogDegLe : logBudget ≤ derivativeHeightConst (G N) N := by
    have hl : Real.log ((d : ℝ) + 1) ≤ N + 1 :=
      (Real.log_le_self (by linarith only [hdNonneg])).trans (by linarith only [hdLeN])
    simp only [hLogCeilBound2, hPDef8, hScaleDef2, derivativeHeightConst]
    push_cast
    gcongr
  set A : ℝ := (totalHeightConst (G N) N : ℝ) with hADef
  have hAEq : A = P + boundN + (derivativeHeightConst (G N) N : ℝ) := by
    simp only [hADef, totalHeightConst, hPDef8, hSizeTermEq]; push_cast; ring
  have hSizeNonneg : 0 ≤ boundN := Nat.cast_nonneg _
  have hCastNonneg : (0 : ℝ) ≤ derivativeHeightConst (G N) N := Nat.cast_nonneg _
  have hPLeA : P ≤ A := by rw [hAEq]; linarith only [hSizeNonneg, hCastNonneg]
  have hSizeLeA : boundN ≤ A := by rw [hAEq]; linarith only [hP, hCastNonneg]
  have hBudgetLeA : logBudget ≤ A := by rw [hAEq]; linarith only [hP, hSizeNonneg, hLogDegLe]
  have hA : 0 ≤ A := hP.trans hPLeA
  have hcard : (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) : ℝ) + 2 ≤ 3 * N + 6 := by
    have : Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) + 2 ≤ 3 * N + 6 := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    exact_mod_cast this
  have hconst : P + d * A * (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) + 2) ≤
      (finalHeightBound (G N) N : ℝ) := by
    have e : (finalHeightBound (G N) N : ℝ) = P + N * A * (3 * N + 6) := by
      simp only [finalHeightBound, hPDef8, hADef]; push_cast; ring
    rw [e]
    linarith only [mul_le_mul (mul_le_mul_of_nonneg_right hdLeN hA) hcard (by positivity)
      (by positivity)]
  intro L L' _ _ _ _ _ t y D n hGood hvalid hbdd hProdAux hProd hx hG hn hLogN
  beta_reduce
  classical
  have hHeightRatioNonneg : 0 ≤ normalizedLogHeight3 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  generalize hTDef : normalizedLogHeight3 t + 1 = T at *
  have hT : 1 ≤ T := by linarith only [hHeightRatioNonneg, hTDef]
  have hTNonneg : 0 ≤ T := by linarith only [hT]
  have hATNonneg : 0 ≤ A * T := mul_nonneg hA hTNonneg
  have hPTNonneg : 0 ≤ P * T := mul_nonneg hP hTNonneg
  have hDegLe : finrank ℚ L' ≤ d := hGood.1
  have hFinrankLe : finrank ℚ L ≤ finrank ℚ L' := by
    rw [← Module.finrank_mul_finrank ℚ L L']
    exact Nat.le_mul_of_pos_right _ finrank_pos
  have hWLe15 : finrank ℚ L ≤ d := hFinrankLe.trans hDegLe
  have hFinrankLeD : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hDegLe
  have hwr : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast hWLe15
  have hw' : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have hC0TLePT : C₀ * T ≤ P * T := mul_le_mul_of_nonneg_right hC0LeP hTNonneg
  have hFinrankMulLe : (finrank ℚ L' : ℝ) * (P * T) ≤ finrank ℚ L' * (A * T) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPLeA hTNonneg) hw'
  have hxH : ∀ v, logHeight₁ (D.trivialAbelianVariety t y v) ≤ finrank ℚ L' * (P * T) := fun v =>
    logHeight_le_of_projective_bound ((hx v).trans hC0TLePT)
  have hGH : logHeight₁ D.G ≤ finrank ℚ L' * (P * T) := logHeight_le_of_projective_bound (hG.trans hC0TLePT)
  have hRateHeight : logHeight₁ D.primElt ≤ finrank ℚ L * (P * T) :=
    logHeight_le_of_projective_bound (hProd.trans hC0TLePT)
  have hEvalHeight : ∀ f, logHeight₁ (MvPolynomial.aeval (D.trivialAbelianVariety t y) (𝒞.W f)) ≤
      finrank ℚ L' * (A * T) := fun f =>
    (logHeight_mvPoly_aeval_le (𝒞.W f) (D.trivialAbelianVariety t y) _ hxH).trans
      (linear_bound_arith hw' (hK1 f) hT ((hLogBound f).trans hSizeLeA))
  have hMinpolyCoeff : ∀ k, logHeight₁ ((minpoly ℚ D.primElt).coeff k) ≤
      C' * (finrank ℚ L * (P * T) + 1) := by
    intro k
    have h := (hCAuxApplied L hWLe15 D.primElt hvalid.2.1).1 k
    rw [logHeight_swap, ← logHeight₁_eq_logHeight, logHeight_swap,
      ← logHeight₁_eq_logHeight] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hRateHeight]) hC')
  have hDerivHeight : logHeight₁ (Polynomial.aeval D.primElt (Polynomial.derivative (minpoly ℚ D.primElt))) ≤
      finrank ℚ L * (A * T) := by
    have h := (logHeight_minpoly_derivative_le hWLe15 hRateHeight hMinpolyCoeff (mul_nonneg hw hPTNonneg)
      (mul_nonneg hC' (add_nonneg (mul_nonneg hw hPTNonneg) zero_le_one))).trans
      (derivative_bound_arith hw hwr hT hP hC' hlg)
    rw [← hLogCeilBound2] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBudgetLeA hTNonneg) hw)
  have hDerivNe : Polynomial.aeval D.primElt (Polynomial.derivative (minpoly ℚ D.primElt)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ D.primElt).aeval_derivative_ne_zero (minpoly.aeval ℚ D.primElt)
  have hGNe : D.G ≠ 0 := hvalid.2.2.2.1
  have hx0 : D.trivialAbelianVariety t y (Sum.inl a₀) ≠ 0 := by
    have h : D.trivialAbelianVariety t y (Sum.inl a₀) = algebraMap L L' (D.s * t a₀) := rfl
    rw [h]
    exact (map_ne_zero _).2 (mul_ne_zero hvalid.2.2.1 hGood.2.2.2.2.1)
  obtain ⟨f₀, hEvalNe⟩ : ∃ f₀, MvPolynomial.aeval (D.trivialAbelianVariety t y) (𝒞.W f₀) ≠ 0 := by
    let φ : L' →+* ℂ := (IsAlgClosed.lift : L' →ₐ[ℚ] ℂ).toRingHom
    obtain ⟨⟨f₀, hf₀⟩, -⟩ := hbdd.2.2.2.2.2.1 φ
    refine ⟨f₀, fun h => ?_⟩
    have h1 : D.omega t y f₀ = MvPolynomial.aeval (D.trivialAbelianVariety t y) (𝒞.W f₀) / D.G := rfl
    rw [h, zero_div] at h1
    rw [h1, map_zero, norm_zero] at hf₀
    exact absurd hf₀ (not_le.2 (Real.exp_pos _))
  let e : Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ) → L' :=
    Sum.elim ![D.G, D.G⁻¹, (D.trivialAbelianVariety t y (Sum.inl a₀))⁻¹,
      (MvPolynomial.aeval (D.trivialAbelianVariety t y) (𝒞.W f₀))⁻¹]
      (Sum.elim (D.trivialAbelianVariety t y) fun f => MvPolynomial.aeval (D.trivialAbelianVariety t y) (𝒞.W f))
  let e₂ : Fin 2 → L := ![Polynomial.aeval D.primElt (Polynomial.derivative (minpoly ℚ D.primElt)),
    (Polynomial.aeval D.primElt (Polynomial.derivative (minpoly ℚ D.primElt)))⁻¹]
  have heH : ∀ i, logHeight₁ (e i) ≤ finrank ℚ L' * (A * T) := by
    rintro (i | (v | f))
    · fin_cases i
      · exact hGH.trans hFinrankMulLe
      · exact (logHeight₁_inv D.G).le.trans (hGH.trans hFinrankMulLe)
      · exact (logHeight₁_inv _).le.trans ((hxH _).trans hFinrankMulLe)
      · exact (logHeight₁_inv _).le.trans (hEvalHeight f₀)
    · exact (hxH v).trans hFinrankMulLe
    · exact hEvalHeight f
  have hE2Height : ∀ i, logHeight₁ (e₂ i) ≤ finrank ℚ L * (A * T) := by
    intro i
    fin_cases i
    · exact hDerivHeight
    · exact (logHeight₁_inv _).le.trans hDerivHeight
  refine ⟨(n.natAbs.primeFactors ∪ Finset.univ.biUnion fun i => denominatorPrimes (e i)) ∪
    Finset.univ.biUnion fun i => denominatorPrimes (e₂ i), ?_, ?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
    rcases hq with (h | ⟨i, h⟩) | ⟨i, h⟩ <;> exact Nat.prime_of_mem_primeFactors h
  · unfold AuxiliaryPointData.GoodOutsidePrimes AuxiliaryPointData.isPrimitiveAbove AuxiliaryPointData.isIntegralAbove
    refine ⟨fun q hq hqNotMem => ?_, fun q hq hNotPrimeFactor => ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.2 ⟨hq, Int.natCast_dvd.1 hqNotMem, Int.natAbs_ne_zero.2 hn.ne'⟩))
    have hE : ∀ i, q ∉ denominatorPrimes (e i) := fun i h => hNotPrimeFactor (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)))
    have hqNotDenom : ∀ i, q ∉ denominatorPrimes (e₂ i) := fun i h => hNotPrimeFactor (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩))
    have hPrimeIdeal : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → ∀ i,
        w.valuation L' (e i) ≤ 1 := fun w hw i => valuation_le_one_of_good_prime w hq hw (hE i)
    have hv₂ : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → ∀ i,
        w.valuation L' (algebraMap L L' (e₂ i)) ≤ 1 := fun w hw i =>
      valuation_algebraMap_le_one5 w hq hw (hqNotDenom i)
    refine ⟨fun w hw => ⟨?_, ?_⟩, fun w hw => ⟨fun a => hPrimeIdeal w hw (Sum.inr (Sum.inl (Sum.inl a))),
      a₀, ?_⟩, fun j w hw => hPrimeIdeal w hw (Sum.inr (Sum.inl (Sum.inr j))),
      fun w hw => ⟨fun f => hPrimeIdeal w hw (Sum.inr (Sum.inr f)), f₀, ?_⟩⟩
    · refine valuation_eq_one_of_both_le_one w ((map_ne_zero _).2 hDerivNe) (hv₂ w hw 0) ?_
      rw [← map_inv₀]
      exact hv₂ w hw 1
    · exact valuation_eq_one_of_both_le_one w hGNe (hPrimeIdeal w hw (Sum.inl 0)) (hPrimeIdeal w hw (Sum.inl 1))
    · exact valuation_eq_one_of_both_le_one w hx0 (hPrimeIdeal w hw (Sum.inr (Sum.inl (Sum.inl a₀))))
        (hPrimeIdeal w hw (Sum.inl 2))
    · exact valuation_eq_one_of_both_le_one w hEvalNe (hPrimeIdeal w hw (Sum.inr (Sum.inr f₀))) (hPrimeIdeal w hw (Sum.inl 3))
  · have hLogNonneg : ∀ q : ℕ, 0 ≤ Real.log q := fun q => Real.log_natCast_nonneg q
    have s1 := sum_union_le_add_of_nonneg
      (s := n.natAbs.primeFactors ∪ Finset.univ.biUnion fun i => denominatorPrimes (e i))
      (t := Finset.univ.biUnion fun i => denominatorPrimes (e₂ i)) hLogNonneg
    have s2 := sum_union_le_add_of_nonneg (s := n.natAbs.primeFactors)
      (t := Finset.univ.biUnion fun i => denominatorPrimes (e i)) hLogNonneg
    have hDenomBound := sum_bi_union_le_sum_of_nonneg Finset.univ (fun i => denominatorPrimes (e i)) hLogNonneg
    have hE2Denom := sum_bi_union_le_sum_of_nonneg Finset.univ (fun i => denominatorPrimes (e₂ i)) hLogNonneg
    have hLogPrimeSum : ∑ q ∈ n.natAbs.primeFactors, Real.log q ≤ Real.log n := by
      have := sum_log_prime_factors_le_log (Int.natAbs_ne_zero.2 hn.ne')
      rwa [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hn)] at this
    have hSumLogE : ∑ i, ∑ q ∈ denominatorPrimes (e i), Real.log q ≤
        Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) * (finrank ℚ L' * (A * T)) := by
      refine (Finset.sum_le_sum fun i _ => (sum_log_denominatorPrimes_le (e i)).trans (heH i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hSumLogE2 : ∑ i, ∑ q ∈ denominatorPrimes (e₂ i), Real.log q ≤ 2 * (finrank ℚ L * (A * T)) := by
      refine (Finset.sum_le_sum fun i _ => (sum_log_denominatorPrimes_le (e₂ i)).trans (hE2Height i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hMainBound := combined_bound_arith (hLogN.trans hC0TLePT) hATNonneg hFinrankLeD hwr
      (Nat.cast_nonneg (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ))))
    have hConstMul := mul_le_mul_of_nonneg_right hconst hTNonneg
    linarith only [s1, s2, hDenomBound, hE2Denom, hLogPrimeSum, hSumLogE, hSumLogE2, hMainBound, hConstMul]

end ArithmeticCore.AbelianHeights2
