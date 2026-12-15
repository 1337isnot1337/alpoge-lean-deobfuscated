/- Reading edition
Constructs a subfield of the algebraic numbers with a gap below valuation one that
contains roots of integral monic polynomials whose derivatives have valuation one.
-/

import P.AdditionalResults.P.PolarizedDynamicalSystemDefinitions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open Polynomial ArithmeticBackground

noncomputable section

theorem A.mul_lt_one_of_lt_of_le6 (O : ValuationSubring Qbar) {a b : O.ValueGroup} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha

theorem A.valuation_le_one_of_mem5 (O : ValuationSubring Qbar) {x : Qbar} (hx : x ∈ O) : O.valuation x ≤ 1 :=
  (O.valuation_le_one_iff x).2 hx

theorem A.valuation_nat_eq_one_of_not_dvd (O : ValuationSubring Qbar) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : Qbar) < 1) {n : ℕ}
    (hn : ¬ p ∣ n) : O.valuation (n : Qbar) = 1 := by
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
  have h1 : (u : Qbar) * p + (w : Qbar) * n = 1 := by exact_mod_cast huw
  refine le_antisymm (A.valuation_le_one_of_mem5 O (natCast_mem O n)) (not_lt.1 fun hlt => ?_)
  have h2 : O.valuation ((u : Qbar) * p + (w : Qbar) * n) < 1 := by
    refine O.valuation.map_add_lt ?_ ?_
    · rw [O.valuation.map_mul, mul_comm]; exact A.mul_lt_one_of_lt_of_le6 O h (A.valuation_le_one_of_mem5 O (intCast_mem O u))
    · rw [O.valuation.map_mul, mul_comm]; exact A.mul_lt_one_of_lt_of_le6 O hlt (A.valuation_le_one_of_mem5 O (intCast_mem O w))
  rw [h1, O.valuation.map_one] at h2
  exact lt_irrefl _ h2

theorem A.valuation_nat_eq_prime_pow (O : ValuationSubring Qbar) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : Qbar) < 1) {n : ℕ}
    (hn : n ≠ 0) : ∃ e : ℕ, O.valuation (n : Qbar) = O.valuation (p : Qbar) ^ e := by
  obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  exact ⟨e, by rw [Nat.cast_mul, Nat.cast_pow, O.valuation.map_mul, O.valuation.map_pow,
    A.valuation_nat_eq_one_of_not_dvd   O hp h hn', mul_one]⟩

theorem A.valuation_int_eq_prime_pow (O : ValuationSubring Qbar) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : Qbar) < 1) {N : ℤ}
    (hN : N ≠ 0) : ∃ e : ℕ, O.valuation (N : Qbar) = O.valuation (p : Qbar) ^ e := by
  obtain ⟨e, he⟩ := A.valuation_nat_eq_prime_pow O hp h (Int.natAbs_ne_zero.2 hN)
  refine ⟨e, ?_⟩
  rcases Int.natAbs_eq N with h' | h'
  · rw [h', Int.cast_natCast]; exact he
  · rw [h', Int.cast_neg, Int.cast_natCast, O.valuation.map_neg]; exact he

theorem A.aeval_int_mem_valuation_ring (O : ValuationSubring Qbar) {y : Qbar} (hy : y ∈ O) (Q : ℤ[X]) : aeval y Q ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => zsmul_mem (pow_mem hy i) _

theorem A.exists_prime_pow_le_valuation (O : ValuationSubring Qbar) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : Qbar) < 1) {y : Qbar}
    (hy : y ∈ O) (hy0 : y ≠ 0) : ∃ K : ℕ, O.valuation (p : Qbar) ^ K ≤ O.valuation y := by
  obtain ⟨P, hP0, hPRoot⟩ : IsAlgebraic ℤ y :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨Q, hPQ, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 0
  rw [map_zero, sub_zero] at hPQ hQ
  rw [X_dvd_iff] at hQ
  have hQRoot : aeval y Q = 0 := by
    rw [hPQ, map_mul, map_pow, aeval_X] at hPRoot
    exact (mul_eq_zero.1 hPRoot).resolve_left (pow_ne_zero _ hy0)
  have key : ((Q.coeff 0 : ℤ) : Qbar) = -(y * aeval y Q.divX) := by
    have h3 := congrArg (aeval y) (X_mul_divX_add Q)
    rw [map_add, map_mul, aeval_X, aeval_C, hQRoot, eq_intCast] at h3
    linear_combination h3
  obtain ⟨e, he⟩ := A.valuation_int_eq_prime_pow O hp h hQ
  refine ⟨e, ?_⟩
  rw [← he, key, O.valuation.map_neg, O.valuation.map_mul]
  exact mul_le_of_le_one_right' (A.valuation_le_one_of_mem5 O (A.aeval_int_mem_valuation_ring O hy _))

theorem A.monic_root_mem_valuation_ring (O : ValuationSubring Qbar) {χ : Qbar[X]} (hm : χ.Monic) (hc : ∀ i, χ.coeff i ∈ O) {a : Qbar}
    (ha : χ.eval a = 0) : a ∈ O := by
  by_contra hao
  have h1 : 1 < O.valuation a := not_le.1 fun h' => hao ((O.valuation_le_one_iff a).1 h')
  have hsum := ha
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at hsum
  rcases Nat.eq_zero_or_pos χ.natDegree with h0 | h0
  · rw [h0, Finset.sum_range_zero, pow_zero, zero_add] at hsum; exact one_ne_zero hsum
  have hb : O.valuation (∑ i ∈ Finset.range χ.natDegree, χ.coeff i * a ^ i) ≤
      O.valuation a ^ (χ.natDegree - 1) := by
    refine O.valuation.map_sum_le fun i hi => ?_
    rw [O.valuation.map_mul, O.valuation.map_pow]
    rw [Finset.mem_range] at hi
    exact (mul_le_of_le_one_left' (A.valuation_le_one_of_mem5 O (hc i))).trans (pow_le_pow_right₀ h1.le (by omega))
  have he : a ^ χ.natDegree = -∑ i ∈ Finset.range χ.natDegree, χ.coeff i * a ^ i := by
    linear_combination hsum
  have h2 : O.valuation a ^ (χ.natDegree - 1) * O.valuation a ≤ O.valuation a ^ (χ.natDegree - 1) * 1 := by
    rw [mul_one, ← pow_succ, Nat.sub_add_cancel h0, ← O.valuation.map_pow, he, O.valuation.map_neg]; exact hb
  have hNonzero : O.valuation a ^ (χ.natDegree - 1) ≠ 0 := pow_ne_zero _ (lt_trans zero_lt_one h1).ne'
  exact absurd (le_of_mul_le_mul_left h2 (zero_lt_iff.2 hNonzero)) (not_le.2 h1)

def A.HasPrimePowerValues (O : ValuationSubring Qbar) (p : ℕ) (E : Subfield Qbar) : Prop :=
  ∀ x ∈ E, x ≠ 0 → ∃ k : ℤ, O.valuation x = O.valuation (p : Qbar) ^ k

def A.subfieldValuationRing2 (O : ValuationSubring Qbar) (E : Subfield Qbar) : Subring Qbar := E.toSubring ⊓ O.toSubring

theorem A.mem_subfieldValuationRing_iff (O : ValuationSubring Qbar) {E : Subfield Qbar} {x : Qbar} : x ∈ A.subfieldValuationRing2 O E ↔ x ∈ E ∧ x ∈ O :=
  Subring.mem_inf

def A.evalSubfieldPolynomial (O : ValuationSubring Qbar) (E : Subfield Qbar) (a : Qbar) (g : (A.subfieldValuationRing2 O E)[X]) : Qbar :=
  g.eval₂ (A.subfieldValuationRing2 O E).subtype a

theorem A.evalSubfieldPolynomial_mem (O : ValuationSubring Qbar) {E : Subfield Qbar} {a : Qbar} (ha : a ∈ O) (g : (A.subfieldValuationRing2 O E)[X]) :
    A.evalSubfieldPolynomial O E a g ∈ O := by
  rw [A.evalSubfieldPolynomial, eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem ((A.mem_subfieldValuationRing_iff O).1 (g.coeff i).2).2 (pow_mem ha i)

theorem A.div_prime_mem_of_valuation_lt_one2 (O : ValuationSubring Qbar) {p : ℕ} (hp : p.Prime) (hpValLt : O.valuation (p : Qbar) < 1)
    {E : Subfield Qbar} (hE : A.HasPrimePowerValues O p E) {x : Qbar} (hx : x ∈ A.subfieldValuationRing2 O E) (hWitness : O.valuation x < 1) :
    x / p ∈ A.subfieldValuationRing2 O E := by
  rw [A.mem_subfieldValuationRing_iff] at hx ⊢
  refine ⟨div_mem hx.1 (natCast_mem E p), ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0, zero_div]; exact O.zero_mem
  obtain ⟨k, hk⟩ := hE x hx.1 hx0
  have hp0 : O.valuation (p : Qbar) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hpValLe : O.valuation (p : Qbar) ≤ 1 := A.valuation_le_one_of_mem5 O (natCast_mem O p)
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast] at hk
    rcases m with _ | m
    · rw [pow_zero] at hk; rw [hk] at hWitness; exact absurd hWitness (lt_irrefl _)
    · apply (O.valuation_le_one_iff _).1
      rw [map_div₀, hk, pow_succ, mul_div_cancel_right₀ _ hp0]
      exact pow_le_one₀ zero_le' hpValLe
  · exfalso
    rw [zpow_neg, zpow_natCast] at hk
    have h1 : O.valuation x * O.valuation (p : Qbar) ^ m = 1 := by rw [hk, inv_mul_cancel₀ (pow_ne_zero _ hp0)]
    exact absurd h1 (ne_of_lt (A.mul_lt_one_of_lt_of_le6 O hWitness (pow_le_one₀ zero_le' hpValLe)))

theorem A.exists_prime_factor_of_small_coeffs (O : ValuationSubring Qbar) {p : ℕ} (hp : p.Prime) (hpValLt : O.valuation (p : Qbar) < 1)
    {E : Subfield Qbar} (hE : A.HasPrimePowerValues O p E) (g : (A.subfieldValuationRing2 O E)[X]) (hg : ∀ i, O.valuation (g.coeff i : Qbar) < 1) :
    ∃ r : (A.subfieldValuationRing2 O E)[X], g = C (p : A.subfieldValuationRing2 O E) * r := by
  refine ⟨∑ i ∈ g.support, monomial i ⟨(g.coeff i : Qbar) / p, A.div_prime_mem_of_valuation_lt_one2 O hp hpValLt hE (g.coeff i).2 (hg i)⟩, ?_⟩
  conv_lhs => rw [g.as_sum_support]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C_mul_monomial]
  congr 1
  apply Subtype.ext
  show (g.coeff i : Qbar) = (p : Qbar) * ((g.coeff i : Qbar) / p)
  have hp0 : (p : Qbar) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  field_simp

theorem A.coeff_lt_one_of_degree_lt_minimal (O : ValuationSubring Qbar) {E : Subfield Qbar} {a : Qbar} (ha : a ∈ O)
    (μ : (A.subfieldValuationRing2 O E)[X])
    (hBelowFind : ∀ μ' : (A.subfieldValuationRing2 O E)[X], μ'.Monic → O.valuation (A.evalSubfieldPolynomial O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree)
    (ρ : (A.subfieldValuationRing2 O E)[X]) (hRhoDiff : ρ.natDegree < μ.natDegree) (hValInv : O.valuation (A.evalSubfieldPolynomial O E a ρ) < 1) :
    ∀ i, O.valuation (ρ.coeff i : Qbar) < 1 := by
  classical
  by_contra hNonzero
  push_neg at hNonzero
  obtain ⟨i₀, hi₀⟩ := hNonzero
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, s = ρ.support.filter fun i => O.valuation (ρ.coeff i : Qbar) = 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, t = ρ.support.filter fun i => ¬ O.valuation (ρ.coeff i : Qbar) = 1 := ⟨_, rfl⟩
  obtain ⟨truncPoly, hTruncDef⟩ : ∃ b : (A.subfieldValuationRing2 O E)[X], b = ∑ i ∈ s, monomial i (ρ.coeff i) := ⟨_, rfl⟩
  obtain ⟨joint_consequence_of_inputs, hMonomialSumEq⟩ : ∃ b : (A.subfieldValuationRing2 O E)[X], b = ∑ i ∈ t, monomial i (ρ.coeff i) := ⟨_, rfl⟩
  have hsplit : ρ = truncPoly + joint_consequence_of_inputs := by
    rw [hTruncDef, hMonomialSumEq, hs, ht, Finset.sum_filter_add_sum_filter_not]; exact ρ.as_sum_support
  have hCoeffTrunc : ∀ n, truncPoly.coeff n = if n ∈ s then ρ.coeff n else 0 := by
    intro n; rw [hTruncDef, finset_sum_coeff]; simp only [coeff_monomial]; exact Finset.sum_ite_eq' s n _
  have hCoeffUnit : ∀ i ∈ s, ρ.coeff i ≠ 0 ∧ O.valuation (ρ.coeff i : Qbar) = 1 := fun i hi => by
    rw [hs, Finset.mem_filter, mem_support_iff] at hi; exact hi
  have hi0Mem : i₀ ∈ s := by
    have h1 : O.valuation (ρ.coeff i₀ : Qbar) = 1 :=
      le_antisymm (A.valuation_le_one_of_mem5 O ((A.mem_subfieldValuationRing_iff O).1 (ρ.coeff i₀).2).2) hi₀
    rw [hs, Finset.mem_filter, mem_support_iff]
    refine ⟨fun h0 => ?_, h1⟩
    rw [h0] at h1; simp at h1
  have hTruncNe : truncPoly ≠ 0 := fun h0 => by
    have h2 := hCoeffTrunc i₀
    rw [h0, coeff_zero, if_pos hi0Mem] at h2
    exact (hCoeffUnit i₀ hi0Mem).1 h2.symm
  have hd : truncPoly.natDegree ∈ s := by
    by_contra hn
    have h2 := hCoeffTrunc truncPoly.natDegree
    rw [if_neg hn] at h2
    exact (leadingCoeff_ne_zero.2 hTruncNe) h2
  have hlc : truncPoly.leadingCoeff = ρ.coeff truncPoly.natDegree := by rw [leadingCoeff, hCoeffTrunc, if_pos hd]
  obtain ⟨-, hLeadingValOne⟩ := hCoeffUnit _ hd
  have hc0 : (ρ.coeff truncPoly.natDegree : Qbar) ≠ 0 := fun h0 => by
    rw [h0, O.valuation.map_zero] at hLeadingValOne; exact zero_ne_one hLeadingValOne
  have hu : (ρ.coeff truncPoly.natDegree : Qbar)⁻¹ ∈ A.subfieldValuationRing2 O E :=
    (A.mem_subfieldValuationRing_iff O).2 ⟨inv_mem ((A.mem_subfieldValuationRing_iff O).1 (ρ.coeff truncPoly.natDegree).2).1,
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hLeadingValOne, inv_one])⟩
  have hScaledMonic : (C (⟨_, hu⟩ : A.subfieldValuationRing2 O E) * truncPoly).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hlc]; exact Subtype.ext (inv_mul_cancel₀ hc0))
  have hFirstValLtOne : O.valuation (A.evalSubfieldPolynomial O E a joint_consequence_of_inputs) < 1 := by
    rw [hMonomialSumEq, A.evalSubfieldPolynomial, eval₂_finset_sum]
    refine O.valuation.map_sum_lt one_ne_zero fun i hi => ?_
    rw [eval₂_monomial, O.valuation.map_mul]
    have hValNeOne : ¬ O.valuation (ρ.coeff i : Qbar) = 1 := by rw [ht, Finset.mem_filter] at hi; exact hi.2
    have h1 : O.valuation (ρ.coeff i : Qbar) < 1 :=
      lt_of_le_of_ne (A.valuation_le_one_of_mem5 O ((A.mem_subfieldValuationRing_iff O).1 (ρ.coeff i).2).2) hValNeOne
    exact A.mul_lt_one_of_lt_of_le6 O h1 (A.valuation_le_one_of_mem5 O (pow_mem ha i))
  have hSecondValLtOne : O.valuation (A.evalSubfieldPolynomial O E a truncPoly) < 1 := by
    have he : A.evalSubfieldPolynomial O E a truncPoly = A.evalSubfieldPolynomial O E a ρ - A.evalSubfieldPolynomial O E a joint_consequence_of_inputs := by
      rw [eq_sub_iff_add_eq, A.evalSubfieldPolynomial, A.evalSubfieldPolynomial, A.evalSubfieldPolynomial, ← eval₂_add, ← hsplit]
    rw [he]; exact lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt hValInv hFirstValLtOne)
  have hv' : O.valuation (A.evalSubfieldPolynomial O E a (C (⟨_, hu⟩ : A.subfieldValuationRing2 O E) * truncPoly)) < 1 := by
    rw [A.evalSubfieldPolynomial, eval₂_mul, eval₂_C, O.valuation.map_mul, mul_comm]
    exact A.mul_lt_one_of_lt_of_le6 O hSecondValLtOne (A.valuation_le_one_of_mem5 O ((A.mem_subfieldValuationRing_iff O).1 hu).2)
  have hDegLt : (C (⟨_, hu⟩ : A.subfieldValuationRing2 O E) * truncPoly).natDegree < μ.natDegree := by
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) (lt_of_le_of_lt ?_ hRhoDiff)
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rw [hCoeffTrunc]; split_ifs
    · exact coeff_eq_zero_of_natDegree_lt hN
    · rfl
  exact absurd (hBelowFind _ hScaledMonic hv') (not_le.2 hDegLt)

theorem A.exists_minimal_mul_add_prime_mul (O : ValuationSubring Qbar) {p : ℕ} (hp : p.Prime) (hpValLt : O.valuation (p : Qbar) < 1)
    {E : Subfield Qbar} (hE : A.HasPrimePowerValues O p E) {a : Qbar} (ha : a ∈ O) (μ : (A.subfieldValuationRing2 O E)[X]) (hμ : μ.Monic)
    (hValMu : O.valuation (A.evalSubfieldPolynomial O E a μ) < 1)
    (hBelowFind : ∀ μ' : (A.subfieldValuationRing2 O E)[X], μ'.Monic → O.valuation (A.evalSubfieldPolynomial O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree)
    (g : (A.subfieldValuationRing2 O E)[X]) (hg : O.valuation (A.evalSubfieldPolynomial O E a g) < 1) :
    ∃ q r : (A.subfieldValuationRing2 O E)[X], g = μ * q + C (p : A.subfieldValuationRing2 O E) * r := by
  have hμ1 : μ ≠ 1 := by
    rintro rfl
    rw [A.evalSubfieldPolynomial, eval₂_one, O.valuation.map_one] at hValMu; exact lt_irrefl _ hValMu
  have hrv : O.valuation (A.evalSubfieldPolynomial O E a (g %ₘ μ)) < 1 := by
    have he : A.evalSubfieldPolynomial O E a (g %ₘ μ) = A.evalSubfieldPolynomial O E a g - A.evalSubfieldPolynomial O E a μ * A.evalSubfieldPolynomial O E a (g /ₘ μ) := by
      rw [eq_sub_iff_add_eq, A.evalSubfieldPolynomial, A.evalSubfieldPolynomial, A.evalSubfieldPolynomial, A.evalSubfieldPolynomial, ← eval₂_mul, ← eval₂_add, modByMonic_add_div g μ]
    rw [he]
    refine lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt hg ?_)
    rw [O.valuation.map_mul]; exact A.mul_lt_one_of_lt_of_le6 O hValMu (A.valuation_le_one_of_mem5 O (A.evalSubfieldPolynomial_mem O ha _))
  obtain ⟨r, hr⟩ := A.exists_prime_factor_of_small_coeffs O hp hpValLt hE (g %ₘ μ)
    (A.coeff_lt_one_of_degree_lt_minimal O ha μ hBelowFind (g %ₘ μ) (natDegree_modByMonic_lt g hμ hμ1) hrv)
  exact ⟨g /ₘ μ, r, by rw [← hr, add_comm]; exact (modByMonic_add_div g μ).symm⟩

theorem A.eval_valuation_eq_prime_pow (O : ValuationSubring Qbar) {p : ℕ} (hp : p.Prime) (hpValLt : O.valuation (p : Qbar) < 1)
    {E : Subfield Qbar} (hE : A.HasPrimePowerValues O p E) {a : Qbar} (ha : a ∈ O) (χ : (A.subfieldValuationRing2 O E)[X]) (hχ : χ.Monic)
    (hEvalZero68 : A.evalSubfieldPolynomial O E a χ = 0) (hχ' : O.valuation (A.evalSubfieldPolynomial O E a (derivative χ)) = 1)
    (g : (A.subfieldValuationRing2 O E)[X]) (hg : A.evalSubfieldPolynomial O E a g ≠ 0) :
    ∃ k : ℕ, O.valuation (A.evalSubfieldPolynomial O E a g) = O.valuation (p : Qbar) ^ k := by
  classical
  have hex : ∃ n, ∃ μ : (A.subfieldValuationRing2 O E)[X], μ.Monic ∧ O.valuation (A.evalSubfieldPolynomial O E a μ) < 1 ∧ μ.natDegree = n :=
    ⟨_, χ, hχ, by rw [hEvalZero68, O.valuation.map_zero]; exact zero_lt_one, rfl⟩
  obtain ⟨μ, hμm, hValMu, hMuDeg⟩ := Nat.find_spec hex
  have hBelowFind : ∀ μ' : (A.subfieldValuationRing2 O E)[X], μ'.Monic → O.valuation (A.evalSubfieldPolynomial O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree :=
    fun μ' h1 h2 => hMuDeg ▸ Nat.find_min' hex ⟨μ', h1, h2, rfl⟩
  have hMuProp := A.exists_minimal_mul_add_prime_mul O hp hpValLt hE ha μ hμm hValMu hBelowFind
  obtain ⟨h, r₂, hχs⟩ := hMuProp χ (by rw [hEvalZero68, O.valuation.map_zero]; exact zero_lt_one)
  have homogeneousEvaluation : ∀ f₁ f₂ : (A.subfieldValuationRing2 O E)[X], A.evalSubfieldPolynomial O E a (f₁ * f₂) = A.evalSubfieldPolynomial O E a f₁ * A.evalSubfieldPolynomial O E a f₂ :=
    fun _ _ => by unfold A.evalSubfieldPolynomial; simp only [eval₂_mul]
  have hEvalAdd : ∀ f₁ f₂ : (A.subfieldValuationRing2 O E)[X], A.evalSubfieldPolynomial O E a (f₁ + f₂) = A.evalSubfieldPolynomial O E a f₁ + A.evalSubfieldPolynomial O E a f₂ :=
    fun _ _ => by unfold A.evalSubfieldPolynomial; simp only [eval₂_add]
  have hEvalSub : ∀ f₁ f₂ : (A.subfieldValuationRing2 O E)[X], A.evalSubfieldPolynomial O E a (f₁ - f₂) = A.evalSubfieldPolynomial O E a f₁ - A.evalSubfieldPolynomial O E a f₂ :=
    fun _ _ => by unfold A.evalSubfieldPolynomial; simp only [eval₂_sub]
  have hEvalNatCast : A.evalSubfieldPolynomial O E a (C (p : A.subfieldValuationRing2 O E)) = p := by rw [A.evalSubfieldPolynomial, eval₂_C, map_natCast]
  have hp0 : O.valuation (p : Qbar) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hh : O.valuation (A.evalSubfieldPolynomial O E a h) = 1 := by
    refine le_antisymm (A.valuation_le_one_of_mem5 O (A.evalSubfieldPolynomial_mem O ha h)) (not_lt.1 fun hlt => ?_)
    have hd : derivative χ = derivative μ * h + μ * derivative h + C (p : A.subfieldValuationRing2 O E) * derivative r₂ := by
      conv_lhs => rw [hχs]
      rw [derivative_add, derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add]
    rw [hd, hEvalAdd, hEvalAdd, homogeneousEvaluation, homogeneousEvaluation, homogeneousEvaluation, hEvalNatCast] at hχ'
    have h1 : O.valuation (A.evalSubfieldPolynomial O E a (derivative μ) * A.evalSubfieldPolynomial O E a h) < 1 := by
      rw [O.valuation.map_mul, mul_comm]; exact A.mul_lt_one_of_lt_of_le6 O hlt (A.valuation_le_one_of_mem5 O (A.evalSubfieldPolynomial_mem O ha _))
    have h2 : O.valuation (A.evalSubfieldPolynomial O E a μ * A.evalSubfieldPolynomial O E a (derivative h)) < 1 := by
      rw [O.valuation.map_mul]; exact A.mul_lt_one_of_lt_of_le6 O hValMu (A.valuation_le_one_of_mem5 O (A.evalSubfieldPolynomial_mem O ha _))
    have h3 : O.valuation ((p : Qbar) * A.evalSubfieldPolynomial O E a (derivative r₂)) < 1 := by
      rw [O.valuation.map_mul]; exact A.mul_lt_one_of_lt_of_le6 O hpValLt (A.valuation_le_one_of_mem5 O (A.evalSubfieldPolynomial_mem O ha _))
    have h4 := O.valuation.map_add_lt (O.valuation.map_add_lt h1 h2) h3
    rw [hχ'] at h4; exact lt_irrefl _ h4
  have key : ∀ K : ℕ, ∀ g : (A.subfieldValuationRing2 O E)[X], A.evalSubfieldPolynomial O E a g ≠ 0 →
      O.valuation (p : Qbar) ^ K ≤ O.valuation (A.evalSubfieldPolynomial O E a g) →
      ∃ k : ℕ, O.valuation (A.evalSubfieldPolynomial O E a g) = O.valuation (p : Qbar) ^ k := by
    intro K
    induction K with
    | zero =>
      intro g _ hK
      refine ⟨0, ?_⟩
      rw [pow_zero] at hK ⊢
      exact le_antisymm (A.valuation_le_one_of_mem5 O (A.evalSubfieldPolynomial_mem O ha g)) hK
    | succ K ih =>
      intro g hg0 hK
      by_cases h1 : O.valuation (A.evalSubfieldPolynomial O E a g) = 1
      · exact ⟨0, by rw [h1, pow_zero]⟩
      have hlt : O.valuation (A.evalSubfieldPolynomial O E a g) < 1 := lt_of_le_of_ne (A.valuation_le_one_of_mem5 O (A.evalSubfieldPolynomial_mem O ha g)) h1
      obtain ⟨q, r₁, hgs⟩ := hMuProp g hlt
      have H1 : A.evalSubfieldPolynomial O E a g = A.evalSubfieldPolynomial O E a μ * A.evalSubfieldPolynomial O E a q + (p : Qbar) * A.evalSubfieldPolynomial O E a r₁ := by
        conv_lhs => rw [hgs]
        rw [hEvalAdd, homogeneousEvaluation, homogeneousEvaluation, hEvalNatCast]
      have H2 : (0 : Qbar) = A.evalSubfieldPolynomial O E a μ * A.evalSubfieldPolynomial O E a h + (p : Qbar) * A.evalSubfieldPolynomial O E a r₂ := by
        rw [← hEvalZero68]; conv_lhs => rw [hχs]
        rw [hEvalAdd, homogeneousEvaluation, homogeneousEvaluation, hEvalNatCast]
      have H : A.evalSubfieldPolynomial O E a g * A.evalSubfieldPolynomial O E a h = (p : Qbar) * A.evalSubfieldPolynomial O E a (r₁ * h - r₂ * q) := by
        rw [hEvalSub, homogeneousEvaluation, homogeneousEvaluation]; linear_combination A.evalSubfieldPolynomial O E a h * H1 - A.evalSubfieldPolynomial O E a q * H2
      have hWitness : O.valuation (A.evalSubfieldPolynomial O E a g) =
          O.valuation (p : Qbar) * O.valuation (A.evalSubfieldPolynomial O E a (r₁ * h - r₂ * q)) := by
        have h5 := congrArg O.valuation H
        rwa [O.valuation.map_mul, O.valuation.map_mul, hh, mul_one] at h5
      have hr0 : A.evalSubfieldPolynomial O E a (r₁ * h - r₂ * q) ≠ 0 := by
        intro h0; rw [h0, O.valuation.map_zero, mul_zero] at hWitness; exact hg0 (O.valuation.zero_iff.1 hWitness)
      have hK' : O.valuation (p : Qbar) ^ K ≤ O.valuation (A.evalSubfieldPolynomial O E a (r₁ * h - r₂ * q)) := by
        rw [hWitness, pow_succ'] at hK; exact le_of_mul_le_mul_left hK (zero_lt_iff.2 hp0)
      obtain ⟨k, hk⟩ := ih _ hr0 hK'
      exact ⟨k + 1, by rw [hWitness, hk, pow_succ']⟩
  obtain ⟨K, hK⟩ := A.exists_prime_pow_le_valuation O hp hpValLt (A.evalSubfieldPolynomial_mem O ha g) hg
  exact key K g hg hK

theorem A.eventually_prime_pow_mul_mem (O : ValuationSubring Qbar) {p : ℕ} (hp : p.Prime) {E : Subfield Qbar} (hE : A.HasPrimePowerValues O p E)
    {x : Qbar} (hx : x ∈ E) : ∃ m : ℕ, ∀ j : ℕ, m ≤ j → (p : Qbar) ^ j * x ∈ O := by
  have hpValLe : O.valuation (p : Qbar) ≤ 1 := A.valuation_le_one_of_mem5 O (natCast_mem O p)
  have hPowMem : ∀ j : ℕ, (p : Qbar) ^ j ∈ O := fun j => pow_mem (natCast_mem O p) j
  have hp0 : O.valuation (p : Qbar) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  by_cases hx0 : x = 0
  · exact ⟨0, fun j _ => by rw [hx0, mul_zero]; exact O.zero_mem⟩
  obtain ⟨k, hk⟩ := hE x hx hx0
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine ⟨0, fun j _ => mul_mem (hPowMem j) ((O.valuation_le_one_iff x).1 ?_)⟩
    rw [hk, zpow_natCast]; exact pow_le_one₀ zero_le' hpValLe
  · refine ⟨n, fun j hj => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have he : (p : Qbar) ^ (n + i) * x = (p : Qbar) ^ i * ((p : Qbar) ^ n * x) := by ring
    rw [he]
    refine mul_mem (hPowMem i) ((O.valuation_le_one_iff _).1 (le_of_eq ?_))
    rw [O.valuation.map_mul, O.valuation.map_pow, hk, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hp0)]

theorem exists_subfield_closed_under_simple_roots (O : ValuationSubring Qbar) (p : ℕ) (hp : p.Prime) (h : O.valuation (p : Qbar) < 1) :
    ∃ E : Subfield Qbar, (∀ a ∈ E, O.valuation a < 1 → O.valuation a ≤ O.valuation (p : Qbar)) ∧
      ∀ (χ : Polynomial Qbar) (a : Qbar), χ.Monic → (∀ i, χ.coeff i ∈ E ∧ χ.coeff i ∈ O) → χ.eval a = 0 →
        O.valuation (χ.derivative.eval a) = 1 → a ∈ E := by
  classical
  have hpQ : (p : Qbar) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hp0 : O.valuation (p : Qbar) ≠ 0 := O.valuation.ne_zero_iff.2 hpQ
  have hchain : ∀ c ⊆ {E : Subfield Qbar | A.HasPrimePowerValues O p E}, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ {E : Subfield Qbar | A.HasPrimePowerValues O p E}, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    intro x hx hx0
    obtain ⟨z, hz, hxz⟩ := (Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).1 hx
    exact (hc hz : A.HasPrimePowerValues O p z) x hxz hx0
  have hbase : (⊥ : IntermediateField ℚ Qbar).toSubfield ∈ {E : Subfield Qbar | A.HasPrimePowerValues O p E} := by
    intro x hx hx0
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    have hq : q ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
    obtain ⟨e₁, he₁⟩ := A.valuation_int_eq_prime_pow O hp h (Rat.num_ne_zero.2 hq)
    obtain ⟨e₂, he₂⟩ := A.valuation_nat_eq_prime_pow O hp h q.den_nz
    refine ⟨(e₁ : ℤ) - e₂, ?_⟩
    rw [eq_ratCast, Rat.cast_def, map_div₀, he₁, he₂, zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
  obtain ⟨E, -, hEMax⟩ := zorn_le_nonempty₀ _ hchain _ hbase
  have hE : A.HasPrimePowerValues O p E := hEMax.1
  refine ⟨E, fun x hx hWitness => ?_, fun χ a hm hc hr hd => ?_⟩
  · by_cases hx0 : x = 0
    · rw [hx0, O.valuation.map_zero]; exact zero_le'
    have hxMem : x ∈ O := (O.valuation_le_one_iff x).1 hWitness.le
    have h1 := A.div_prime_mem_of_valuation_lt_one2 O hp h hE ((A.mem_subfieldValuationRing_iff O).2 ⟨hx, hxMem⟩) hWitness
    have h2 : O.valuation (x / p) ≤ 1 := A.valuation_le_one_of_mem5 O ((A.mem_subfieldValuationRing_iff O).1 h1).2
    have h3 : x = x / p * p := (div_mul_cancel₀ x hpQ).symm
    rw [h3, O.valuation.map_mul]
    exact mul_le_of_le_one_left' h2
  · have haMem : a ∈ O := A.monic_root_mem_valuation_ring O hm (fun i => (hc i).2) hr
    have hsub : (χ.coeffs : Set Qbar) ⊆ A.subfieldValuationRing2 O E := fun c hc' => by
      obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc'
      exact (A.mem_subfieldValuationRing_iff O).2 (hc n)
    have hMapSubring : (χ.toSubring (A.subfieldValuationRing2 O E) hsub).map (A.subfieldValuationRing2 O E).subtype = χ := map_toSubring _ _ _
    have hSubringMonic : (χ.toSubring (A.subfieldValuationRing2 O E) hsub).Monic := (monic_toSubring _ _ _).2 hm
    have homogeneousEvaluation : ∀ f : (A.subfieldValuationRing2 O E)[X], A.evalSubfieldPolynomial O E a f = (f.map (A.subfieldValuationRing2 O E).subtype).eval a :=
      fun f => (eval_map _ _).symm
    have hEvalZero68 : A.evalSubfieldPolynomial O E a (χ.toSubring (A.subfieldValuationRing2 O E) hsub) = 0 := by rw [homogeneousEvaluation, hMapSubring]; exact hr
    have hDerivValOne : O.valuation (A.evalSubfieldPolynomial O E a (derivative (χ.toSubring (A.subfieldValuationRing2 O E) hsub))) = 1 := by
      rw [homogeneousEvaluation, ← derivative_map, hMapSubring]; exact hd
    have hT : ∀ y ∈ Subring.closure (insert a (E : Set Qbar)),
        ∃ g : (A.subfieldValuationRing2 O E)[X], ∃ m : ℕ, (p : Qbar) ^ m * y = A.evalSubfieldPolynomial O E a g := by
      intro y hy
      induction hy using Subring.closure_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨X, 0, by simp [A.evalSubfieldPolynomial]⟩
        · obtain ⟨m, hm'⟩ := A.eventually_prime_pow_mul_mem O hp hE hx
          have hmem : (p : Qbar) ^ m * x ∈ A.subfieldValuationRing2 O E :=
            (A.mem_subfieldValuationRing_iff O).2 ⟨mul_mem (pow_mem (natCast_mem E p) m) hx, hm' m le_rfl⟩
          exact ⟨C ⟨_, hmem⟩, m, by simp [A.evalSubfieldPolynomial]⟩
      | zero => exact ⟨0, 0, by simp [A.evalSubfieldPolynomial]⟩
      | one => exact ⟨1, 0, by simp [A.evalSubfieldPolynomial]⟩
      | add x y _ _ hx hy =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        obtain ⟨g₂, m₂, h₂⟩ := hy
        refine ⟨C ((p : A.subfieldValuationRing2 O E) ^ m₂) * g₁ + C ((p : A.subfieldValuationRing2 O E) ^ m₁) * g₂, m₁ + m₂, ?_⟩
        simp only [A.evalSubfieldPolynomial, eval₂_add, eval₂_mul, eval₂_pow, eval₂_natCast, eval₂_C, map_pow, map_natCast] at h₁ h₂ ⊢
        rw [← h₁, ← h₂]; ring
      | neg x _ hx =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        refine ⟨-g₁, m₁, ?_⟩
        simp only [A.evalSubfieldPolynomial, eval₂_neg] at h₁ ⊢
        rw [← h₁]; ring
      | mul x y _ _ hx hy =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        obtain ⟨g₂, m₂, h₂⟩ := hy
        refine ⟨g₁ * g₂, m₁ + m₂, ?_⟩
        simp only [A.evalSubfieldPolynomial, eval₂_mul] at h₁ h₂ ⊢
        rw [← h₁, ← h₂]; ring
    have hClosureVal : ∀ w ∈ Subring.closure (insert a (E : Set Qbar)), w ≠ 0 →
        ∃ k : ℤ, O.valuation w = O.valuation (p : Qbar) ^ k := by
      intro w hw hw0
      obtain ⟨g, m, hg⟩ := hT w hw
      have hg0 : A.evalSubfieldPolynomial O E a g ≠ 0 := by rw [← hg]; exact mul_ne_zero (pow_ne_zero _ hpQ) hw0
      obtain ⟨k, hk⟩ := A.eval_valuation_eq_prime_pow O hp h hE haMem _ hSubringMonic hEvalZero68 hDerivValOne g hg0
      refine ⟨(k : ℤ) - m, ?_⟩
      have h5 := congrArg O.valuation hg
      rw [O.valuation.map_mul, O.valuation.map_pow, hk] at h5
      rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast, ← h5, mul_div_cancel_left₀ _ (pow_ne_zero _ hp0)]
    have hClosureProp : A.HasPrimePowerValues O p (Subfield.closure (insert a (E : Set Qbar))) := by
      intro x hx hx0
      obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
      have hzNe : z ≠ 0 := by rintro rfl; exact hx0 (div_zero y)
      have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (zero_div z)
      obtain ⟨k₁, hk₁⟩ := hClosureVal y hy hy0
      obtain ⟨k₂, hk₂⟩ := hClosureVal z hz hzNe
      exact ⟨k₁ - k₂, by rw [map_div₀, hk₁, hk₂, zpow_sub₀ hp0]⟩
    have hle : E ≤ Subfield.closure (insert a (E : Set Qbar)) :=
      fun x hx => Subfield.subset_closure (Set.mem_insert_of_mem a hx)
    exact hEMax.2 hClosureProp hle (Subfield.subset_closure (Set.mem_insert a _))

end
end BoundContext
