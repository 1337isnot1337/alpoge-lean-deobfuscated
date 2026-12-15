/- Reading edition
Proves that division by a suitably filtered monic polynomial preserves the remainder
filtration and lowers the quotient filtration by the weighted degree.
-/

module
public import P.Arithmetic.W.WeightedPolynomialBifiltration

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.RingBifiltration
open Polynomial
variable {T : Type*} [CommRing T] (Φ : RingBifiltration T)

private theorem exists_filtered_division_of_degree_lt [Nontrivial T] {w : ℕ} {D : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.Estimates6 w).F (w * D.natDegree) 0) (n : ℕ) :
    ∀ {a : ℤ} {b : ℕ} {N : T[X]}, N.degree < n → N ∈ (Φ.Estimates6 w).F a b →
      ∃ q r : T[X], q ∈ (Φ.Estimates6 w).F (a - w * D.natDegree) b ∧ r ∈ (Φ.Estimates6 w).F a b ∧
        r + D * q = N ∧ r.degree < D.degree := by
  induction n with
  | zero =>
    intro a b N hN hNF
    have h0 : N = 0 := by
      rw [← degree_eq_bot]
      exact WithBot.lt_coe_bot.mp hN
    subst h0
    exact ⟨0, 0, zero_mem _, zero_mem _, by simp, by
      rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact hm.ne_zero⟩
  | succ n ih =>
    intro a b N hN hNF
    by_cases hlt : N.degree < D.degree
    · exact ⟨0, N, zero_mem _, hNF, by simp, hlt⟩
    rw [not_lt] at hlt
    have hNNeZero : N ≠ 0 := by
      rintro rfl
      simp [hm.ne_zero] at hlt
    have hmn : D.natDegree ≤ N.natDegree := natDegree_le_natDegree hlt
    set k := N.natDegree - D.natDegree with hk
    set P : T[X] := C N.leadingCoeff * X ^ k with hP
    have hlc : N.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hNNeZero
    have hPMem : P ∈ (Φ.Estimates6 w).F (a - w * D.natDegree) b := by
      have h1 := (Φ.Estimates6 w).mul_mem (Φ.C_mem_weightedPolynomial w ((Φ.mem_weightedPolynomial_iff.1 hNF) N.natDegree))
        ((Φ.Estimates6 w).pow_mem_scaled_span (Φ.X_mem_weightedPolynomial w) k)
      convert h1 using 2
      · rw [hk, Nat.cast_sub hmn]; ring
      · simp
    have hMulMem : P * D ∈ (Φ.Estimates6 w).F a b := by
      convert (Φ.Estimates6 w).mul_mem hPMem hD using 2
      simp
    have hIndexWeightEq : (P * D).degree = N.degree := by
      rw [hm.degree_mul, hP, degree_C_mul_X_pow k hlc, degree_eq_natDegree hNNeZero,
        degree_eq_natDegree hm.ne_zero, hk]
      norm_cast
      omega
    have hsub : (N - P * D).degree < N.degree := by
      apply degree_sub_lt_left hIndexWeightEq.symm hNNeZero
      rw [leadingCoeff_mul_monic hm, hP, leadingCoeff_C_mul_X_pow]
    have hle : N.degree ≤ n := by
      rw [degree_eq_natDegree hNNeZero] at hN ⊢
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hN)
    obtain ⟨q, r, hq, hr, hrq, hrd⟩ := ih (hsub.trans_le hle) (sub_mem hNF hMulMem)
    refine ⟨q + P, r, add_mem hq hPMem, hr, ?_, hrd⟩
    rw [mul_add, ← add_assoc, hrq]
    ring

theorem modByMonic_mem_filtration {w : ℕ} {a : ℤ} {b : ℕ} {D N : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.Estimates6 w).F (w * D.natDegree) 0) (hN : N ∈ (Φ.Estimates6 w).F a b) :
    N %ₘ D ∈ (Φ.Estimates6 w).F a b := by
  cases subsingleton_or_nontrivial T
  · rwa [Subsingleton.elim (N %ₘ D) N]
  have hIndexWeightEq : N.degree < (N.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨q, r, -, hr, hrq, hrd⟩ := Φ.exists_filtered_division_of_degree_lt hm hD (N.natDegree + 1) hIndexWeightEq hN
  rwa [(div_modByMonic_unique q r hm ⟨hrq, hrd⟩).2]

theorem divByMonic_mem_filtration {w : ℕ} {a : ℤ} {b : ℕ} {D N : T[X]} (hm : D.Monic)
    (hD : D ∈ (Φ.Estimates6 w).F (w * D.natDegree) 0) (hN : N ∈ (Φ.Estimates6 w).F a b) :
    N /ₘ D ∈ (Φ.Estimates6 w).F (a - w * D.natDegree) b := by
  cases subsingleton_or_nontrivial T
  · rw [Subsingleton.elim (N /ₘ D) 0]; exact zero_mem _
  have hIndexWeightEq : N.degree < (N.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨q, r, hq, -, hrq, hrd⟩ := Φ.exists_filtered_division_of_degree_lt hm hD (N.natDegree + 1) hIndexWeightEq hN
  rwa [(div_modByMonic_unique q r hm ⟨hrq, hrd⟩).1]

end ArithmeticCore.FrobeniusProjectiveFiltration.RingBifiltration
