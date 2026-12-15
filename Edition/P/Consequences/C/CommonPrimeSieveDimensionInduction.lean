/- Reading edition
Establishes the common prime sieve bound in dimension zero using a nonzero constant
polynomial, then applies the assumed induction step in every dimension.
-/

module
public import P.Consequences.S.SieveAndSquarefreeStatementChain

@[expose] public section

noncomputable section

namespace ArithmeticResults

open Finset

private lemma exists_ne_zero_of_coprime_family {n s : ℕ}
    {G : Fin s → MvPolynomial (Fin n) ℤ} (hG : IsCoprimeOverRat G) : ∃ j, G j ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have h0 : IsUnit (0 : MvPolynomial (Fin n) ℚ) := hG 0 fun i => by simp [h i]
  exact not_isUnit_zero h0

private lemma common_prime_sieve_dimension_zero : CommonPrimeSieveBound 0 := by
  intro s G hG η _
  obtain ⟨j, hj⟩ := exists_ne_zero_of_coprime_family hG
  set c : ℤ := (G j).coeff 0 with hc
  have hc0 : c ≠ 0 := by
    intro h
    apply hj
    rw [MvPolynomial.eq_C_of_isEmpty (G j), ← hc, h, map_zero]
  have heval : ∀ x : Fin 0 → ℤ, MvPolynomial.eval x (G j) = c := by
    intro x
    rw [MvPolynomial.eq_C_of_isEmpty (G j), MvPolynomial.eval_C]
  refine ⟨(c.natAbs : ℝ) + 1, fun z hz => ⟨0, fun X _ a b _ => ?_⟩⟩
  have hZPos : (0 : ℝ) < z := by exact_mod_cast hz
  have hcard0 : (0 : ℝ) ≤ #(Icc a b) := Nat.cast_nonneg _
  by_cases hValZero9 : commonLargePrimeCount G z a b = 0
  · rw [hValZero9, Nat.cast_zero]
    positivity
  · classical
    have hPrimeFilterCard : (filter (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
        ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)) (Icc a b)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      apply hValZero9
      unfold commonLargePrimeCount
      convert congrArg Finset.card h
      simp
    obtain ⟨x, hx⟩ := hPrimeFilterCard
    obtain ⟨_, p, _, hZLtP, hdvd⟩ := Finset.mem_filter.1 hx
    have hpc : (p : ℤ) ∣ c := heval x ▸ hdvd j
    have hPLeAbs : p ≤ c.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 hc0) (Int.natCast_dvd.1 hpc)
    have hZLeAbs : (z : ℝ) ≤ c.natAbs := by exact_mod_cast (hZLtP.trans_le hPLeAbs).le
    have hOneLeDiv : 1 ≤ ((c.natAbs : ℝ) + 1) / z := by
      rw [le_div_iff₀ hZPos]
      linarith
    have hle : (commonLargePrimeCount G z a b : ℝ) ≤ #(Icc a b) := by
      unfold commonLargePrimeCount
      exact_mod_cast Finset.card_filter_le _ _
    calc (commonLargePrimeCount G z a b : ℝ) ≤ #(Icc a b) := hle
      _ = 1 * #(Icc a b) := (one_mul _).symm
      _ ≤ ((c.natAbs : ℝ) + 1) / z * #(Icc a b) :=
        mul_le_mul_of_nonneg_right hOneLeDiv hcard0

theorem sieve_step_implies_all_dimensions : SieveStepImpliesAllDims := by
  intro offset n
  induction n with
  | zero => exact common_prime_sieve_dimension_zero
  | succ n ih => exact offset n ih

end ArithmeticResults
