/- Reading edition
Uses a quartic polynomial and its constant term of norm one to obtain a constrained cubic
parameter satisfying j(α³ − 27) = α³(α³ − 24)³ for p ≠ 3.
-/

import P.Arithmetic.C.CubicTransferAndDiagonalCurveReductions

noncomputable section

namespace ArithmeticCore.PadicCubicGrowth

open Classical ArithmeticCore.ValuationComplexes Polynomial IntermediateField Module

namespace exists_cubic_parameter_for_j

theorem empty_or_norm_prod_lt_one {p : ℕ} [Fact p.Prime] (m : Multiset (PadicAlgCl p))
    (h : ∀ x ∈ m, ‖x‖ < 1) : m = 0 ∨ ‖m.prod‖ < 1 := by
  induction m using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons a s ih =>
    right
    have ha := h a (Multiset.mem_cons_self a s)
    rw [Multiset.prod_cons, norm_mul]
    rcases ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)) with hs | hs
    · simpa [hs] using ha
    · calc ‖a‖ * ‖s.prod‖ ≤ ‖a‖ * 1 :=
            mul_le_mul_of_nonneg_left hs.le (norm_nonneg a)
        _ < 1 := by simpa using ha

theorem norm_729_eq_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 3) : ‖(729 : PadicAlgCl p)‖ = 1 := by
  have h : (729 : PadicAlgCl p) = (((729 : ℕ) : ℚ_[p]) : PadicAlgCl p) := by
    rw [map_natCast]; norm_num
  rw [h, PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff]
  have h3 : Nat.Coprime p 3 := (Nat.coprime_primes (Fact.out) Nat.prime_three).2 hp
  have hCoprimePow := Nat.Coprime.pow_right 6 h3
  norm_num at hCoprimePow
  exact hCoprimePow

end exists_cubic_parameter_for_j

theorem exists_cubic_parameter_for_j : AdmissibleParameterForJ := by
  intro p _ j hp
  set Q : (PadicAlgCl p)[X] := (X + C 27) * (X + C 3) ^ 3 - C j * X with hQ
  have hDegreeFour : Q.natDegree = 4 := by rw [hQ]; compute_degree!
  have hMonicQ : Q.Monic := by rw [hQ]; monicity!
  have hSplitsQ : Q.Splits := IsAlgClosed.splits Q
  have h0 := hSplitsQ.coeff_zero_eq_prod_roots_of_monic hMonicQ
  have hc : Q.coeff 0 = 729 := by
    rw [coeff_zero_eq_eval_zero, hQ]; simp; norm_num
  have hn : ‖Q.roots.prod‖ = 1 := by
    have := congrArg norm h0
    rw [hc, exists_cubic_parameter_for_j.norm_729_eq_one hp, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul] at this
    exact this.symm
  obtain ⟨γ, hRootMem, hγ⟩ : ∃ γ ∈ Q.roots, 1 ≤ ‖γ‖ := by
    by_contra hcon
    push Not at hcon
    rcases exists_cubic_parameter_for_j.empty_or_norm_prod_lt_one Q.roots hcon with h | h
    · obtain ⟨x, hx⟩ := IsAlgClosed.exists_root Q (by
        rw [degree_eq_natDegree hMonicQ.ne_zero, hDegreeFour]; decide)
      have hm := (mem_roots hMonicQ.ne_zero).2 hx
      rw [h] at hm
      simp at hm
    · linarith
  have heq : (γ + 27) * (γ + 3) ^ 3 - j * γ = 0 := by
    have := (mem_roots hMonicQ.ne_zero).1 hRootMem
    simpa [hQ] using this
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (γ + 27) (by norm_num : 0 < 3)
  refine ⟨α, ?_, ?_⟩
  · have h3 : ‖α ^ 3 - 27‖ = ‖γ‖ := by rw [hα, add_sub_cancel_right]
    by_cases hα1 : 1 < ‖α‖
    · exact Or.inr hα1
    · push Not at hα1
      refine Or.inl ⟨hα1, le_antisymm ?_ (h3 ▸ hγ)⟩
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hα1
      · rw [norm_neg]; simpa using IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
  · rw [hα]; linear_combination (-1 : PadicAlgCl p) * heq

end ArithmeticCore.PadicCubicGrowth
