/- Reading edition
Derives a bound on horizontal separation from partial derivative values and vertical
separation under support restrictions isolating the leading monomial xᵏyᵏ.
-/

module
public import P.Arithmetic.Q.QuadraticBoxSeparation
public import P.Arithmetic.D.DerivativeCoefficientsAndEvaluationSplit

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2

open MvPolynomial

theorem horizontal_gap_of_partial_bounds : EvenCaseSpacingBound := by
  classical
  intro F k e hk he hF hAuxBound6
  obtain ⟨mk, hAuxBound6, hDerived3, hStabSpec⟩ := hAuxBound6
  set h := (pderiv 0)^[k - 2] F with hh
  set mt : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 k with hmt
  have hMtAux : mt 0 = 2 := by simp [hmt]
  have hMtOne : mt 1 = k := by simp [hmt]
  have hshift : ∀ m : Fin 2 →₀ ℕ, (m + Finsupp.single 0 (k - 2) : Fin 2 →₀ ℕ) 0 = m 0 + (k - 2) ∧
      (m + Finsupp.single 0 (k - 2) : Fin 2 →₀ ℕ) 1 = m 1 := by
    intro m; simp
  have hsupp : ∀ m ∈ h.support, (m 0 + m 1 ≤ k + 1 ∧ ¬ (m 0 = 1 ∧ m 1 = k)) ∨ m = mt := by
    intro m hm
    obtain ⟨r, -, hc⟩ := BoxSeparation.exists_coeff_iterate_pderiv_zero_eq_mul (k - 2) F m
    have hLeading2 : m + Finsupp.single 0 (k - 2) ∈ F.support := by
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      intro h0; apply hm; rw [hc, h0, zero_mul]
    obtain ⟨h1, h2⟩ := hF _ hLeading2
    obtain ⟨a0, a1⟩ := hshift m
    rw [a0, a1] at h1 h2
    rcases h1 with h1 | ⟨h1, hFirst⟩
    · left; omega
    · right; ext i; fin_cases i <;> simp [hmt] <;> omega
  have hmem : mt ∈ h.support := by
    obtain ⟨r, hr, hc⟩ := BoxSeparation.exists_coeff_iterate_pderiv_zero_eq_mul (k - 2) F mt
    have hBaseCase2 : mt + Finsupp.single 0 (k - 2) = mk := by
      ext i; fin_cases i <;> simp [hmt] <;> omega
    rw [MvPolynomial.mem_support_iff] at hAuxBound6 ⊢
    rw [hc, hBaseCase2]
    exact mul_ne_zero hAuxBound6 hr
  obtain ⟨C, hOneLe2, hC⟩ := BoxSeparation.abs_sub_le_of_small_box_values k (h.coeff mt) (MvPolynomial.mem_support_iff.mp hmem)
    ((h.support.erase mt).filter fun m => m 0 = 0) ((h.support.erase mt).filter fun m => ¬ m 0 = 0)
    h.coeff (fun m => m 0) (fun m => m 1)
    (fun m hm => MvPolynomial.mem_support_iff.mp
      (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1))
    (by
      intro m hm m' hm' h1
      have h0 := (Finset.mem_filter.mp hm).2
      have hAtZero := (Finset.mem_filter.mp hm').2
      ext i; fin_cases i
      · simp only [Fin.zero_eta]; rw [h0, hAtZero]
      · exact h1)
    (by
      intro m hm
      obtain ⟨hm1, hm0⟩ := Finset.mem_filter.mp hm
      obtain ⟨hNonzero, hms⟩ := Finset.mem_erase.mp hm1
      rcases hsupp m hms with h1 | h1
      · exact ⟨by omega, h1⟩
      · exact absurd h1 hNonzero)
    he
  refine ⟨C, hOneLe2, fun B σ G s t hB hSigmaAction4 hσ hG hs ht hPeriod =>
    hC B σ G s t hB hSigmaAction4 hσ hG hs ht fun i => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hPeriod i
  refine ⟨h1, h2, h3, h4, ?_⟩
  have hWitness := BoxSeparation.eval_split_term_and_first_exponent h hmem (s i) (t i)
  rw [hMtAux, hMtOne] at hWitness
  rw [hWitness] at h5
  exact h5

end ArithmeticCore.Deduction2.BinaryValues2
