/- Reading edition
Uses partial derivative degree, coefficient, and weighted homogeneity bounds to extract a
bounded vanishing relation with a nonvanishing partial derivative at a given point.
-/

import P.Arithmetic.W.WeightedMinorHeightReductions

namespace ArithmeticCore.WeightedCopyFamily

open MvPolynomial

variable {τ : Type}

private lemma coeff_add_single_ne_zero_of_pderiv {G : MvPolynomial τ ℤ} {s : τ} {m : τ →₀ ℕ}
    (h : (pderiv s G).coeff m ≠ 0) : G.coeff (m + Finsupp.single s 1) ≠ 0 := by
  rw [coeff_pderiv] at h
  exact left_ne_zero_of_mul h

private lemma sum_exponents_eq_degree2 (m : τ →₀ ℕ) : (m.sum fun _ e => e) = m.degree :=
  rfl

private lemma vars_pderiv_subset (G : MvPolynomial τ ℤ) (s : τ) : (pderiv s G).vars ⊆ G.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨m, hm, hCoeff⟩ := hi
  refine ⟨m + Finsupp.single s 1, mem_support_iff.mpr (coeff_add_single_ne_zero_of_pderiv (mem_support_iff.mp hm)), ?_⟩
  rw [Finsupp.mem_support_iff] at hCoeff ⊢
  rw [Finsupp.add_apply]
  omega

private lemma pderiv_ne_zero_of_mem_vars3 {G : MvPolynomial τ ℤ} {s : τ} (hs : s ∈ G.vars) : pderiv s G ≠ 0 := by
  classical
  rw [mem_vars_iff_mem_support] at hs
  obtain ⟨m, hm, hmCoeff⟩ := hs
  have hle : Finsupp.single s 1 ≤ m := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmCoeff)
  intro h
  have hc := congrArg (fun p => p.coeff (m - Finsupp.single s 1)) h
  simp only [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  simp at hc
  rcases hc with h0 | h0
  · exact mem_support_iff.mp hm h0
  · omega

private lemma total_degree_pderiv_le_of_le_succ {G : MvPolynomial τ ℤ} {d : ℕ} (s : τ) (hG : G.totalDegree ≤ d + 1) :
    (pderiv s G).totalDegree ≤ d := by
  refine Finset.sup_le fun m hm => ?_
  have h1 := le_totalDegree (mem_support_iff.mpr (coeff_add_single_ne_zero_of_pderiv (mem_support_iff.mp hm)))
  rw [sum_exponents_eq_degree2, map_add, Finsupp.degree_single] at h1
  rw [sum_exponents_eq_degree2]
  omega

private lemma nat_abs_coeff_pderiv_le {G : MvPolynomial τ ℤ} {d c : ℕ} (s : τ) (hG : G.totalDegree ≤ d)
    (hc : ∀ α, (G.coeff α).natAbs ≤ c) (m : τ →₀ ℕ) : ((pderiv s G).coeff m).natAbs ≤ c * d := by
  by_cases h : (pderiv s G).coeff m = 0
  · simp [h]
  have h1 := le_totalDegree (mem_support_iff.mpr (coeff_add_single_ne_zero_of_pderiv h))
  have h2 := Finsupp.le_degree s (m + Finsupp.single s 1)
  rw [sum_exponents_eq_degree2] at h1
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at h2
  rw [coeff_pderiv, Int.natAbs_mul]
  have h3 : ((m s : ℤ) + 1).natAbs = m s + 1 := by omega
  rw [h3]
  exact Nat.mul_le_mul (hc _) (by omega)

private lemma is_weighted_homogeneous_pderiv4 (β : τ → Bool) {G : MvPolynomial τ ℤ} {k : Bool → ℕ} (s : τ)
    (hG : G.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) :
    (pderiv s G).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) (k - Pi.single (β s) 1) := by
  intro m hm
  have h1 := hG (coeff_add_single_ne_zero_of_pderiv hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h1
  rw [← h1, add_tsub_cancel_right]

private lemma exists_mem_vars_of_aeval_eq_zero {F : Type} [Field F] [CharZero F] (x : τ → F) {G : MvPolynomial τ ℤ} (hG : G ≠ 0)
    (hx : aeval x G = 0) : ∃ l, l ∈ G.vars := by
  by_contra h
  push Not at h
  have hC : G = C (G.coeff 0) := vars_eq_empty_iff_eq_C.mp (Finset.eq_empty_of_forall_notMem h)
  have h0 : G.coeff 0 ≠ 0 := fun h0 => hG (by rw [hC, h0, C_0])
  rw [hC, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at hx
  exact h0 hx

private lemma exists_bounded_relation_with_simple_zero {F : Type} [Field F] [CharZero F] (β : τ → Bool) (x : τ → F) :
    ∀ (d c : ℕ) (k : Bool → ℕ) (G : MvPolynomial τ ℤ), G ≠ 0 →
      G.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k → G.totalDegree ≤ d →
      (∀ α, (G.coeff α).natAbs ≤ c) → aeval x G = 0 →
      ∃ (H' : MvPolynomial τ ℤ) (s : τ) (k' : Bool → ℕ), s ∈ G.vars ∧ H'.vars ⊆ G.vars ∧
        H'.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k' ∧ H'.totalDegree ≤ d ∧
        (∀ α, (H'.coeff α).natAbs ≤ c * d ^ d) ∧ aeval x H' = 0 ∧ aeval x (pderiv s H') ≠ 0 ∧
        (β s = true → ∀ l ∈ H'.vars, β l = true) := by
  intro d
  induction d with
  | zero =>
    intro c k G hG _ hd _ hx
    obtain ⟨l, hl⟩ := exists_mem_vars_of_aeval_eq_zero x hG hx
    have hC : G = C (G.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hd)
    rw [hC, vars_C] at hl
    exact absurd hl (Finset.notMem_empty l)
  | succ d ih =>
    intro c k G hG hk hd hc hx
    classical
    obtain ⟨s, hs, hbase⟩ : ∃ s ∈ G.vars, β s = true → ∀ l ∈ G.vars, β l = true := by
      by_cases hf : ∃ l ∈ G.vars, β l = false
      · obtain ⟨l, hl, hβ⟩ := hf
        exact ⟨l, hl, fun h => absurd (h.symm.trans hβ) (by decide)⟩
      · push Not at hf
        obtain ⟨l, hl⟩ := exists_mem_vars_of_aeval_eq_zero x hG hx
        exact ⟨l, hl, fun _ l' hl' => by simpa using hf l' hl'⟩
    by_cases h1 : aeval x (pderiv s G) = 0
    · obtain ⟨H', s', k', hs', hWitness, hk', hd', hc', h0, h2, hb⟩ :=
        ih (c * (d + 1)) _ (pderiv s G) (pderiv_ne_zero_of_mem_vars3 hs) (is_weighted_homogeneous_pderiv4 β s hk)
          (total_degree_pderiv_le_of_le_succ s hd) (nat_abs_coeff_pderiv_le s hd hc) h1
      refine ⟨H', s', k', vars_pderiv_subset G s hs', hWitness.trans (vars_pderiv_subset G s), hk', by omega,
        fun α => (hc' α).trans ?_, h0, h2, hb⟩
      rw [mul_assoc, pow_succ']
      exact Nat.mul_le_mul_left c (Nat.mul_le_mul_left (d + 1) (Nat.pow_le_pow_left (by omega) d))
    · refine ⟨G, s, k, hs, subset_rfl, hk, hd, fun α => (hc α).trans (Nat.le_mul_of_pos_right c (by positivity)),
        hx, h1, hbase⟩

theorem simple_relation_exists : existsSimpleVanishingRelation := by
  intro τ F _ _ _ _ β x e H hH hExistsK hx
  obtain ⟨⟨k, hk⟩, hRelation, hcoeff⟩ := hExistsK
  obtain ⟨H', s, k', hs, hWitness, hk', hd', hc', h0, h1, hb⟩ := exists_bounded_relation_with_simple_zero β x e e k H hH hk hRelation hcoeff hx
  have he : e ≤ (e + 1) ^ (e + 1) :=
    (Nat.le_succ e).trans (Nat.le_self_pow (Nat.succ_ne_zero e) (e + 1))
  refine ⟨H', s, hs, hWitness, ⟨⟨k', hk'⟩, hd'.trans he, fun α => (hc' α).trans ?_⟩, h0, h1, hb⟩
  rw [← pow_succ']
  exact Nat.pow_le_pow_left (Nat.le_succ e) (e + 1)

end ArithmeticCore.WeightedCopyFamily
