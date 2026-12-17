/- Reading edition
`indexWeight_single_unit` computes the weight of a single-coordinate multi-index, and
`ev_monomial_single_add` factors one coordinate power out of an evaluated monomial.
`clear_inverse_monomial_mem_filtration` assumes `v * u = 1`, puts the Teichmüller lift
of `u` in the added `none` coordinate, and shows that multiplying the evaluated monomial
by `v ^ N` lands in `evaluatedFiltration` at the stated weight, provided the multi-index
weight is at most `N * (p / p ^ n)`. `ev_teichmuller_monomial_cases` shows such an
evaluated monomial is either zero or `u ^ m` times a monomial evaluated only on the
original coordinates, with the corresponding weight equality.
`clear_teichmuller_inverse_weight` proves the imported `clearInverseWeightStatement` by
summing this clearing step over the monomials of a weight-bounded polynomial.
-/

import P.ExplicitBounds.E.EvaluatedWittFiltrationLaws

section

namespace ArithBounds.WittChartReduction

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials

private theorem indexWeight_single_unit {p : ℕ} {ι : Type} {dep : ι → ℕ} (w : CoordIndex dep) (e : ℕ) :
    indexWeight p (1 : ι → ℝ) (Finsupp.single w e) = e * coordWeight p w := by
  simp [indexWeight, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem ev_monomial_single_add {p : ℕ} {K : Type} [Field K] {ι S : Type} [CommRing S]
    [Algebra K S] {dep : ι → ℕ} (z : ι → WittVector p S) (w : CoordIndex dep) (e : ℕ) (a : WittMultiIndex dep) :
    ev K dep z (MvPolynomial.monomial (Finsupp.single w e + a) 1) =
      (z w.1.1).coeff w.1.2 ^ e * ev K dep z (MvPolynomial.monomial a 1) := by
  rw [MvPolynomial.monomial_single_add, map_mul, map_pow]
  simp [ev]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

private theorem clear_inverse_monomial_mem_filtration (x : η → WittVector p S) {v u : S} {c : ℕ}
    (hvu : v * u = 1) (hWitness : v ∈ evaluatedFiltration p K n x (c * (p / p ^ n))) (a : WittMultiIndex fun _ : Option η => n)
    (N : ℕ) (hN : indexWeight p 1 a ≤ N * (p / p ^ n)) :
    v ^ N * ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
        (MvPolynomial.monomial a 1) ∈ evaluatedFiltration p K n x (c * N * (p / p ^ n) + indexWeight p 1 a) := by
  have hq : (0 : ℝ) < p / p ^ n := by have := (Fact.out : p.Prime).pos; positivity
  induction a using Finsupp.induction generalizing N with
  | zero =>
    have h := pow_mem2 hWitness N
    rw [show (N : ℝ) * (c * (p / p ^ n)) = c * N * (p / p ^ n) by ring] at h
    simpa [indexWeight] using h
  | single_add w e a _ he ih =>
    rw [ev_monomial_single_add]
    rw [multiIndexWeight_add, indexWeight_single_unit] at hN ⊢
    have ha : 0 ≤ indexWeight p 1 a := indexWeight_nonneg (fun _ => zero_le_one) a
    obtain ⟨⟨_ | l, j⟩, hj⟩ := w
    · obtain rfl | hj0 := j.eq_zero_or_pos
      swap
      · simp [WittVector.teichmuller_coeff_pos (p := p) u j hj0, zero_pow he]
      have hCoordWeight : coordWeight (dep := fun _ : Option η => n) p ⟨(none, 0), hj⟩ = p / p ^ n := by simp [coordWeight]
      rw [hCoordWeight] at hN ⊢
      have heN : (e : ℝ) * (p / p ^ n) ≤ N * (p / p ^ n) := by linarith
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le (by exact_mod_cast le_of_mul_le_mul_right heN hq)
      simp only [Option.elim_none, WittVector.teichmuller_coeff_zero]
      rw [pow_add, mul_mul_mul_comm, ← mul_pow, hvu, one_pow, one_mul]
      refine monotone4 p K n x ?_ (ih N (by push_cast at hN; linarith))
      have : 0 ≤ (c : ℝ) * e * (p / p ^ n) + e * (p / p ^ n) := by positivity
      push_cast
      linarith
    · have hCoordWeight : coordWeight (dep := fun _ : η => n) p ⟨(l, j), hj⟩ =
          coordWeight (dep := fun _ : Option η => n) p ⟨(some l, j), hj⟩ := rfl
      have := coord_weight_pos (dep := fun _ : η => n) (p := p) ⟨(l, j), hj⟩
      have hx := pow_mem2 (coeff_mem2 K x (⟨(l, j), hj⟩ : CoordIndex fun _ : η => n)) e
      rw [mul_left_comm]
      convert mul_mem3 hx (ih N (by nlinarith)) using 2
      · rw [hCoordWeight]
        ring
      · rfl

variable (p K n) in
theorem ev_teichmuller_monomial_cases (x : η → WittVector p S) (u : S) (a : WittMultiIndex fun _ : Option η => n) :
    ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
        (MvPolynomial.monomial a 1) = 0 ∨
      ∃ (m : ℕ) (b : WittMultiIndex fun _ : η => n),
        ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
            (MvPolynomial.monomial a 1) = u ^ m * ev K _ x (MvPolynomial.monomial b 1) ∧
        indexWeight p 1 a = m * ((p : ℝ) / p ^ n) + indexWeight p 1 b := by
  induction a using Finsupp.induction with
  | zero => exact Or.inr ⟨0, 0, by simp, by simp [indexWeight]⟩
  | single_add w e a _ he ih =>
    rw [ev_monomial_single_add, multiIndexWeight_add, indexWeight_single_unit]
    rcases ih with h | ⟨m, b, h, hd⟩
    · exact Or.inl (by rw [h, mul_zero])
    obtain ⟨⟨_ | l, j⟩, hj⟩ := w
    · obtain rfl | hpos := j.eq_zero_or_pos
      · refine Or.inr ⟨e + m, b, ?_, ?_⟩
        · simp only [Option.elim_none, WittVector.teichmuller_coeff_zero]
          rw [h]
          ring
        · have hCoordWeight : coordWeight (dep := fun _ : Option η => n) p ⟨(none, 0), hj⟩ = p / p ^ n := by
            simp [coordWeight]
          rw [hCoordWeight, hd]
          push_cast
          ring
      · left
        simp [WittVector.teichmuller_coeff_pos (p := p) u j hpos, zero_pow he]
    · have hj' : j < n := hj
      let w : CoordIndex fun _ : η => n := ⟨(l, j), hj'⟩
      refine Or.inr ⟨m, Finsupp.single w e + b, ?_, ?_⟩
      · calc _ = (x l).coeff j ^ e * (u ^ m * ev K _ x (MvPolynomial.monomial b 1)) :=
              congrArg (fun t => (x l).coeff j ^ e * t) h
          _ = u ^ m * ((x l).coeff j ^ e * ev K _ x (MvPolynomial.monomial b 1)) := by ring
          _ = _ := congrArg (fun t => u ^ m * t) (ev_monomial_single_add x w e b).symm
      · rw [multiIndexWeight_add, indexWeight_single_unit, hd]
        have hCoordWeight : coordWeight p w = coordWeight (dep := fun _ : Option η => n) p ⟨(some l, j), hj⟩ := rfl
        rw [hCoordWeight]
        ring

theorem clear_teichmuller_inverse_weight : clearInverseWeightStatement := by
  intro p _ K _ _ n η S _ _ x v u c k hn hvu hWitness y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  have hVMem : v ∈ evaluatedFiltration p K n x (c * (p / p ^ n)) := by simpa [mul_div_assoc] using hWitness 0 hn
  have hk : ((k * p ^ (n - 1) : ℕ) : ℝ) * (p / p ^ n) = k := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have := (Fact.out : p.Prime).pos
    rw [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, pow_succ]
    field_simp
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hWeightLe : indexWeight p 1 a ≤ k := mem_weightAtMost_iff.1 hQ a ha
  rw [show MvPolynomial.monomial a (Q.coeff a) = Q.coeff a • MvPolynomial.monomial a 1 by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ (monotone4 p K n x ?_ (clear_inverse_monomial_mem_filtration x hvu hVMem a
    (k * p ^ (n - 1)) (by rwa [hk])))
  rw [mul_assoc, hk]
  push_cast
  linarith

end ArithBounds.WittChartReduction
