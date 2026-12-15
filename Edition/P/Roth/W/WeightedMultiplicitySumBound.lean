/- Reading edition
Shows that if pairwise coprime weighted homogeneous factors hₛ^mₛ divide a nonzero
weighted form of weight w then ∑ δₛ·mₛ ≤ w.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications
public import Q.AdditionalResults.P.PolynomialCoefficientBasics

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open MvPolynomial

private theorem isRelPrime_prod {α ι : Type*} [CommMonoid α] [DecompositionMonoid α] (x : α)
    (y : ι → α) (S : Finset ι) (hy : ∀ s ∈ S, IsRelPrime x (y s)) : IsRelPrime x (∏ s ∈ S, y s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact isRelPrime_one_right
  | @insert t S htS ih =>
    rw [Finset.prod_insert htS]
    exact (hy t (Finset.mem_insert_self t S)).mul_right (ih fun s hs => hy s (Finset.mem_insert_of_mem hs))

private theorem weight_le_of_factor_weight {σ K : Type*} [Field K] {w : σ → ℕ} {P g : MvPolynomial σ K} {D n : ℕ}
    (hP : P.IsWeightedHomogeneous w D) (hf : (P * g).IsWeightedHomogeneous w n) (h0 : P * g ≠ 0) :
    D ≤ n := by
  classical
  have hP0 : P ≠ 0 := left_ne_zero_of_mul h0
  have hg0 : g ≠ 0 := right_ne_zero_of_mul h0
  obtain ⟨v, hWitness⟩ := MvPolynomial.ne_zero_iff.1 hg0
  have hc0 : weightedHomogeneousComponent w (Finsupp.weight w v) g ≠ 0 := by
    intro e
    have e' := WittAuxiliary.coeff_congr v e
    rw [coeff_weightedHomogeneousComponent, if_pos rfl, WittAuxiliary.coeff_zero_poly] at e'
    exact hWitness e'
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 (mul_ne_zero hP0 hc0)
  have key : (P * weightedHomogeneousComponent w (Finsupp.weight w v) g).coeff d =
      if Finsupp.weight w d = D + Finsupp.weight w v then (P * g).coeff d else 0 := by
    rw [coeff_mul, coeff_mul]
    split_ifs with hdAux
    · refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [coeff_weightedHomogeneousComponent]
      split_ifs with hk
      · rfl
      · by_cases h1 : P.coeff q.1 = 0
        · rw [h1, zero_mul, zero_mul]
        · exfalso
          apply hk
          have e1 := hP h1
          have e2 : Finsupp.weight w d = Finsupp.weight w q.1 + Finsupp.weight w q.2 := by
            rw [← (by first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hq | simpa using hq : q.1 + q.2 = d), map_add]
          omega
    · refine Finset.sum_eq_zero (fun q hq => ?_)
      rw [coeff_weightedHomogeneousComponent]
      split_ifs with hk
      · by_cases h1 : P.coeff q.1 = 0
        · rw [h1, zero_mul]
        · exfalso
          apply hdAux
          have e1 := hP h1
          have e2 : Finsupp.weight w d = Finsupp.weight w q.1 + Finsupp.weight w q.2 := by
            rw [← (by first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hq | simpa using hq : q.1 + q.2 = d), map_add]
          omega
      · rw [mul_zero]
  rw [key] at hd
  split_ifs at hd with hdAux
  · have := hf hd
    omega
  · exact absurd rfl hd

theorem weighted_multiplicity_sum_le : CoprimeFactorWeightBound := by
  intro p _ a b w r f h δ m _ _ hfNeZero2 hf hh hrel
  classical
  have hDivEq2 : ∀ S : Finset (Fin r), ∏ s ∈ S, h s ^ m s ∣ f := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact one_dvd f
    | @insert t S htS ih =>
      rw [Finset.prod_insert htS]
      refine IsRelPrime.mul_dvd ?_ (hh t).2 ih
      refine isRelPrime_prod _ _ _ (fun s hs => ?_)
      have htSpec : t ≠ s := fun e => htS (e ▸ hs)
      exact (hrel htSpec).pow_left.pow_right
  obtain ⟨g, hg⟩ := hDivEq2 Finset.univ
  have hP : (∏ s, h s ^ m s).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (∑ s, δ s * m s) :=
    IsWeightedHomogeneous.prod Finset.univ (fun s => h s ^ m s) (fun s => δ s * m s) (fun s _ => by
      have := ((hh s).1).pow (m s)
      rwa [smul_eq_mul, mul_comm] at this)
  rw [hg] at hf hfNeZero2
  exact weight_le_of_factor_weight hP hf hfNeZero2

end ArithmeticCore.Roth2.MonicPolynomialData
