/- Reading edition
Proves membership lemmas for the weight-bounded subspace `weightAtMost` and the
exact-weight subspace `exactWeight` in Witt coordinates:
`indexWeight_eq_sum_coordWeight` writes the index weight as a sum of coordinate
weights, `prod_pow_mem` and `prod_pow_mem_exactWeight` close both subspaces
under products of powers, `mem_weightAtMost_of_exact` embeds exact weight into
weight-at-most, and `eq_zero_of_exactWeight_neg` kills negative exact weight.
Evaluation at a Witt family whose coefficients are weighted by a factor `c`
scales weights by `c`: `ev_mem_weightAtMost_of_scaled` for `weightAtMost`
(assuming `0 ≤ c`) and `ev_mem_exactWeight_of_scaled` for `exactWeight`. The
final theorem, `ev_add_sub_linear_mem_relation`, subtracts the Taylor terms of
index weight below `1` from the evaluation at a perturbed family and shows the
remainder lies in `relationSpace p K n k r * weightAtMost p _ K 1 (c * γ)`.
-/

import P.Arithmetic.A.ArithmeticConstraintAndVanishingData
import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime]

section degrees
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

omit [Fact p.Prime] in
private theorem indexWeight_eq_sum_coordWeight (a : WittMultiIndex dep) :
    indexWeight p 1 a = ∑ v ∈ a.support, (a v : ℝ) * coordWeight p v := by
  rw [indexWeight, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, Pi.one_apply, one_mul]

private theorem one_mem_weightAtMost_zero : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K 1 0 := by
  simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K 1 0)) 0

private theorem one_mem_exactWeight_zero : (1 : CoordPolynomial K dep) ∈ exactWeight p dep K 1 0 := by
  simpa using weightedHomog_pow_mem (Submodule.zero_mem (exactWeight p dep K 1 0)) 0

private theorem prod_pow_mem {σ : Type} (s : Finset σ) (f : σ → CoordPolynomial K dep) (e : σ → ℕ)
    (β : σ → ℝ) (h : ∀ v ∈ s, f v ∈ weightAtMost p dep K 1 (β v)) :
    ∏ v ∈ s, f v ^ e v ∈ weightAtMost p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weightAtMost_zero
  | insert v s hWitness ih =>
    rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
    exact mul_mem_weightAtMost (pow_mem_weight_le (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

private theorem prod_pow_mem_exactWeight {σ : Type} (s : Finset σ) (f : σ → CoordPolynomial K dep) (e : σ → ℕ)
    (β : σ → ℝ) (h : ∀ v ∈ s, f v ∈ exactWeight p dep K 1 (β v)) :
    ∏ v ∈ s, f v ^ e v ∈ exactWeight p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_exactWeight_zero
  | insert v s hWitness ih =>
    rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
    exact weightedHomog_mul_mem (weightedHomog_pow_mem (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

private theorem mem_mono {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K 1 γ) :
    Q ∈ weightAtMost p dep K 1 γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans hγ

private theorem mem_weightAtMost_of_exact {γ : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ exactWeight p dep K 1 γ) :
    Q ∈ weightAtMost p dep K 1 γ :=
  mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hQ a ha).le

private theorem monomial_mem_exactWeight2 (I : WittMultiIndex dep) :
    (monomial I 1 : CoordPolynomial K dep) ∈ exactWeight p dep K 1 (indexWeight p 1 I) :=
  mem_exactWeight_iff.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

private theorem eq_zero_of_exactWeight_neg {γ : ℝ} (hγ : γ < 0) {Q : CoordPolynomial K dep}
    (hQ : Q ∈ exactWeight p dep K 1 γ) : Q = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
  have h0 := indexWeight_nonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [mem_exactWeight_iff.1 hQ a ha] at h0
  exact absurd h0 (not_le.2 hγ)
end degrees

section values
variable {K : Type} [Field K] {ι ι' : Type} (dep : ι → ℕ) (depPrime : ι' → ℕ)

theorem ev_mem_weightAtMost_of_scaled (z : CoordinateFamily p ι (CoordPolynomial K depPrime)) {c : ℝ} (hc : 0 ≤ c)
    (hz : ∀ l, ∀ j < dep l,
      (z l).coeff j ∈ weightAtMost p depPrime K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : CoordPolynomial K dep} {γ : ℝ} (hQ : Q ∈ weightAtMost p dep K 1 γ) : ev K dep z Q ∈ weightAtMost p depPrime K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_mono ?_ (prod_pow_mem a.support _ a (fun v => c * coordWeight p v)
    fun v _ => hz v.1.1 v.1.2 v.2))
  calc ∑ v ∈ a.support, (a v : ℝ) * (c * coordWeight p v) = c * indexWeight p 1 a := by
        rw [indexWeight_eq_sum_coordWeight, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ c * γ := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hQ a ha) hc

theorem ev_mem_exactWeight_of_scaled (z : CoordinateFamily p ι (CoordPolynomial K depPrime)) {c : ℝ}
    (hz : ∀ l, ∀ j < dep l,
      (z l).coeff j ∈ exactWeight p depPrime K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : CoordPolynomial K dep} {γ : ℝ} (hQ : Q ∈ exactWeight p dep K 1 γ) : ev K dep z Q ∈ exactWeight p depPrime K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h := prod_pow_mem_exactWeight a.support _ a (fun v => c * coordWeight p v) fun v _ => hz v.1.1 v.1.2 v.2
  have e : ∑ v ∈ a.support, (a v : ℝ) * (c * coordWeight p v) = c * γ := by
    rw [← mem_exactWeight_iff.1 hQ a ha, indexWeight_eq_sum_coordWeight, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e] at h
  exact h
end values

section taylor
variable {K : Type} [Field K] {ι κ : Type} {N n k : ℕ}

theorem ev_add_sub_linear_mem_relation (Q : CoordPolynomial K fun _ : Fin N => n) {γ c : ℝ} (hQ : Q ∈ exactWeight p _ K 1 γ)
    (hγ : γ ≤ k) (hc : 0 ≤ c) (evalFamily ε : CoordinateFamily p (Fin N) (CoordPolynomial K fun _ : ι => n))
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (E : CoordinateFamily p (Fin N) (CoordPolynomial K fun _ : κ => n))
    (hCoeffWeightBound : ∀ j, ∀ l < n, (evalFamily j).coeff l ∈ weightAtMost p _ K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n)))
    (hE : ∀ j, ∀ l < n, (E j).coeff l ∈ exactWeight p _ K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n))
    (hε : ∀ j,
      WittVector.truncate n (ε j) = WittVector.truncate n (CoordinateFamily.map (ev K _ r).toRingHom E j)) :
    ev K _ (evalFamily + ε) Q - ∑ I ∈ (wittAdditionPullback p _ K Q).support with indexWeight p 1 I < 1,
        ev K _ evalFamily (D p K I Q) * ev K _ ε (monomial I 1) ∈
      relationSpace p K n k r * weightAtMost p _ K 1 (c * γ) := by
  classical
  rw [AuxiliaryTheory.CoordinateModels.WittPolynomials.ev_add_taylor evalFamily ε Q subset_rfl,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => indexWeight p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  rw [Finset.mem_filter, not_lt] at hI
  have hD := diff_mem_weight_eq I hQ
  by_cases hWeightLeGamma : indexWeight p 1 I ≤ γ
  · have hEvalMonomialComp : ev K _ ε (monomial I 1) = ev K _ r (ev K _ E (monomial I 1)) := by
      rw [AuxiliaryTheory.CoordinateModels.WittPolynomials.ev_eq_of_truncate_eq (K := K) (dep := fun _ : Fin N => n) hε,
        AlgHom.toRingHom_eq_coe, ev_map_eq]
    have hEvalMonomialMem : ev K _ E (monomial I 1) ∈ exactWeight p (fun _ : κ => n) K 1 (indexWeight p 1 I) := by
      have h := ev_mem_exactWeight_of_scaled (fun _ : Fin N => n) (fun _ : κ => n) E (c := 1)
        (fun j l hl => by rw [one_mul]; exact hE j l hl) (monomial_mem_exactWeight2 I)
      rwa [one_mul] at h
    rw [mul_comm (ev K (fun _ : Fin N => n) evalFamily (D p K I Q))]
    refine Submodule.mul_mem_mul ?_ ?_
    · rw [hEvalMonomialComp]
      refine Submodule.mem_map_of_mem (f := (ev K (fun _ : κ => n) r).toLinearMap) ⟨?_, ?_⟩
      · exact mem_weightAtLeast_iff.2 fun a ha => (mem_exactWeight_iff.1 hEvalMonomialMem a ha).symm ▸ hI.2
      · exact mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hEvalMonomialMem a ha).trans_le (hWeightLeGamma.trans hγ)
    · refine mem_mono ?_ (ev_mem_weightAtMost_of_scaled (fun _ : Fin N => n) (fun _ : ι => n) evalFamily hc hCoeffWeightBound
        (mem_weightAtMost_of_exact hD))
      exact mul_le_mul_of_nonneg_left
        (sub_le_self _ (indexWeight_nonneg (ω := 1) (fun _ => zero_le_one) I)) hc
  · rw [eq_zero_of_exactWeight_neg (sub_neg.2 (not_le.1 hWeightLeGamma)) hD, map_zero, zero_mul]
    exact Submodule.zero_mem _
end taylor

end ArithBounds.SubspaceTheorem2

end
