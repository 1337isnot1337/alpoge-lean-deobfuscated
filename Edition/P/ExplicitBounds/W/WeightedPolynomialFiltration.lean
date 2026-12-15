/- Reading edition
Constructs a multiplicative filtration by weighted polynomial degree and proves that
substitutions respecting variable weights preserve its bounds.
-/

import Q.AdditionalResults.W.WittAuxiliaryPolynomialSetup

noncomputable section

namespace ArithBounds

open WittAuxiliary

theorem pow_mem_filtration_mul {S : Type} [CommRing S] (Φ : Filtration2 S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact Φ.mul ih h

theorem prod_mem_filtration_sum {S ι : Type} [CommRing S] (Φ : Filtration2 S) (t : Finset ι) (a : ι → S) (w : ι → ℤ)
    (h : ∀ i ∈ t, a i ∈ Φ.F (w i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, w i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using Φ.one
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact Φ.mul (h i (Finset.mem_cons_self i t)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

open MvPolynomial

variable {σ R : Type} [CommRing R] (w : σ → ℕ)

def weightBoundSubgroup (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := by simp
  neg_mem' := by
    intro P hP b hb
    exact hP b (by rwa [support_neg] at hb)

theorem mem_tuple_weight_at_most {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ weightBoundSubgroup w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x :=
  Iff.rfl

theorem constant_mem_tuple_weight_at_most (a : R) : C a ∈ weightBoundSubgroup (σ := σ) w 0 := by
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp

theorem variable_mem_tuple_weight_at_most (v : σ) : (X v : MvPolynomial σ R) ∈ weightBoundSubgroup w (w v) := by
  intro b hb
  rw [X] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

def weightedDegreeFiltration : Filtration2 (MvPolynomial σ R) where
  F := weightBoundSubgroup w
  one := C_1 (R := R) ▸ constant_mem_tuple_weight_at_most w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)

theorem weighted_degree_filtration_monotone : Monotone (weightedDegreeFiltration (R := R) w).F :=
  fun _ _ hxy _ hP b hb => (hP b hb).trans hxy

theorem mem_iff_weighted_degeneration {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ weightBoundSubgroup w (N : ℤ) ↔ WeightedDegeneration w N P := by
  simp only [mem_tuple_weight_at_most, WeightedDegeneration, Nat.cast_le]

theorem monomial_subst_mem_weight_bound {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ weightBoundSubgroup w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ weightBoundSubgroup w' (Finsupp.weight w b) := by
  have h : _ ∈ weightBoundSubgroup w' _ := prod_mem_filtration_sum (weightedDegreeFiltration w') b.support (fun v => φ v ^ b v)
    (fun v => (b v * w v : ℕ)) fun v _ => by
      simpa using pow_mem_filtration_mul (weightedDegreeFiltration w') (hφ v) (b v)
  simpa [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum] using h

theorem aeval_mem_weight_bound2 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ weightBoundSubgroup w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ weightBoundSubgroup w x) :
    aeval φ Q ∈ weightBoundSubgroup w' x := by
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (weightedDegreeFiltration w').mul (constant_mem_tuple_weight_at_most w' (Q.coeff b))
    (monomial_subst_mem_weight_bound w w' φ hφ b)
  rw [zero_add] at h
  exact weighted_degree_filtration_monotone w' (hQ b hb) h

end ArithBounds
