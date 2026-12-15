/- Reading edition
Develops minimum-weight and leading weighted-homogeneous component properties for algebra
homomorphisms on multivariate polynomials, then applies truncated Witt-vector addition to
compute the leading weighted component of evaluated Witt coordinate perturbations.
-/

import P.ExplicitBounds.W.WeightedWittPerturbationAndAuxiliaryBounds

section

noncomputable section

namespace ArithBounds.ProjectiveEstimates.OrderedLevels

open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

section Weight

variable {σ τ S : Type} [CommRing S] (wt : σ → ℕ)

private def weightAtLeast2 (n : ℕ) (P : MvPolynomial σ S) : Prop :=
  ∀ a ∈ P.support, n ≤ Finsupp.weight wt a

private lemma weightAtLeast_zero (n : ℕ) : weightAtLeast2 wt n (0 : MvPolynomial σ S) := by
  simp [weightAtLeast2]

private lemma weightAtLeast_add {n : ℕ} {P Q : MvPolynomial σ S} (hP : weightAtLeast2 wt n P)
    (hQ : weightAtLeast2 wt n Q) : weightAtLeast2 wt n (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma weightAtLeast_of_le {n n' : ℕ} (h : n ≤ n') {P : MvPolynomial σ S}
    (hP : weightAtLeast2 wt n' P) : weightAtLeast2 wt n P :=
  fun a ha => h.trans (hP a ha)

private lemma weightAtLeast_mul {n n' : ℕ} {P Q : MvPolynomial σ S} (hP : weightAtLeast2 wt n P)
    (hQ : weightAtLeast2 wt n' Q) : weightAtLeast2 wt (n + n') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma weightAtLeast_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ S) {n : ℕ}
    (h : ∀ i ∈ s, weightAtLeast2 wt n (f i)) : weightAtLeast2 wt n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightAtLeast_zero wt n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact weightAtLeast_add wt (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

private lemma isWeightedHomogeneous_weightAtLeast {n : ℕ} {P : MvPolynomial σ S}
    (h : IsWeightedHomogeneous wt P n) : weightAtLeast2 wt n P :=
  fun _ ha => (h (mem_support_iff.1 ha)).ge

private lemma component_eq_zero_of_weightAtLeast {n : ℕ} {P : MvPolynomial σ S} (h : weightAtLeast2 wt (n + 1) P) :
    weightedHomogeneousComponent wt n P = 0 := by
  classical
  ext d
  by_cases hd : Finsupp.weight wt d = n
  · have hP : P.coeff d = 0 := by
      by_contra hNonzero
      have := h d (mem_support_iff.2 hNonzero)
      omega
    simp [coeff_weightedHomogeneousComponent, hd, hP]
  · simp [coeff_weightedHomogeneousComponent, hd]

private def HasWeightedInitialForm (n : ℕ) (P Q : MvPolynomial σ S) : Prop :=
  IsWeightedHomogeneous wt Q n ∧ weightAtLeast2 wt (n + 1) (P - Q)

private lemma HasWeightedInitialForm.weight_at_least {n : ℕ} {P Q : MvPolynomial σ S} (h : HasWeightedInitialForm wt n P Q) :
    weightAtLeast2 wt n P := by
  have := weightAtLeast_add wt (isWeightedHomogeneous_weightAtLeast wt h.1) (weightAtLeast_of_le wt n.le_succ h.2)
  simpa using this

private lemma HasWeightedInitialForm.mul {n n' : ℕ} {P Q P' Q' : MvPolynomial σ S} (h : HasWeightedInitialForm wt n P Q)
    (h' : HasWeightedInitialForm wt n' P' Q') : HasWeightedInitialForm wt (n + n') (P * P') (Q * Q') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  have e : P * P' - Q * Q' = (P - Q) * P' + Q * (P' - Q') := by ring
  rw [e]
  refine weightAtLeast_add wt ?_ ?_
  · exact weightAtLeast_of_le wt (by omega) (weightAtLeast_mul wt h.2 (h'.weight_at_least wt))
  · exact weightAtLeast_of_le wt (by omega) (weightAtLeast_mul wt (isWeightedHomogeneous_weightAtLeast wt h.1) h'.2)

private lemma HasWeightedInitialForm.pow {n : ℕ} {P Q : MvPolynomial σ S} (h : HasWeightedInitialForm wt n P Q) (k : ℕ) :
    HasWeightedInitialForm wt (k * n) (P ^ k) (Q ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    exact ⟨isWeightedHomogeneous_one S wt, by rw [sub_self]; exact weightAtLeast_zero wt _⟩
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ih.mul wt h

variable (coordWeight5 : τ → ℕ)

private lemma leadingTerm_map_monomial (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, HasWeightedInitialForm coordWeight5 (wt v) (f (X v)) (g (X v))) (a : σ →₀ ℕ) (c : S) :
    HasWeightedInitialForm coordWeight5 (Finsupp.weight wt a) (f (monomial a c)) (g (monomial a c)) := by
  induction a using Finsupp.induction with
  | zero =>
    simp only [map_zero, monomial_zero', algHom_C, algebraMap_eq]
    exact ⟨isWeightedHomogeneous_C coordWeight5 c, by rw [sub_self]; exact weightAtLeast_zero coordWeight5 _⟩
  | single_add v k a _ _ ih =>
    rw [monomial_single_add, map_mul, map_mul, map_pow, map_pow, map_add, Finsupp.weight_single,
      smul_eq_mul]
    exact ((hX v).pow coordWeight5 k).mul coordWeight5 ih

private lemma leading_component_map_monomial (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, HasWeightedInitialForm coordWeight5 (wt v) (f (X v)) (g (X v))) {n : ℕ} (a : σ →₀ ℕ) (c : S)
    (ha : n ≤ Finsupp.weight wt a) :
    weightAtLeast2 coordWeight5 n (f (monomial a c)) ∧ weightedHomogeneousComponent coordWeight5 n (f (monomial a c)) =
      g (weightedHomogeneousComponent wt n (monomial a c)) := by
  classical
  have hc := leadingTerm_map_monomial wt coordWeight5 f g hX a c
  refine ⟨weightAtLeast_of_le coordWeight5 ha (hc.weight_at_least coordWeight5), ?_⟩
  rcases ha.eq_or_lt with h | h
  · rw [weightedHomogeneousComponent_eq_self (isWeightedHomogeneous_monomial wt a c h.symm)]
    rw [← h] at hc
    have e : f (monomial a c) = g (monomial a c) + (f (monomial a c) - g (monomial a c)) := by
      ring
    rw [e, map_add, weightedHomogeneousComponent_eq_self hc.1, component_eq_zero_of_weightAtLeast coordWeight5 hc.2,
      add_zero]
  · rw [weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial wt a c rfl)),
]
    simp only [h.ne, ↓reduceIte, map_zero]
    exact component_eq_zero_of_weightAtLeast coordWeight5 (weightAtLeast_of_le coordWeight5 h (hc.weight_at_least coordWeight5))

private lemma leading_component_map (f g : MvPolynomial σ S →ₐ[S] MvPolynomial τ S)
    (hX : ∀ v, HasWeightedInitialForm coordWeight5 (wt v) (f (X v)) (g (X v))) {n : ℕ} {P : MvPolynomial σ S}
    (hP : weightAtLeast2 wt n P) :
    weightAtLeast2 coordWeight5 n (f P) ∧
      weightedHomogeneousComponent coordWeight5 n (f P) = g (weightedHomogeneousComponent wt n P) := by
  classical
  rw [P.as_sum]
  simp only [map_sum]
  exact ⟨weightAtLeast_sum coordWeight5 _ _ fun a ha => (leading_component_map_monomial wt coordWeight5 f g hX a _ (hP a ha)).1,
    Finset.sum_congr rfl fun a ha => (leading_component_map_monomial wt coordWeight5 f g hX a _ (hP a ha)).2⟩

end Weight

private lemma wittVector_add_coeff_congr {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ)
    (A B B' : WittVector p R) (h : ∀ i < n, B.coeff i = B'.coeff i) (j : ℕ) (hj : j < n) :
    (A + B).coeff j = (A + B').coeff j := by
  have hB : WittVector.truncate n B = WittVector.truncate n B' := by
    ext i
    simp only [WittVector.coeff_truncate]
    exact h i i.2
  have e : WittVector.truncate n (A + B) = WittVector.truncate n (A + B') := by
    rw [map_add, map_add, hB]
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) e
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

private lemma map_shifted_wittVariables_coeff {p : ℕ} [Fact p.Prime] {m : ℕ} {S ι κ : Type} [CommRing S]
    (x : CoordinateFamily p ι S) (x' : CoordinateFamily p ι (CoordPolynomial S fun _ : κ => m + 1))
    (φ : CoordPolynomial S (fun _ : ι => m + 1) →+* CoordPolynomial S fun _ : κ => m + 1) (hC : ∀ s, φ (C s) = C s)
    (hPhiX4 : ∀ v : CoordIndex (fun _ : ι => m + 1),
      φ (X v) = (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2)
    (l : ι) (j : ℕ) (hj : j < m + 1) :
    (WittVector.map φ (WittVector.map C (x l) + wittVariables p (fun _ : ι => m + 1) S l)).coeff j =
      (x' l).coeff j := by
  have hA : WittVector.map φ (WittVector.map C (x l)) = WittVector.map C (x l) :=
    WittVector.ext fun n => by simp [WittVector.map_coeff, hC]
  have e : x' l = WittVector.map C (x l) + (x' l - WittVector.map C (x l)) := by ring
  rw [map_add, hA, e]
  refine wittVector_add_coeff_congr (m + 1) _ _ _ (fun i hi => ?_) j hj
  simp only [WittVector.map_coeff, wittVariables, WittVector.coeff_mk, hi, ↓reduceDIte]
  exact hPhiX4 ⟨(l, i), hi⟩

theorem witt_leading_component_pullback : perturbationInitialFormFormula := by
  intro p _ m K S ι κ _ _ _ _ Q x J x' w hQ hShift
  let φ : CoordPolynomial S (fun _ : ι => m + 1) →ₐ[S] CoordPolynomial S fun _ : κ => m + 1 :=
    aeval fun v => (x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2
  have hEvShift : ev K _ x' Q = φ (shift p m x Q) := by
    have h1 : φ (shift p m x Q) = (φ.restrictScalars K) (shift p m x Q) := rfl
    rw [h1, shift, ev_map_eq]
    unfold ev
    congr 2
    funext v
    exact (map_shifted_wittVariables_coeff x x' φ (fun s => by simp [φ]) (fun v => by simp [φ]) v.1.1 v.1.2
      v.2).symm
  have hX : ∀ v : CoordIndex (fun _ : ι => m + 1),
      HasWeightedInitialForm (fun v : CoordIndex (fun _ : κ => m + 1) => perturbationWeight p m v.1.2) (perturbationWeight p m v.1.2)
        (φ (X v)) (ratio_scalar_descends p m J (X v)) := by
    intro v
    refine ⟨?_, ?_⟩
    · simp only [ratio_scalar_descends, aeval_X]
      exact IsWeightedHomogeneous.sum _ _ _ fun k _ =>
        (isWeightedHomogeneous_X S (fun v : CoordIndex (fun _ : κ => m + 1) => perturbationWeight p m v.1.2)
          _).C_mul _
    · change RationalPairAbove p m (perturbationWeight p m v.1.2 + 1) (φ (X v) - ratio_scalar_descends p m J (X v))
      simpa [φ, aeval_X] using hShift v
  rw [hEvShift]
  exact leading_component_map (fun v : CoordIndex (fun _ : ι => m + 1) => perturbationWeight p m v.1.2) _ φ (ratio_scalar_descends p m J)
    hX hQ

end ArithBounds.ProjectiveEstimates.OrderedLevels
