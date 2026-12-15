import RationalAbc.RecursiveGrid.ShiftData
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Weighted degree of a product and order after cancellation

Project 11, Q.M18194. Reading of Alpöge–Anonymous–Claude.
Send each variable Xᵥ to Xᵥ T^w(v). The coefficient of T^j is exactly
the part of weight j. Ordinary degree in T controls the upper bound.
Divisibility by a power of T controls the lower bound. In a domain,
the latter survives cancellation of a factor with nonzero constant term.

The monomial and filtration lemmas at lines 14–31, 230–260 and 275–316
are in RationalAbc.Weights.Filtration.
-/

open RationalAbcReading.WeightedCount.Support

noncomputable section
namespace RationalAbcReading.Preliminary.GridShift
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ R : Type*} [CommRing R] {w : σ → ℕ}
open Monomial

theorem UpperWeight.mono {N N' : ℕ} {P : MvPolynomial σ R} (h : UpperWeight w N P) (hN : N ≤ N') : UpperWeight w N' P :=
  fun a ha => (h a ha).trans hN
theorem LowerOrder.mono {s s' : ℕ} {P : MvPolynomial σ R} (h : LowerOrder w s P) (hs : s' ≤ s) : LowerOrder w s' P :=
  fun a ha => hs.trans (h a ha)
theorem UpperWeight.zero (N : ℕ) : UpperWeight w N (0 : MvPolynomial σ R) := fun a ha => by simp at ha
theorem LowerOrder.zero (s : ℕ) : LowerOrder w s (0 : MvPolynomial σ R) := fun a ha => by simp at ha
theorem LowerOrder.nonnegative (P : MvPolynomial σ R) : LowerOrder w 0 P := fun _ _ => Nat.zero_le _
theorem UpperWeight.C (N : ℕ) (c : R) : UpperWeight w N (C c : MvPolynomial σ R) := fun a ha => by
  rw [index_of_mem_C ha]; simp
theorem UpperWeight.add {N : ℕ} {P Q : MvPolynomial σ R} (h : UpperWeight w N P) (h' : UpperWeight w N Q) : UpperWeight w N (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h1 | h1
  exacts [h a h1, h' a h1]
theorem LowerOrder.add {s : ℕ} {P Q : MvPolynomial σ R} (h : LowerOrder w s P) (h' : LowerOrder w s Q) : LowerOrder w s (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h1 | h1
  exacts [h a h1, h' a h1]
theorem UpperWeight.neg {N : ℕ} {P : MvPolynomial σ R} (h : UpperWeight w N P) : UpperWeight w N (-P) :=
  fun a ha => h a (by simpa using ha)
theorem LowerOrder.neg {s : ℕ} {P : MvPolynomial σ R} (h : LowerOrder w s P) : LowerOrder w s (-P) :=
  fun a ha => h a (by simpa using ha)
theorem UpperWeight.smul {N : ℕ} {P : MvPolynomial σ R} (c : R) (h : UpperWeight w N P) : UpperWeight w N (c • P) := by
  intro a ha; apply h; rw [mem_support_iff] at ha ⊢; intro h0; apply ha; simp [coeff_smul, h0]
theorem LowerOrder.smul {s : ℕ} {P : MvPolynomial σ R} (c : R) (h : LowerOrder w s P) : LowerOrder w s (c • P) := by
  intro a ha; apply h; rw [mem_support_iff] at ha ⊢; intro h0; apply ha; simp [coeff_smul, h0]
theorem UpperWeight.sum {ι : Type*} {t : Finset ι} {N : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, UpperWeight w N (P i)) : UpperWeight w N (∑ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using UpperWeight.zero N
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem LowerOrder.sum {ι : Type*} {t : Finset ι} {s : ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, LowerOrder w s (P i)) : LowerOrder w s (∑ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using LowerOrder.zero s
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem UpperWeight.mul {N N' : ℕ} {P Q : MvPolynomial σ R} (h : UpperWeight w N P) (h' : UpperWeight w N' Q) :
    UpperWeight w (N + N') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact add_le_add (h b hb) (h' c hc)
theorem LowerOrder.mul {s s' : ℕ} {P Q : MvPolynomial σ R} (h : LowerOrder w s P) (h' : LowerOrder w s' Q) :
    LowerOrder w (s + s') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact add_le_add (h b hb) (h' c hc)
theorem UpperWeight.prod {ι : Type*} {t : Finset ι} {N : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, UpperWeight w (N i) (P i)) : UpperWeight w (∑ i ∈ t, N i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (UpperWeight.C (w := w) 0 (1 : R))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem LowerOrder.prod {ι : Type*} {t : Finset ι} {s : ι → ℕ} {P : ι → MvPolynomial σ R}
    (h : ∀ i ∈ t, LowerOrder w (s i) (P i)) : LowerOrder w (∑ i ∈ t, s i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (LowerOrder.nonnegative (w := w) (1 : MvPolynomial σ R))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem upperWeight_iff_totalDegree (N : ℕ) (P : MvPolynomial σ R) : UpperWeight w N P ↔ weightedTotalDegree w P ≤ N := by
  simp [UpperWeight, weightedTotalDegree, Finset.sup_le_iff]

namespace Grading
variable (w) in
def recordWeight : MvPolynomial σ R →ₐ[R] (MvPolynomial σ R)[X] :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ (w v)

theorem recordWeight_monomial (a : σ →₀ ℕ) (c : R) :
    recordWeight w (monomial a c) = Polynomial.C (monomial a c) * Polynomial.X ^ Finsupp.weight w a := by
  classical
  rw [recordWeight, aeval_monomial, monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    map_mul, map_prod, map_pow, Polynomial.algebraMap_apply, algebraMap_eq, smul_eq_mul]
  rw [mul_assoc]; congr 3
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _

theorem coeff_recordWeight (P : MvPolynomial σ R) (j : ℕ) :
    (recordWeight w P).coeff j = weightedHomogeneousComponent w j P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finset_sum_coeff, weightedHomogeneousComponent_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [recordWeight_monomial, Polynomial.coeff_C_mul_X_pow]
  by_cases h : Finsupp.weight w a = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem zero_of_recordWeight_eq_zero {P : MvPolynomial σ R} (h : recordWeight w P = 0) : P = 0 := by
  classical
  ext a
  have h1 := congrArg (fun q => q.coeff (Finsupp.weight w a)) h
  simp only [coeff_recordWeight, Polynomial.coeff_zero] at h1
  have := coeff_eq_of_eq a h1
  simpa [coeff_weightedHomogeneousComponent] using this

theorem natDegree_recordWeight {P : MvPolynomial σ R} (hP : P ≠ 0) :
    (recordWeight w P).natDegree = weightedTotalDegree w P := by
  classical
  have hsupport : P.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image P.support (Finsupp.weight w) hsupport
  have htop : weightedTotalDegree w P = Finsupp.weight w a :=
    le_antisymm (Finset.sup_le hmax) (le_weightedTotalDegree w ha)
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_recordWeight]
    exact weightedHomogeneousComponent_eq_zero _ _ hj
  · rw [coeff_recordWeight, htop]
    intro h0
    have := coeff_eq_of_eq a h0
    simp [coeff_weightedHomogeneousComponent] at this
    exact (mem_support_iff.1 ha) this

theorem lowerOrder_iff_dvd (s : ℕ) (P : MvPolynomial σ R) :
    LowerOrder w s P ↔ Polynomial.X ^ s ∣ recordWeight w P := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  constructor
  · intro h d hd
    rw [coeff_recordWeight]
    apply weightedHomogeneousComponent_eq_zero'
    intro a ha hw
    have := h a ha
    omega
  · intro h a ha
    by_contra hlt
    push_neg at hlt
    have h2 := h _ hlt
    rw [coeff_recordWeight] at h2
    have := coeff_eq_of_eq a h2
    simp [coeff_weightedHomogeneousComponent] at this
    exact (mem_support_iff.1 ha) this

open Classical in
theorem supported_iff_upperWeight_zero (t : Set σ) (P : MvPolynomial σ R) :
    P ∈ supported R t ↔ UpperWeight (fun v => if v ∈ t then 0 else 1) 0 P := by
  rw [mem_supported]
  constructor
  · intro h a ha
    rw [Nat.le_zero, Finsupp.weight_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro v hv
    have : v ∈ t := h (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨a, ha, hv⟩))
    simp [this]
  · intro h v hv
    obtain ⟨a, ha, hva⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 hv)
    by_contra hvt
    have h1 := h a ha
    rw [Nat.le_zero, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h1
    have h2 := h1 v hva
    simp [hvt] at h2
    exact (Finsupp.mem_support_iff.1 hva) h2
end Grading

open Grading

theorem weightedDegree_mul [IsDomain R] {P Q : MvPolynomial σ R} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    weightedTotalDegree w (P * Q) = weightedTotalDegree w P + weightedTotalDegree w Q := by
  rw [← natDegree_recordWeight (mul_ne_zero hP hQ), ← natDegree_recordWeight hP, ← natDegree_recordWeight hQ, map_mul]
  exact Polynomial.natDegree_mul (fun h => hP (zero_of_recordWeight_eq_zero h)) (fun h => hQ (zero_of_recordWeight_eq_zero h))
theorem UpperWeight.of_dvd [IsDomain R] {N : ℕ} {P Q : MvPolynomial σ R} (h : UpperWeight w N P) (hP : P ≠ 0)
    (hd : Q ∣ P) : UpperWeight w N Q := by
  obtain ⟨S, rfl⟩ := hd
  have hQ : Q ≠ 0 := left_ne_zero_of_mul hP
  have hS : S ≠ 0 := right_ne_zero_of_mul hP
  rw [upperWeight_iff_totalDegree] at h ⊢
  rw [weightedDegree_mul hQ hS] at h
  omega
theorem LowerOrder.cancel_left [IsDomain R] {s : ℕ} {P U : MvPolynomial σ R} (h : LowerOrder w s (U * P))
    (hU : constantCoeff U ≠ 0) : LowerOrder w s P := by
  rw [lowerOrder_iff_dvd] at h ⊢
  rw [map_mul] at h
  refine Prime.pow_dvd_of_dvd_mul_left Polynomial.prime_X s ?_ h
  rw [Polynomial.X_dvd_iff, coeff_recordWeight]
  intro h0
  have := coeff_eq_of_eq 0 h0
  apply hU
  simpa [constantCoeff_eq, coeff_weightedHomogeneousComponent] using this
open Classical in
theorem supported_of_dvd [IsDomain R] {t : Set σ} {P Q : MvPolynomial σ R} (h : P ∈ supported R t)
    (hP : P ≠ 0) (hd : Q ∣ P) : Q ∈ supported R t := by
  rw [supported_iff_upperWeight_zero] at h ⊢
  exact h.of_dvd hP hd

theorem mem_filtration_iff_upperWeight {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ (weightFiltration R fun v => (w v : ℤ)).F N ↔ UpperWeight w N P := by
  rw [mem_weightFiltration]
  refine forall₂_congr fun a _ => ?_
  rw [weight_cast, Nat.cast_le]
theorem mem_neg_filtration_iff_lowerOrder {s : ℕ} {P : MvPolynomial σ R} :
    P ∈ (weightFiltration R fun v => -(w v : ℤ)).F (-s) ↔ LowerOrder w s P := by
  rw [mem_weightFiltration]
  refine forall₂_congr fun a _ => ?_
  have : Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
    rw [← weight_cast]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
  rw [this, neg_le_neg_iff, Nat.cast_le]

theorem aeval_of_weight_le {S : Type*} [CommRing S] [Algebra R S] (Φ : Filtration S) (hm : Monotone Φ.F)
    (hR : ∀ c : R, algebraMap R S c ∈ Φ.F 0) (u : σ → ℤ) (g : σ → S) (x : ℤ) (P : MvPolynomial σ R)
    (hg : ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  exact hm (hP a ha) (Monomial.Filtration.term Φ hR u g P hg a ha)

end RationalAbcReading.Preliminary.GridShift
