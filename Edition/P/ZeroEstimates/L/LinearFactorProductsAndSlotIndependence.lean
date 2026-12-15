/- Reading edition
Establishes degree, reflection and coefficient bounds for products of linear factors and
uses coprimality to force all slot coefficients in a polynomial relation to vanish.
-/

module

public import P.ZeroEstimates.L.LinearFormsAndFrameReduction

@[expose] public section

noncomputable section
namespace ZeroEstimates
namespace SlotMatrix
open Polynomial

section Ring
variable {R : Type} [CommRing R]

theorem coeff_zero_linearPoly_mul (p : R × R) (Q : R[X]) : (linearPoly p * Q).coeff 0 = p.2 * Q.coeff 0 := by
  simp [linearPoly, add_mul, mul_assoc]

theorem coeff_succ_linearPoly_mul (p : R × R) (Q : R[X]) (r : ℕ) :
    (linearPoly p * Q).coeff (r + 1) = p.1 * Q.coeff r + p.2 * Q.coeff (r + 1) := by
  simp [linearPoly, add_mul, mul_assoc, coeff_C_mul, coeff_X_mul]

theorem natDegree_linearPoly_pow_le (p : R × R) (j : ℕ) : (linearPoly p ^ j).natDegree ≤ j :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left j (natDegree_le_one p))

theorem natDegree_prod_linearPoly_pow_le {ι : Type} (S : Finset ι) (q : ι → R × R) (f : ι → ℕ) :
    (∏ u ∈ S, linearPoly (q u) ^ f u).natDegree ≤ ∑ u ∈ S, f u :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => natDegree_linearPoly_pow_le _ _)

theorem reflect_linearPoly (p : R × R) : reflect 1 (linearPoly p) = linearPoly (p.2, p.1) := by
  have h1 : reflect 1 (C p.1 * X) = C p.1 := by
    simp
  simp only [linearPoly, reflect_add, h1, reflect_C]
  ring

theorem reflect_linearPoly_pow (p : R × R) (j : ℕ) : reflect j (linearPoly p ^ j) = linearPoly (p.2, p.1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, reflect_mul _ _ (natDegree_linearPoly_pow_le p j) (natDegree_le_one p), ih, reflect_linearPoly,
      pow_succ]

theorem reflect_prod_linearPoly_pow {ι : Type} [DecidableEq ι] (S : Finset ι) (q : ι → R × R) (f : ι → ℕ) :
    reflect (∑ u ∈ S, f u) (∏ u ∈ S, linearPoly (q u) ^ f u) = ∏ u ∈ S, linearPoly ((q u).2, (q u).1) ^ f u := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      reflect_mul _ _ (natDegree_linearPoly_pow_le _ _) (natDegree_prod_linearPoly_pow_le S q f), ih, reflect_linearPoly_pow]

end Ring

section Int

theorem abs_coeff_linearPoly_mul_le {p : ℤ × ℤ} {H B : ℤ} (h1 : |p.1| ≤ H) (h2 : |p.2| ≤ H) {Q : ℤ[X]}
    (hQ : ∀ r, |Q.coeff r| ≤ B) (r : ℕ) : |(linearPoly p * Q).coeff r| ≤ 2 * H * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hQ 0)
  have hH : 0 ≤ H := (abs_nonneg _).trans h1
  rcases r with _ | r
  · rw [coeff_zero_linearPoly_mul, abs_mul]
    nlinarith [abs_nonneg p.2, abs_nonneg (Q.coeff 0), hQ 0]
  · rw [coeff_succ_linearPoly_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg p.1, abs_nonneg p.2, abs_nonneg (Q.coeff r), abs_nonneg (Q.coeff (r + 1)), hQ r,
      hQ (r + 1)]

theorem abs_coeff_linearPoly_pow_mul_le {p : ℤ × ℤ} {H B : ℤ} (h1 : |p.1| ≤ H) (h2 : |p.2| ≤ H) {Q : ℤ[X]}
    (hQ : ∀ r, |Q.coeff r| ≤ B) (j : ℕ) (r : ℕ) : |(linearPoly p ^ j * Q).coeff r| ≤ (2 * H) ^ j * B := by
  induction j generalizing r with
  | zero => simpa using hQ r
  | succ j ih =>
    rw [pow_succ, mul_comm (linearPoly p ^ j) (linearPoly p), mul_assoc, pow_succ]
    have := abs_coeff_linearPoly_mul_le h1 h2 ih r
    linarith

theorem abs_coeff_prod_linearPoly_pow_mul_le {ι : Type} [DecidableEq ι] (S : Finset ι) (q : ι → ℤ × ℤ) (f : ι → ℕ)
    {H B : ℤ} (h1 : ∀ u, |(q u).1| ≤ H) (h2 : ∀ u, |(q u).2| ≤ H) {Q : ℤ[X]} (hQ : ∀ r, |Q.coeff r| ≤ B) (r : ℕ) :
    |((∏ u ∈ S, linearPoly (q u) ^ f u) * Q).coeff r| ≤ (2 * H) ^ (∑ u ∈ S, f u) * B := by
  induction S using Finset.induction_on generalizing r with
  | empty => simpa using hQ r
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc, pow_add, mul_assoc]
    exact abs_coeff_linearPoly_pow_mul_le (h1 a) (h2 a) ih (f a) r

end Int

section Field
variable {K : Type} [Field K]

theorem linearPoly_coprime_of_det_ne_zero {p q : K × K} (h : p.1 * q.2 ≠ p.2 * q.1) : IsCoprime (linearPoly p) (linearPoly q) := by
  have hd : p.2 * q.1 - p.1 * q.2 ≠ 0 := fun h' => h (by linear_combination -h')
  refine ⟨C (q.1 / (p.2 * q.1 - p.1 * q.2)), C (-p.1 / (p.2 * q.1 - p.1 * q.2)), ?_⟩
  have e1 : q.1 / (p.2 * q.1 - p.1 * q.2) * p.1 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.1 = 0 := by
    field_simp; ring
  have e2 : q.1 / (p.2 * q.1 - p.1 * q.2) * p.2 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.2 = 1 := by
    rw [show q.1 / (p.2 * q.1 - p.1 * q.2) * p.2 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.2 =
      (p.2 * q.1 - p.1 * q.2) / (p.2 * q.1 - p.1 * q.2) by ring, div_self hd]
  calc C (q.1 / (p.2 * q.1 - p.1 * q.2)) * linearPoly p + C (-p.1 / (p.2 * q.1 - p.1 * q.2)) * linearPoly q
      = C (q.1 / (p.2 * q.1 - p.1 * q.2) * p.1 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.1) * X +
        C (q.1 / (p.2 * q.1 - p.1 * q.2) * p.2 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.2) := by
        simp only [linearPoly, C_add, C_mul]; ring
    _ = 1 := by rw [e1, e2]; simp

theorem linearPoly_not_dvd_nonzero_const {p : K × K} (hp : p.1 ≠ 0) {c : K} (hc : c ≠ 0) : ¬ linearPoly p ∣ C c := by
  intro h
  have := natDegree_le_of_dvd h (C_ne_zero.2 hc)
  rw [natDegree_C, linearPoly, natDegree_linear hp] at this
  exact absurd this (by norm_num)


theorem slot_coeffs_eq_zero_of_relation {k : ℕ} (m m' : Fin k → K × K) (s c : Fin k → ℕ) (hm : ∀ v, (m v).1 ≠ 0)
    (hmm' : ∀ v, IsCoprime (linearPoly (m v)) (linearPoly (m' v)))
    (hmm : Pairwise fun v u => IsCoprime (linearPoly (m v)) (linearPoly (m u))) (P : K[X]) (d : (Σ v, Fin (s v)) → K)
    (h : (∏ w, linearPoly (m w) ^ s w) * P + ∑ p : (Σ v, Fin (s v)), C (d p) * (linearPoly (m p.1) ^ (p.2 : ℕ) *
      linearPoly (m' p.1) ^ (c p.1 - p.2) * ∏ u ∈ Finset.univ.erase p.1, linearPoly (m u) ^ (3 * s u)) = 0) :
    d = 0 := by
  suffices key : ∀ v (i : ℕ) (hi : i < s v), d ⟨v, ⟨i, hi⟩⟩ = 0 by
    funext p
    exact key p.1 p.2 p.2.2
  intro v i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have hNeZero : linearPoly (m v) ≠ 0 := by
    intro h0
    have := congrArg (coeff · 1) h0
    simp [linearPoly] at this
    exact hm v this
  have hD : linearPoly (m v) ^ (i + 1) ∣ (∏ w, linearPoly (m w) ^ s w) * P :=
    dvd_mul_of_dvd_left ((pow_dvd_pow _ hi).trans
      (Finset.dvd_prod_of_mem (fun w => linearPoly (m w) ^ s w) (Finset.mem_univ v))) P
  have hR : ∀ p ∈ Finset.univ.erase (⟨v, ⟨i, hi⟩⟩ : Σ v, Fin (s v)), linearPoly (m v) ^ (i + 1) ∣
      C (d p) * (linearPoly (m p.1) ^ (p.2 : ℕ) * linearPoly (m' p.1) ^ (c p.1 - p.2) *
        ∏ u ∈ Finset.univ.erase p.1, linearPoly (m u) ^ (3 * s u)) := by
    rintro ⟨u, ⟨j, hj⟩⟩ hp
    have hPNeU := Finset.ne_of_mem_erase hp
    by_cases hu : u = v
    · subst hu
      have hji : j ≠ i := fun e => hPNeU (by subst e; rfl)
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [ih j hlt hj]
        simp
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hgt) _) _) _
    · have hVMemErase : v ∈ Finset.univ.erase u := Finset.mem_erase.2 ⟨fun e => hu e.symm, Finset.mem_univ v⟩
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : i + 1 ≤ 3 * s v)).trans
        (Finset.dvd_prod_of_mem (fun u' => linearPoly (m u') ^ (3 * s u')) hVMemErase)) _) _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨v, ⟨i, hi⟩⟩ : Σ v, Fin (s v)))] at h
  have h0 : linearPoly (m v) ^ (i + 1) ∣ linearPoly (m v) ^ i * (C (d ⟨v, ⟨i, hi⟩⟩) * (linearPoly (m' v) ^ (c v - i) *
      ∏ u ∈ Finset.univ.erase v, linearPoly (m u) ^ (3 * s u))) := by
    have e : linearPoly (m v) ^ i * (C (d ⟨v, ⟨i, hi⟩⟩) * (linearPoly (m' v) ^ (c v - i) *
        ∏ u ∈ Finset.univ.erase v, linearPoly (m u) ^ (3 * s u))) = -((∏ w, linearPoly (m w) ^ s w) * P +
        ∑ p ∈ Finset.univ.erase (⟨v, ⟨i, hi⟩⟩ : Σ v, Fin (s v)), C (d p) * (linearPoly (m p.1) ^ (p.2 : ℕ) *
          linearPoly (m' p.1) ^ (c p.1 - p.2) * ∏ u ∈ Finset.univ.erase p.1, linearPoly (m u) ^ (3 * s u))) := by
      linear_combination h
    rw [e]
    exact (dvd_neg).2 (dvd_add hD (Finset.dvd_sum hR))
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero i hNeZero)] at h0
  have hcop : IsCoprime (linearPoly (m v)) (linearPoly (m' v) ^ (c v - i) *
      ∏ u ∈ Finset.univ.erase v, linearPoly (m u) ^ (3 * s u)) :=
    ((hmm' v).pow_right).mul_right (IsCoprime.prod_right fun u hu =>
      (hmm (Finset.ne_of_mem_erase hu).symm).pow_right)
  by_contra hd
  exact linearPoly_not_dvd_nonzero_const (hm v) hd (hcop.dvd_of_dvd_mul_right h0)

end Field

end SlotMatrix

end ZeroEstimates
