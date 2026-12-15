/- Reading edition
Defines nodal polynomials and weighted partial-fraction numerators, proving an explicit
division identity relating degree drops of the numerator polynomial to vanishing of
weighted power-sum moments.
-/

module

public import P.Consequences.A.AdmissibleScaleSubalgebra

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
namespace WeightedNodalPolynomials

open Polynomial AdmissibleCoordinateSubalgebra Finset

variable {L α : Type} [Field L] [DecidableEq α] (s : Finset α) (a w : α → L)

def nodalPoly : L[X] := ∏ p ∈ s, (X - C (a p))

def deletedNodalPoly (p : α) : L[X] := ∏ q ∈ s.erase p, (X - C (a q))

def weightedNodalSum : L[X] := ∑ p ∈ s, C (w p) * deletedNodalPoly s a p

def weightedPowerSum (j : ℕ) : L := ∑ p ∈ s, w p * a p ^ j

omit [DecidableEq α] in
theorem natDegree_nodalPoly : (nodalPoly s a).natDegree = s.card := by
  rw [nodalPoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

omit [DecidableEq α] in
theorem nodalPoly_monic : (nodalPoly s a).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem X_sub_C_mul_deletedNodalPoly {p : α} (hp : p ∈ s) : (X - C (a p)) * deletedNodalPoly s a p = nodalPoly s a :=
  mul_prod_erase s (fun q => X - C (a q)) hp

theorem degree_deficit_C_mul_deletedNodal {p : α} (hp : p ∈ s) (c : L) : AdmissibleScale (C c * deletedNodalPoly s a p) 1 s.card := by
  right
  have h1 : (deletedNodalPoly s a p).natDegree = s.card - 1 := by
    rw [deletedNodalPoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp [card_erase_of_mem hp]
  have h2 := natDegree_C_mul_le c (deletedNodalPoly s a p)
  have h3 := card_pos.2 ⟨p, hp⟩
  omega

theorem degree_deficit_weightedNodalSum : AdmissibleScale (weightedNodalSum s a w) 1 s.card :=
  AdmissibleScale.sum2 _ _ fun _ hp => degree_deficit_C_mul_deletedNodal s a hp _

theorem X_pow_mul_weightedNodalSum_eq (J : ℕ) : X ^ J * weightedNodalSum s a w =
    nodalPoly s a * ∑ i ∈ range J, C (weightedPowerSum s a w (J - 1 - i)) * X ^ i +
      weightedNodalSum s a (fun p => w p * a p ^ J) := by
  have hg : ∀ p ∈ s, X ^ J * (C (w p) * deletedNodalPoly s a p) = nodalPoly s a *
      (C (w p) * ∑ i ∈ range J, X ^ i * C (a p) ^ (J - 1 - i)) + C (w p * a p ^ J) * deletedNodalPoly s a p := by
    intro p hp
    have e := Commute.geom_sum₂_mul (Commute.all (X : L[X]) (C (a p))) J
    rw [← X_sub_C_mul_deletedNodalPoly s a hp, map_mul, map_pow]
    linear_combination (-(C (w p) * deletedNodalPoly s a p)) * e
  have hsum : ∑ p ∈ s, C (w p) * ∑ i ∈ range J, X ^ i * C (a p) ^ (J - 1 - i) =
      ∑ i ∈ range J, C (weightedPowerSum s a w (J - 1 - i)) * X ^ i := by
    simp only [weightedPowerSum, mul_sum, map_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
    rw [map_mul, map_pow]
    ring
  rw [weightedNodalSum, mul_sum, sum_congr rfl hg, sum_add_distrib, ← mul_sum, hsum, weightedNodalSum]

theorem degree_deficit_X_pow_mul {F : L[X]} {J d n : ℕ} (h : AdmissibleScale F (J + d) n) : AdmissibleScale (X ^ J * F) d n := by
  rcases h with rfl | h
  · simp [admissible_scale_zero]
  · right
    have := natDegree_mul_le (p := (X : L[X]) ^ J) (q := F)
    rw [natDegree_X_pow] at this
    omega

theorem degree_deficit_of_power_sums_zero (d : ℕ) (h : ∀ j, j + 1 < d → weightedPowerSum s a w j = 0) :
    AdmissibleScale (weightedNodalSum s a w) d s.card := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · exact (degree_deficit_weightedNodalSum s a w).mono (by omega) le_rfl
  have e := X_pow_mul_weightedNodalSum_eq s a w (d - 1)
  rw [sum_eq_zero fun i hi => by rw [h _ (by simp at hi; omega), map_zero, zero_mul], mul_zero, zero_add] at e
  rcases eq_or_ne (weightedNodalSum s a w) 0 with h0 | h0
  · exact Or.inl h0
  right
  rcases degree_deficit_weightedNodalSum s a (fun p => w p * a p ^ (d - 1)) with h1 | h1
  · exact absurd (e.trans h1) (mul_ne_zero (pow_ne_zero _ X_ne_zero) h0)
  · rw [← e, natDegree_mul (pow_ne_zero _ X_ne_zero) h0, natDegree_X_pow] at h1
    omega

theorem power_sum_eq_zero_of_degree_deficit (d : ℕ) (hF : AdmissibleScale (weightedNodalSum s a w) d s.card) (j : ℕ) (hj : j + 1 < d) :
    weightedPowerSum s a w j = 0 := by
  set J := d - 1
  set G : L[X] := ∑ i ∈ range J, C (weightedPowerSum s a w (J - 1 - i)) * X ^ i
  have e := X_pow_mul_weightedNodalSum_eq s a w J
  have hSubRel : AdmissibleScale (nodalPoly s a * G) 1 s.card := by
    rw [eq_sub_of_add_eq e.symm]
    exact (degree_deficit_X_pow_mul (hF.mono (by omega) le_rfl)).sub2 (degree_deficit_weightedNodalSum s a _)
  have hG : G = 0 := by
    by_contra hG
    rcases hSubRel with h | h
    · exact mul_ne_zero (nodalPoly_monic s a).ne_zero hG h
    · rw [natDegree_mul (nodalPoly_monic s a).ne_zero hG, natDegree_nodalPoly] at h
      omega
  have hc := congrArg (fun q => coeff q (J - 1 - j)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [sum_eq_single (J - 1 - j) (fun b _ hb => if_neg (Ne.symm hb)) (fun hn => by simp at hn; omega),
    if_pos rfl] at hc
  rwa [show J - 1 - (J - 1 - j) = j by omega] at hc

end WeightedNodalPolynomials
end ArithmeticResults.Curves2
