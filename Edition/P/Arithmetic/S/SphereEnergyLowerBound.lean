/- Reading edition
Proves a lower bound for the additive energy of constant weights on integer sphere points
in ℤ⁴, via Cauchy–Schwarz over the sumset and a polynomial bound on its size.
-/

module
public import P.Arithmetic.S.SphereExponentialSumMoments
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

public section

namespace ArithmeticCore.IntegralPointCounting2.LevelBounds

namespace SphereEnergyLowerBound

open ArithmeticCore.IntegralPointCounting2 Finset

private def repCount (n : ℕ) (v : Fin 4 → ℤ) : ℕ :=
  ((spherePoints 4 n ×ˢ spherePoints 4 n).filter fun q => q.1 + q.2 = v).card

private def sphereSumset (n : ℕ) : Finset (Fin 4 → ℤ) :=
  (spherePoints 4 n ×ˢ spherePoints 4 n).image fun q => q.1 + q.2

private theorem sum_rep_sq_eq_sum_pairs (n : ℕ) :
    ∑ v ∈ sphereSumset n, repCount n v ^ 2 =
      ∑ p ∈ spherePoints 4 n ×ˢ spherePoints 4 n, repCount n (p.1 + p.2) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : (Fin 4 → ℤ) × (Fin 4 → ℤ) => p.1 + p.2)
    (t := sphereSumset n) (fun p hp => mem_image_of_mem _ hp)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_congr rfl (fun p hp => by rw [(mem_filter.1 hp).2]), sum_const, smul_eq_mul, sq]
  rfl

private theorem energy_const_eq_sum_rep_sq (n : ℕ) :
    sphereAdditiveEnergy 4 n (fun _ => 1) = ((∑ v ∈ sphereSumset n, repCount n v ^ 2 : ℕ) : ℝ) := by
  rw [sum_rep_sq_eq_sum_pairs]
  simp only [sphereAdditiveEnergy, quadrupleSum, norm_one, mul_one, repCount, card_filter, sum_product]
  push_cast
  refine sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ => sum_congr rfl fun x₃ _ =>
    sum_congr rfl fun x₄ _ => ?_
  by_cases h : x₁ + x₂ = x₃ + x₄ <;> simp [h, eq_comm]

private theorem card_sq_eq_sum_rep (n : ℕ) :
    (spherePoints 4 n).card ^ 2 = ∑ v ∈ sphereSumset n, repCount n v := by
  rw [sq, ← card_product]
  exact card_eq_sum_card_image _ _

private theorem natAbs_coord_le_sqrt {n : ℕ} {x : Fin 4 → ℤ} (hx : x ∈ spherePoints 4 n) (i : Fin 4) :
    (x i).natAbs ≤ Nat.sqrt n := by
  have h : x i * x i ≤ (n : ℤ) := by
    rw [← (mem_filter.1 hx).2, normSq4, dotProduct]
    exact single_le_sum (fun j _ => mul_self_nonneg (x j)) (mem_univ i)
  have h' : (((x i).natAbs * (x i).natAbs : ℕ) : ℤ) ≤ n := by
    push_cast
    rw [abs_mul_abs_self]
    exact h
  exact Nat.le_sqrt.2 (by exact_mod_cast h')

private theorem sumset_card_le (n : ℕ) : (sphereSumset n).card ≤ (4 * Nat.sqrt n + 1) ^ 4 := by
  have hsub : sphereSumset n ⊆ Fintype.piFinset fun _ : Fin 4 =>
      Icc (-(2 * (Nat.sqrt n : ℤ))) (2 * Nat.sqrt n) := by
    intro v hWitness
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 hWitness
    obtain ⟨hx, hy⟩ := mem_product.1 hxy
    dsimp only at hx hy
    rw [Fintype.mem_piFinset]
    intro i
    have h₁ := natAbs_coord_le_sqrt hx i
    have h₂ := natAbs_coord_le_sqrt hy i
    simp only [Pi.add_apply, mem_Icc]
    omega
  calc (sphereSumset n).card ≤ _ := card_le_card hsub
    _ = (4 * Nat.sqrt n + 1) ^ 4 := by
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
      congr 1
      omega

private theorem sqrt_box_card_le (n : ℕ) (hn : 1 ≤ n) : (4 * Nat.sqrt n + 1) ^ 4 ≤ 625 * n ^ 2 := by
  have h1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by simpa using hn)
  have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h3 : (4 * Nat.sqrt n + 1) ^ 2 ≤ 25 * n := by nlinarith
  calc (4 * Nat.sqrt n + 1) ^ 4 = ((4 * Nat.sqrt n + 1) ^ 2) ^ 2 := by ring
    _ ≤ (25 * n) ^ 2 := Nat.pow_le_pow_left h3 2
    _ = 625 * n ^ 2 := by ring

end SphereEnergyLowerBound

open SphereEnergyLowerBound Finset in
theorem sphere_energy_lower_bound_holds : SphereEnergyLowerBound := by
  intro n hn
  have hcs : ((spherePoints 4 n).card ^ 2) ^ 2 ≤ (sphereSumset n).card * ∑ v ∈ sphereSumset n, repCount n v ^ 2 := by
    rw [card_sq_eq_sum_rep]
    exact sq_sum_le_card_mul_sum_sq
  have hEstimate20 : (spherePoints 4 n).card ^ 4 ≤ 625 * n ^ 2 * ∑ v ∈ sphereSumset n, repCount n v ^ 2 := by
    calc (spherePoints 4 n).card ^ 4 = ((spherePoints 4 n).card ^ 2) ^ 2 := by ring
      _ ≤ _ := hcs
      _ ≤ 625 * n ^ 2 * ∑ v ∈ sphereSumset n, repCount n v ^ 2 :=
        Nat.mul_le_mul_right _ ((sumset_card_le n).trans (sqrt_box_card_le n hn))
  rw [energy_const_eq_sum_rep_sq]
  exact_mod_cast hEstimate20

end ArithmeticCore.IntegralPointCounting2.LevelBounds
