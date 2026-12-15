/- Reading edition
Constructs a family of ideal powers whose product divides a given nonzero ideal and bounds
their weighted logarithmic norms from below.
-/

import P.ExplicitBounds.N.NumberFieldReductionParameters
import P.CoordinateModels.B.BoundedExponentPrimeFactorGroups
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal

section

noncomputable section

namespace ArithBounds.NumberFieldReduction2

open NumberField UniqueFactorizationMonoid
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (weightLevelSet ex exists_root_of_pow_eq)

private theorem ex_mul_multiplicity_le {r v : ℕ} (hWitness : 0 < v) : ex r (weightLevelSet r v) * exists_root_of_pow_eq r v ≤ v := by
  unfold ex weightLevelSet exists_root_of_pow_eq
  split_ifs with h₁ h₂ <;> simp_all [Fin.ext_iff, Nat.mul_div_le]

private theorem weighted_multiplicity_lower_bound {r v : ℕ} (hr : 1 ≤ r) (hWitness : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (weightLevelSet r v) : ℝ) - 1) * exists_root_of_pow_eq r v := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold ex weightLevelSet exists_root_of_pow_eq
  split_ifs with h₁ h₂
  · simp_all [Fin.ext_iff]
  · simp only [Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · have h₃ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₄ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast (not_le.1 h₁).le
    have h₅ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith [(Nat.cast_div_le : ((v / r : ℕ) : ℝ) ≤ v / r)]
  · simp_all

private theorem log_abs_norm_prod_pow {F : Type} [Field F] [NumberField F]
    (t : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ) (ht : ∀ P ∈ t, P ≠ ⊥) :
    Real.log (Ideal.absNorm (∏ P ∈ t, P ^ e P) : ℝ) =
      ∑ P ∈ t, (e P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod fun P hP ↦ pow_ne_zero _ (by simpa [Ideal.absNorm_eq_zero_iff] using ht P hP)]
  simp [Real.log_pow]

theorem exists_ideal_power_divisors {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
      (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - idealLogRadical I ≤
        ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ) := by
  classical
  set s := (normalizedFactors I).toFinset with hs
  set v : Ideal (𝓞 F) → ℕ := fun P ↦ (normalizedFactors I).count P
  have hWitness : ∀ P ∈ s, 0 < v P := fun P hP ↦ Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP)
  have hs0 : ∀ P ∈ s, P ≠ ⊥ := fun P hP ↦
    (prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero
  have hFactorization : ∏ P ∈ s, P ^ v P = I := by
    rw [← Finset.prod_multiset_count]
    exact associated_iff_eq.1 (prod_normalizedFactors hI)
  refine ⟨fun j ↦ ∏ P ∈ s with weightLevelSet r (v P) = j, P ^ exists_root_of_pow_eq r (v P), ?_, ?_⟩
  · calc ∏ j, (∏ P ∈ s with weightLevelSet r (v P) = j, P ^ exists_root_of_pow_eq r (v P)) ^ ex r j
        = ∏ P ∈ s, P ^ (ex r (weightLevelSet r (v P)) * exists_root_of_pow_eq r (v P)) := by
          rw [← Finset.prod_fiberwise s (fun P ↦ weightLevelSet r (v P))]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun P hP ↦ ?_
          rw [(Finset.mem_filter.1 hP).2, ← pow_mul, mul_comm]
      _ ∣ ∏ P ∈ s, P ^ v P :=
          Finset.prod_dvd_prod_of_dvd _ _ fun P hP ↦ pow_dvd_pow _ (ex_mul_multiplicity_le (hWitness P hP))
      _ = I := hFactorization
  · have hLogNormSum : Real.log (Ideal.absNorm I : ℝ) =
        ∑ P ∈ s, (v P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
      rw [← log_abs_norm_prod_pow s v hs0, hFactorization]
    have hGroupedLogSum : ∑ j, ((ex r j : ℝ) - 1) *
        Real.log (Ideal.absNorm (∏ P ∈ s with weightLevelSet r (v P) = j, P ^ exists_root_of_pow_eq r (v P)) : ℝ) =
        ∑ P ∈ s, ((ex r (weightLevelSet r (v P)) : ℝ) - 1) *
          ((exists_root_of_pow_eq r (v P) : ℝ) * Real.log (Ideal.absNorm P : ℝ)) := by
      rw [← Finset.sum_fiberwise s (fun P ↦ weightLevelSet r (v P))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [log_abs_norm_prod_pow _ _ fun P hP ↦ hs0 P (Finset.mem_filter.1 hP).1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      rw [(Finset.mem_filter.1 hP).2]
    rw [hGroupedLogSum, hLogNormSum, idealLogRadical, ← hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    have h₁ := weighted_multiplicity_lower_bound (by omega : 1 ≤ r) (hWitness P hP)
    have h₂ : 0 ≤ Real.log (Ideal.absNorm P : ℝ) := Real.log_natCast_nonneg _
    linarith [mul_le_mul_of_nonneg_right h₁ h₂]

end ArithBounds.NumberFieldReduction2
