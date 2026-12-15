/- Reading edition
Expands the logarithm of a modulus over its prime factors to establish nonnegativity, an
upper bound and the triangle inequality for shifted relations.
-/

import P.ExplicitBounds.L.LatticeReductionEstimateStatements
import P.Auxiliary.M.MeasuredSublatticeVolumeAndShifts

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.LatticeReductionBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels MetricCone ValuedLattice
open AuxiliaryTheory.EffectiveMixedShimuraModelForm.FinitePlace2 (supportFunction)

theorem log_mul_eq_sum_prime_weights (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ supportFunction m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  refine Eq.trans ?_ (Finset.sum_subtype_of_mem (s := m.primeFactors) (p := Nat.Prime)
    (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    fun _ hp => Nat.prime_of_mem_primeFactors hp).symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem log_weighted_sum_mono {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ}
    (h : ∀ ℓ, f ℓ ≤ f' ℓ) : ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

theorem mul_factorization_nonneg2 {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) :
    0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem shifted_relation_range : ShiftedRelationRange := by
  intro A m φ U U' hφ
  refine ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg,
    ?_⟩
  rw [log_mul_eq_sum_prime_weights]
  exact log_weighted_sum_mono fun ℓ =>
    LocalRelations.localShiftedRel_le_mul_rel ℓ (mul_factorization_nonneg2 hφ ℓ) U U'

theorem shifted_relation_triangle : ShiftedRelationTriangle := by
  intro A m φ U U' hU hφ
  simp only [shiftedRelation, ← Finset.sum_add_distrib, ← mul_add]
  exact log_weighted_sum_mono fun ℓ =>
    LocalRelations.localShiftedRel_triangle ℓ (mul_factorization_nonneg2 hφ ℓ) U U' hU

end ArithBounds.LatticeReductionBounds
