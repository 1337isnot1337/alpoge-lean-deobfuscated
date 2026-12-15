/- Reading edition
Relates two weighted function spaces on a finite cover via shifts and discriminant powers,
bounds a binomial coefficient by a power of the scale, and assembles a bundled cover
property from six hypotheses.
-/

import P.GeometricBounds.F.FiniteDimensionOfGrowthSpaces
import P.GeometricBounds.D.DiscriminantMultipliersBetweenGrowthSpaces

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace DimensionBound

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}

theorem bounded_space_subset_l2_shift (measureFacts : MeasureAndSpanFacts) (hU : U.IsFiniteCover) (φ : X → ℝ) : U.boundedStepPoints φ ⊆ U.bergmanSpaceWithPotential (φ + (n + 1 : ℝ) • U.α) := by
  rintro f ⟨hf, hz, C, hC⟩
  refine ⟨hf, hz, ?_⟩
  have hfin := (measureFacts n X U hU).2.2.2
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) hfin)
  unfold BranchedDomain.mass2
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have hx := hC x x.2.1
  have hCNonneg : 0 ≤ C := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hx) (Real.exp_pos _)
  beta_reduce
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul hCNonneg]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  simp

private theorem mul_discriminant_pow_mem_bounded (regularFacts : RegularFunctionFacts) (scale2 : DiscriminantPowerBoundedness) (hU : U.IsFiniteCover) {φ : X → ℝ}
    (hφ : U.IsAdmissibleFunction φ) : ∃ a b c e : ℕ, ∀ (s : ℝ) (k : ℕ), 0 ≤ s → s ≤ k → ∀ f ∈ U.bergmanSpaceWithPotential (s • φ),
      (fun x => MvPolynomial.eval (U.p x) U.Δ ^ (a * k + e) * f x) ∈ U.boundedStepPoints (((b * k + c : ℕ) : ℝ) • U.α) := by
  obtain ⟨a, b, hab⟩ := discriminant_pow_mul_mem regularFacts hU hφ
  obtain ⟨e, c, hecSpec⟩ := scale2 n X U Unit (fun _ => φ) hU fun _ => hφ
  refine ⟨a, b, c, e, fun s k hs hk f hf => ?_⟩
  have h := hab s k c hs hk _
    (hecSpec (s • φ) (Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self ()))) f hf)
  simpa only [pow_add, mul_assoc] using h

private theorem choose_linear_ceil_le_pow (b c n : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    ((b * ⌈s⌉₊ + c + n).choose n : ℝ) ≤ (2 * b + c + n) ^ n * s ^ n := by
  have hceil : (⌈s⌉₊ : ℝ) ≤ 2 * s := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hs)]
  have h : ((b * ⌈s⌉₊ + c + n).choose n : ℝ) ≤ ((b * ⌈s⌉₊ + c + n : ℕ) : ℝ) ^ n := by
    exact_mod_cast Nat.choose_le_pow _ _
  rw [← mul_pow]
  refine h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg (α := ℝ) b),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) c),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]

end DimensionBound

theorem weighted_space_growth_assembly : ReductionFromSectionAndPointBounds := by
  intro sh measureFacts regularFacts be scale2 hInput n X _ U hU
  have hα := DimensionBound.finite_dim_growth_space_bound sh measureFacts be hInput hU
  refine ⟨fun m => (hα m).2, fun φ hφ => ?_⟩
  obtain ⟨a, b, c, e, hadj⟩ := DimensionBound.mul_discriminant_pow_mem_bounded regularFacts scale2 hU hφ
  obtain ⟨a', b', hbdd⟩ := DimensionBound.discriminant_pow_mul_mem regularFacts hU hφ
  have hΔ : ∀ k : ℕ, ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ^ k ≠ 0 := fun k x hx => pow_ne_zero _ (hU.2.1 x hx)
  have hAdj := fun f (hf : f ∈ U.bergmanSpaceWithPotential φ) => hadj 1 1 zero_le_one (by simp) f (by rwa [one_smul])
  have hBoundOne3 := fun f (hf : f ∈ U.boundedStepPoints φ) => hbdd 1 1 0 zero_le_one (by simp) f (by simpa using hf)
  refine ⟨(DimensionBound.finite_dim_of_mul_injective (hΔ _) (fun f hf => hf.2.1) hAdj (hα _).1).1,
    (DimensionBound.finite_dim_of_mul_injective (hΔ _) (fun f hf => hf.2.1) hBoundOne3 (hα _).1).1, ?_,
    DimensionBound.bounded_space_subset_l2_shift measureFacts hU φ, U.indexWeight * (2 * b + c + n) ^ n, fun s hs => ?_⟩
  · rintro f (hf | hf)
    · exact DimensionBound.regular_of_discriminant_mul_mem hf.1 (hAdj f hf)
    · exact DimensionBound.regular_of_discriminant_mul_mem hf.1 (hBoundOne3 f hf)
  · have h := (DimensionBound.finite_dim_of_mul_injective (hΔ _) (fun f hf => hf.2.1)
      (hadj s ⌈s⌉₊ (zero_le_one.trans hs) (Nat.le_ceil s)) (hα _).1).2.trans (hα _).2
    calc (dim (U.bergmanSpaceWithPotential (s • φ)) : ℝ) ≤ U.indexWeight * ((b * ⌈s⌉₊ + c + n).choose n : ℝ) := by exact_mod_cast h
      _ ≤ U.indexWeight * ((2 * b + c + n) ^ n * s ^ n) :=
        mul_le_mul_of_nonneg_left (DimensionBound.choose_linear_ceil_le_pow b c n hs) (Nat.cast_nonneg                 _)
      _ = _ := (mul_assoc _ _ _).symm

end ArithmeticCore.MilnorWood2.ChartCover2
