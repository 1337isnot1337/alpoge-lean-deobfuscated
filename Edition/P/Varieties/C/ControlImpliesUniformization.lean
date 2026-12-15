/- Reading edition
Proves from the imported assumptions that control of derivations by heights of generators
implies the uniformization statement for the derivation frame.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules

set_option autoImplicit false
open IntermediateField Set UniformBounds2

namespace ProjectiveVarieties2.K

theorem control_implies_uniformization : ImportedAssumptions → ControlImpliesUniformization := by
  rintro o k E _ _ _ _ n q z D y μ coordForm gammaOrbit l x al ⟨M, M0, g, hRegular, hg⟩ n' x'
  obtain ⟨d, d0, e, hd⟩ := o.level2 k E _ _ x (Sum.elim x' y) fun i => al.isAlgebraic _
  have hEnv := o.hDerivSetup k E coordForm.fg _ z D coordForm μ
  have hControlPow : ∀ j, AdaptedHeightBound D μ (M * (j + 1)) (fun O => (ht x O)⁻¹ ^ (j + 1)) (g ^ (j + 1)) := fun j => by
    induction j with
    | zero => simpa using hg
    | succ j ih => simpa only [pow_succ, mul_add_one] using ((hEnv _ _).2.2 _ ih).1 _ _ _ hg
  have key : ∀ O : ValuationSubring E, BoundContext.Over k O → ∀ a b : E, O.valuation a ≤ ht (Sum.elim x' y) O →
      O.valuation b ≤ ht (Sum.elim x' y) O → O.valuation (d * a * (d * b)) * (ht x O)⁻¹ ^ (e + e + 1) ≤ 1 := by
    intro O hO a b ha hb
    rw [inv_pow, mul_inv_le_iff₀ (pow_pos (height_pos _ _) _), one_mul, map_mul, map_mul, map_mul, pow_succ, pow_add]
    exact (mul_le_mul' ((mul_le_mul' le_rfl ha).trans (hd O hO)) ((mul_le_mul' le_rfl hb).trans (hd O hO))).trans
      (le_mul_of_one_le_right' (one_le_height7 _ _))
  refine ⟨M * (e + e + 1), by positivity, d * d * g ^ (e + e + 1), by positivity, fun a ha => ?_⟩
  have la : ∀ O : ValuationSubring E, O.valuation a ≤ ht (Sum.elim x' y) O := fun O => by
    rcases ha with rfl | ⟨i, rfl⟩
    exacts [(map_one _).trans_le (one_le_height7 _ _), valuation_le_inv_height (Sum.elim x' y) O (.inl i)]
  have A : AdaptedHeightBound D μ (M * (e + e + 1)) (fun _ => 1) (d * d * g ^ (e + e + 1) * a) := fun O hMem119 π un => by
    convert (hControlPow (e + e) O hMem119 π un).smul (key O hMem119.2 a 1 (la O) ((map_one _).trans_le (one_le_height7 _ _))) using 1
    ring
  refine ⟨A, fun O hMem119 π un => ?_⟩
  have c1 : M * (e + e + 1) ⌈/⌉ (M * (e + e + 1)) = 1 := by
    simpa using smul_ceilDiv (show 0 < M * (e + e + 1) by positivity) (1 : ℕ)
  have p1 : ∀ j : ℕ, O.valuation (π ^ j) ≤ 1 := fun j => (map_pow _ _ _).trans_le (pow_le_one' un.2.1.le j)
  by_cases h : ∀ i, y i ∈ O
  · have := A O hMem119 π un
    rw [gammaOrbit.2.1 O h, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at this
    rw [mul_comm _ (π ^ _)]
    exact this.smul ((mul_one _).trans_le (p1 _))
  · obtain ⟨i, hi⟩ := not_forall.1 h
    have v1 : 1 < O.valuation (y i) := not_le.1 fun h => hi ((O.valuation_le_one_iff _).1 h)
    have lb : O.valuation π⁻¹ ≤ ht (Sum.elim x' y) O := by
      have := un.2.2 (y i)⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ v1)
      rw [map_inv₀] at this ⊢
      exact (inv_le_of_inv_le₀ (zero_lt_one.trans v1) this).trans (valuation_le_inv_height (Sum.elim x' y) O (.inr i))
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.sub_le (M * (e + e + 1)) (M * (e + e + 1) ⌈/⌉ μ O))
    convert ((hControlPow (e + e) O hMem119 π un).smul (key O hMem119.2 a π⁻¹ (la O) lb)).smul ((mul_one _).trans_le (p1 j)) using 1
    have := un.1
    rw [c1, pow_sub₀ _ this (Nat.succ_le_of_lt (by positivity)), congrArg (π ^ ·) hj]
    ring

end ProjectiveVarieties2.K
