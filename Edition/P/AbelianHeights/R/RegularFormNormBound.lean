/- Reading edition
Proves that a top differential form regular over the valuation unit ball has local norm at
most one, and that suitably defined forms admit an integer clearing all local norms.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual
open scoped NNReal ENNReal

variable {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {g : ℕ}

private theorem le_one_of_regular_on (K : DistanceBounds) {s : FinitePlace5} {v : Valuation F ℝ≥0} {t : ℝ≥0} {ω : ⋀[F]^g Ω[F⁄AlgebraicNumbers3]}
    (h : isFormNormAt s v ω t) (r : Neron2.RegularOn2 AlgebraicNumbers3 {y | v y ≤ 1} ω) : t ≤ 1 := by
  obtain ⟨dim, T, ψ, hT, e, rfl⟩ := h
  obtain ⟨n, a, f, ha, e'⟩ := r
  have B := ((K.dual_foundation AlgebraicNumbers3 F g T).2.2 hT.basis).1
  choose χ hχ _ using fun j => B (tripleForm AlgebraicNumbers3 (a j) (f j))
  have sum : ω = tripleForm AlgebraicNumbers3 (∑ j, χ j) T := by
    rw [e', tripleForm, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => hχ j
  rw [(B ω).unique e sum]
  exact v.map_sum_le fun j _ => (((K.dual_core_package F s v g).2 _ _ ⟨dim, T, χ j, hT, hχ j, rfl⟩).2 _ _ (ha j).2 rfl).trans
    (ha j).1

public theorem form_norm_bound_holds : FormNormStep := by
  intro K F _ _ s g φ x
  refine ⟨fun v t => le_one_of_regular_on K, fun ⟨c, 𝒮, c₀, cover, reg⟩ => ?_⟩
  have alg : IsAlgebraic ℤ c⁻¹ := (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicNumbers3).2 ((AlgebraicClosure.isAlgebraic ℚ).1 _)
  obtain ⟨n, n₀, hn⟩ := alg.exists_integral_multiple
  refine ⟨n.natAbs, Int.natAbs_pos.2 n₀, fun s' => ?_⟩
  have le : s'.v n.natAbs ≤ s'.v c := by
    have : s'.v (n • c⁻¹) ≤ 1 := (Valuation.integer.integers s'.v).mem_of_integral hn.tower_top
    rw [zsmul_eq_mul, map_mul, map_inv₀, mul_inv_le_iff₀ (pos_iff_ne_zero.2 ((map_ne_zero s'.v).2 c₀)), one_mul] at this
    rcases Int.natAbs_eq n with e | e <;> rw [e] at this <;> simpa using this
  refine (mul_le_mul_left (ENNReal.coe_le_coe.2 le) _).trans ?_
  rw [← (K.dual_step_consequence F F s' g φ x).1 c c₀]
  refine iSup₂_le fun v t => iSup_le fun h => ENNReal.coe_le_one_iff.2 (le_one_of_regular_on K h ?_)
  obtain ⟨S, hS, sub⟩ := cover v.valuationSubring
  obtain ⟨n, a, f, ha, e⟩ := reg S hS
  exact ⟨n, a, f, fun j => ⟨sub _ (ha j).1, fun i => sub _ ((ha j).2 i)⟩, e⟩

end ArithmeticCore.AbelianHeights2.Semistable2
