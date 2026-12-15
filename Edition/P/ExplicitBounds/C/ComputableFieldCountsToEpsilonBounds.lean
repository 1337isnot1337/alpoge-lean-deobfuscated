/- Reading edition
Proves computability of transformed constants and converts uniform field counting and
class group torsion estimates into bounds for every positive ε.
-/

import Mathlib.Computability.Partrec
import P.AdditionalResults.U.UniformNumberFieldCountingBounds
import P.ExplicitBounds.U.UniformFieldCountReductions
import Mathlib.Order.CompletePartialOrder

section

namespace ArithBounds.CountingFieldsBounds2.UniformCountConsequences
open CountingFields2 _root_.NumberField Module

theorem primrec_nat_pow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computable_conductor_parameter {C : ℕ → ℕ} (h : Computable C) : Computable (shiftedCubicConstant C) :=
  h.comp (primrec_nat_pow.comp Primrec.succ (Primrec.const 3)).to_comp

theorem computable_torsion_bound {C : ℕ → ℕ} (h : Computable C) : Computable (scaledQuadraticConstant C) :=
  Primrec.nat_mul.to_comp.comp
    (primrec_nat_pow.comp Primrec.succ (Primrec.nat_add.comp Primrec.id (Primrec.const 3))).to_comp
    (h.comp (primrec_nat_pow.comp Primrec.id (Primrec.const 2)).to_comp)

theorem exists_ge_two_bounds_inv_succ_le (d l : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ g : ℕ, d ≤ g ∧ l ≤ g ∧
    (1 / (g + 1) : ℝ) ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨d + l + n, by omega, by omega,
      le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn.le⟩
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) l]

theorem nat_mul_rpow_mono_exponent (C : ℕ) {x s t : ℝ} (hx : 1 ≤ x) (h : s ≤ t) : C * x ^ s ≤ C * x ^ t :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx h) (Nat.cast_nonneg C)

theorem unramified_outside_of_uniform {C : ℕ → ℕ} (h : FieldsUnramifiedOutsideBound C) : UnramifiedOutside :=
  fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := exists_ge_two_bounds_inv_succ_le d 0 hε
  exact ⟨C g, fun m hm => CountingFieldsBounds2.UniformCountConsequences.at_most_mono (h g d hd m hm) subset_rfl
      (nat_mul_rpow_mono_exponent _ (by exact_mod_cast hm) hg)⟩

theorem discriminant_multiplicity_of_uniform {C : ℕ → ℕ} (h : DiscriminantMultiplicityBound C) :
    DiscriminantMultiplicity := fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := exists_ge_two_bounds_inv_succ_le d 0 hε
  exact ⟨C g, fun D hD => CountingFieldsBounds2.UniformCountConsequences.at_most_mono (h g d hd D hD) subset_rfl
      (nat_mul_rpow_mono_exponent _ (by exact_mod_cast hD) hg)⟩

theorem nearly_linear_of_uniform {C : ℕ → ℕ} (h : NearlyLinearFieldCountBound C) : DiscriminantFiberSum := fun d _ hε => by
  obtain ⟨g, hd, -, hg⟩ := exists_ge_two_bounds_inv_succ_le d 0 hε
  exact ⟨C g,
      fun X hX => CountingFieldsBounds2.UniformCountConsequences.at_most_mono (h g d hd X hX) subset_rfl
          (nat_mul_rpow_mono_exponent _ hX (by linarith))⟩

theorem malle_upper_of_uniform {C : ℕ → ℕ} (h : MalleFieldCountBound C) : MalleUpper := fun d a ha _ hε => by
  obtain ⟨g, hd, -, hg⟩ := exists_ge_two_bounds_inv_succ_le d 0 hε
  exact ⟨C g, fun X hX => CountingFieldsBounds2.UniformCountConsequences.at_most_mono (h g d a hd ha X hX) subset_rfl
      (nat_mul_rpow_mono_exponent _ hX (by linarith))⟩

theorem class_group_torsion_of_uniform {C : ℕ → ℕ} (h : ClassGroupTorsionBound C) : ClassGroupTorsion2 :=
  fun d l hl _ hε => by
  obtain ⟨g, hd, hlg, hg⟩ := exists_ge_two_bounds_inv_succ_le d l hε
  refine ⟨C g, fun K _ _ hK => (h g l hl hlg K (hK.le.trans hd)).trans (nat_mul_rpow_mono_exponent _ ?_ hg)⟩
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

end ArithBounds.CountingFieldsBounds2.UniformCountConsequences
