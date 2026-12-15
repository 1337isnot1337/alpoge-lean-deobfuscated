/- Reading edition
Separates the first digits and tails of a nondegenerate pair and accounts for the carry
term to decompose prepended functions along integer lines.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples
import P.PrimeCoordinates.I.IndependentDigitPartitionDecomposition

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

private theorem first_digit_pair_tail_independent {L L' : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 (pair2 L L')) :
    Uniform2 (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) ∧ Uniform2 (pair2 (down3 p j ∘ L) (down3 p j ∘ L')) ∧
      Indep (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) (pair2 (down3 p j ∘ L) (down3 p j ∘ L')) :=
  nondegenerate_pair_iff.1 ((nondegenerate_comp_bijective hL ((digit_zero_down_bijective j).prodMap (digit_zero_down_bijective j))).comp
    (uniform_fibers_equiv (Equiv.prodProdProdComm _ _ _ _)))

private theorem first_digit_boxes_regroup [W.IsDense] (c : ℝ≥0) {L L' : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 (pair2 L L'))
    {x y : W.M.F} (hx : Invariant2 (down3 p j ∘ L) x) (hy : Invariant2 (down3 p j ∘ L') y) :
    (c • partitionValue W (slotCompression p 0 ∘ L) ⊞₂ x) ⊞₂ (c • partitionValue W (slotCompression p 0 ∘ L') ⊞₂ y) =
      c • partitionValue W (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    c • partitionValue W (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) ⊞₂ (x ⊞₂ y) =
      (c • partitionValue W (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) ⊞₂ x) ⊞₂ y := by
  obtain ⟨low, -, ind⟩ := first_digit_pair_tail_independent hL
  obtain ⟨e, e', hIndep13⟩ := nondegenerate_pair_iff.1 low
  have hx := hx.mono (fst_factors_through_pair _ (down3 p j ∘ L'))
  have hy := hy.mono (snd_factors_through_pair (down3 p j ∘ L) _)
  have scaleChain : c • partitionValue W (pair2 (slotCompression p 0 ∘ L) (slotCompression p 0 ∘ L')) =
      c • partitionValue W (slotCompression p 0 ∘ L) ⊞₂ c • partitionValue W (slotCompression p 0 ∘ L') := by
    rw [(partitionElement_pair_of_indep hIndep13).1, smul_box]
  refine ⟨?_, (dist_box_and_assoc_of_indep ind ((polar_partitionElement low.1).smul c) (fixed_smul (partitionElement_fixedByStabilizer low.1) c) hx hy).2⟩
  rw [scaleChain]
  exact (indep_product_formulas ind ((polar_partitionElement e.1).smul c) ((polar_partitionElement e'.1).smul c) (scaleChain ▸ (polar_partitionElement low.1).smul c)
    (fixed_smul ((partitionElement_fixedByStabilizer e.1).mono (fst_factors_through_pair _ _)) c) (fixed_smul ((partitionElement_fixedByStabilizer e'.1).mono (snd_factors_through_pair _ _)) c) hx hy).2.2

private theorem exists_line_tail_carry (s : ℤ) : ∃ κ : ZMod p × ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    down3 p j (x + (s : ZMod (p ^ (j + 1))) * y) = down3 p j x + (s : ZMod (p ^ j)) * down3 p j y + κ (slotCompression p 0 x, slotCompression p 0 y) := by
  obtain ⟨κ₁, h₁⟩ := exists_down_add_carry (p := p) j
  obtain ⟨κ₂, h₂⟩ := exists_down_mul_carry (p := p) j (s : ZMod (p ^ (j + 1)))
  refine ⟨fun a => κ₁ a.1 (slotCompression p 0 (s : ZMod (p ^ (j + 1))) * a.2) + κ₂ a.2, fun x y => ?_⟩
  rw [h₁, h₂, digit_zero_mul, reduce_eq_castHom (Nat.le_succ j), map_intCast]
  ring

private theorem first_digit_partition_line_invariant (A₁ A₂ : SampleDomain → ZMod (p ^ (j + 1))) (s : ℤ) :
    partitionValue W (pair2 (slotCompression p 0 ∘ linearCombo A₁ A₂ s) (slotCompression p 0 ∘ A₂)) = partitionValue W (pair2 (slotCompression p 0 ∘ A₁) (slotCompression p 0 ∘ A₂)) := by
  refine partitionElement_eq_of_refines (fun _ _ e => ?_) fun _ _ e => ?_ <;>
    simp only [pair2, linearCombo, Prod.mk.injEq, Function.comp, digit_zero_add, digit_zero_mul] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨by simpa [e.2] using e.1, e.2⟩

theorem pre_addition : PreLineDecomposition := by
  intro p _ _ W _ j c x x' hx hxF hx' A₁ A₂ hA s
  have hL := nondegenerate_line_point_pair hA s
  obtain ⟨-, hMemL, -⟩ := first_digit_pair_tail_independent hL
  obtain ⟨hLAux, secondVolume, -⟩ := nondegenerate_pair_iff.1 hMemL
  obtain ⟨low, high, ind⟩ := first_digit_pair_tail_independent hA
  obtain ⟨-, hAFirst, -⟩ := nondegenerate_pair_iff.1 high
  obtain ⟨s₁, s₂⟩ := first_digit_boxes_regroup c hL (hx.eqv.perm_apply_eq_of_fixes_torsion hLAux) (hx'.eqv.perm_apply_eq_of_fixes_torsion secondVolume)
  obtain ⟨κ, hκ⟩ := exists_line_tail_carry (p := p) (j := j) s
  set lowPair := pair2 (slotCompression p 0 ∘ A₁) (slotCompression p 0 ∘ A₂)
  set H := linearCombo (down3 p j ∘ A₁) (down3 p j ∘ A₂) s
  have uH : Uniform2 H := (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair high s)).1
  have hHDetermined : determinedBy H (pair2 (down3 p j ∘ A₁) (down3 p j ∘ A₂)) := line_point_factors_through (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) s
  have hMapEq13 : down3 p j ∘ linearCombo A₁ A₂ s = fun ω => H ω + κ (lowPair ω) := funext fun ω => hκ (A₁ ω) (A₂ ω)
  have carry : c • partitionValue W lowPair ⊞₂ x (fun ω => H ω + κ (lowPair ω)) = c • partitionValue W lowPair ⊞₂ x H := by
    rw [box_comm, shift_eq_of_le_partition hx.eqv hxF uH (ind.symm.mono hHDetermined fun _ _ e => e) κ, box_comm]
  show (c • partitionValue W (slotCompression p 0 ∘ linearCombo A₁ A₂ s) ⊞₂ x (down3 p j ∘ linearCombo A₁ A₂ s)) ⊞₂
      (c • partitionValue W (slotCompression p 0 ∘ A₂) ⊞₂ x' (down3 p j ∘ A₂)) = _
  rw [s₁, s₂, first_digit_partition_line_invariant, hMapEq13, carry]
  exact (dist_box_and_assoc_of_indep ind ((polar_partitionElement low.1).smul c) (fixed_smul (partitionElement_fixedByStabilizer low.1) c) ((hx.eqv.perm_apply_eq_of_fixes_torsion uH).mono hHDetermined)
    ((hx'.eqv.perm_apply_eq_of_fixes_torsion hAFirst).mono (snd_factors_through_pair _ _))).2.symm

end ArithmeticCore.E.PreliminaryApproximation
