/- Reading edition
Combines slice dimension recursion, point counts, cusp L² characterizations and asymptotic
dimension counts to prove the exact dimension formula for weighted section spaces on a
one-dimensional cover.
-/

import P.GeometricBounds.S.SectionCountingStatements

noncomputable section

namespace ArithmeticCore.MilnorWood2.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic2 (ComplexVec normSq2)

namespace curve_section_dimension_formula

theorem dim_sections_succ_eq_add (l : BoxEstimates) (sc : SliceDimensionRecursion) (pc : SectionDimensionFormula) {X : Type} [TopologicalSpace X]
    (C : BranchedDomain X 1) (B : X → ℝ) (m : ℕ) (hC : C.IsFiniteCover) (hB : C.IsLogSumOfSquares B) (hm : 1 ≤ m) :
    dim (C.bergmanSpaceWithPotential (B + ((m + 1 : ℕ) : ℝ) • C.α)) = dim (C.bergmanSpaceWithPotential (B + (m : ℝ) • C.α)) + C.indexWeight := by
  have h1 := sc 0 X C B m hC hB hm
  have h2 := (l.slice 0 X C hC).1
  obtain ⟨a, hPoint, haMem⟩ := (h1.and h2).exists
  obtain ⟨hs, hd, -⟩ := (l.slice 0 X C hC).2 a haMem
  rw [hPoint, pc X _ _ hs, hd]

theorem sum_two_mul_sub_rearrange {k : ℕ} (β : Fin k → Option ℂ) (e : Fin k → ℕ) (a : Fin k → ℤ) :
    ∑ i, (2 * (a i - puiseuxDerivOrder (β i) (e i)) + e i - 1) =
      2 * ∑ i, a i - ∑ i, puiseuxDerivOrder (β i) (e i) + 2 * ∑ i with β i = none, (e i : ℤ) := by
  have key : ∀ i, 2 * (a i - puiseuxDerivOrder (β i) (e i)) + e i - 1 =
      2 * a i - puiseuxDerivOrder (β i) (e i) + 2 * if β i = none then (e i : ℤ) else 0 := by
    intro i
    cases β i <;> simp [puiseuxDerivOrder] <;> ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_filter]

end curve_section_dimension_formula

theorem curve_section_dimension_formula : SectionFormulaImplication := by
  intro l sc pc om lc X _ C k β e σ r B m hC hE hB hm
  obtain ⟨-, -, -, -, -, hSlice, -, -, hEndSpec⟩ := l.hData27 1 X C hC
  obtain ⟨-, -, hDegree, -, hHomogenize, hsum, -⟩ := l.restrictAux X C k β e σ r hC hE
  have hInt : C.IsDifferenceOfLogWeights B := ⟨B, 0, hB, hSlice, by simp⟩
  choose a ha using fun i => hDegree B i hInt
  have hcont : ContinuousOn B C.Ω := (hEndSpec B (Submodule.subset_span hB)).1
  have hDegB : C.degree3 B = -∑ i, (a i : ℝ) :=
    (l.degree X C hC).1 _ _ (hHomogenize B (fun i => (a i : ℝ)) hcont ha)
  have hnone : ∑ i with β i = none, e i = C.indexWeight := hsum none (by simp)
  have hDegShift := (om X C k β e σ r B hC hE hcont).2 a
  have hLeadCoeff := lc X C k β e σ r (fun i => a i - puiseuxDerivOrder (β i) (e i)) hC hE
  have hDimEventually : ∀ᶠ M : ℕ in atTop, 2 * (dim (C.bergmanSpaceWithPotential (B + (M : ℝ) • C.α)) : ℤ) =
      2 * M * C.indexWeight - 2 * ∑ i, a i + ∑ i, puiseuxDerivOrder (β i) (e i) := by
    filter_upwards [hLeadCoeff] with M hM
    rw [hDegShift M ha, hM, curve_section_dimension_formula.sum_two_mul_sub_rearrange]
    have : (∑ i with β i = none, (e i : ℤ)) = C.indexWeight := by exact_mod_cast hnone
    rw [this]
    ring
  set g : ℕ → ℤ := fun j => 2 * (dim (C.bergmanSpaceWithPotential (B + (j : ℝ) • C.α)) : ℤ) - 2 * j * C.indexWeight with hg
  have hgConst : ∀ j, g (m + j) = g m := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih, ← add_assoc]
      simp only [hg]
      rw [curve_section_dimension_formula.dim_sections_succ_eq_add l sc pc C B (m + j) hC hB (by omega)]
      push_cast
      ring
  obtain ⟨M, hM, hMGe⟩ := (hDimEventually.and (eventually_ge_atTop m)).exists
  have hgMEq : g M = g m := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hMGe
    exact hgConst j
  have hDimEq : 2 * (dim (C.bergmanSpaceWithPotential (B + (m : ℝ) • C.α)) : ℤ) =
      2 * m * C.indexWeight - 2 * ∑ i, a i + ∑ i, puiseuxDerivOrder (β i) (e i) := by
    simp only [hg] at hgMEq
    linarith
  have hR := congrArg (fun z : ℤ => (z : ℝ)) hDimEq
  push_cast at hR
  rw [hDegB]
  linarith

end ArithmeticCore.MilnorWood2.Count2
