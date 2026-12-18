/- Reading edition
Builds a refined model by appending coordinates multiplied by a nonzero element and, by
induction over a finite set, produces a refinement whose charts contain each element or
its inverse.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace exists_refinement_deciding_finite_set

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def appendScaledCoordinates (Y : ImportedModel L K) (z : K) (hz : z ≠ 0) : ImportedModel L K where
  M := Y.M + 1 + Y.M
  x := Fin.append (m := Y.M + 1) (n := Y.M + 1) Y.x fun i => Y.x i * z
  x_zero := by
    have h : (0 : Fin (Y.M + 1 + (Y.M + 1))) = Fin.castAdd (Y.M + 1) (0 : Fin (Y.M + 1)) := rfl
    show Fin.append (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) 0 = 1
    rw [h, Fin.append_left, Y.x_zero]
  x_ne := by
    intro j
    show Fin.append (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) j ≠ 0
    refine Fin.addCases (m := Y.M + 1) (n := Y.M + 1)
      (motive := fun j => Fin.append Y.x (fun i => Y.x i * z) j ≠ 0) (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact Y.x_ne i
    · rw [Fin.append_right]; exact mul_ne_zero (Y.x_ne i) hz
  coordinatesGenerateField := by
    rw [eq_top_iff, ← Y.coordinatesGenerateField]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨i, rfl⟩
    refine IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd (Y.M + 1) i, ?_⟩
    exact Fin.append_left _ _ i

theorem cone_coord_left (Y : ImportedModel L K) (z : K) (hz : z ≠ 0) (i : Fin (Y.M + 1)) :
    (appendScaledCoordinates Y z hz).x (Fin.castAdd (Y.M + 1) i) = Y.x i :=
  Fin.append_left (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) i

theorem cone_coord_right (Y : ImportedModel L K) (z : K) (hz : z ≠ 0) (i : Fin (Y.M + 1)) :
    (appendScaledCoordinates Y z hz).x (Fin.natAdd (Y.M + 1) i) = Y.x i * z :=
  Fin.append_right (m := Y.M + 1) (n := Y.M + 1) Y.x (fun i => Y.x i * z) i

theorem cone_chart_contains_ratio (Y : ImportedModel L K) (z : K) (hz : z ≠ 0) (j : Fin ((appendScaledCoordinates Y z hz).M + 1)) :
    ∃ b, Y.chart2 b ≤ (appendScaledCoordinates Y z hz).chart2 j ∧
      (z ∈ (appendScaledCoordinates Y z hz).chart2 j ∨ z⁻¹ ∈ (appendScaledCoordinates Y z hz).chart2 j) := by
  refine Fin.addCases (m := Y.M + 1) (n := Y.M + 1)
    (motive := fun j => ∃ b, Y.chart2 b ≤ (appendScaledCoordinates Y z hz).chart2 j ∧
      (z ∈ (appendScaledCoordinates Y z hz).chart2 j ∨ z⁻¹ ∈ (appendScaledCoordinates Y z hz).chart2 j))
    (fun b => ?_) (fun b => ?_) j
  · have hb := Y.x_ne b
    refine ⟨b, Algebra.adjoin_le ?_, Or.inl ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine Algebra.subset_adjoin ⟨Fin.castAdd (Y.M + 1) i, ?_⟩
      simp only [cone_coord_left]
    · refine Algebra.subset_adjoin ⟨Fin.natAdd (Y.M + 1) b, ?_⟩
      simp only [cone_coord_left, cone_coord_right]
      field_simp
  · have hb := Y.x_ne b
    refine ⟨b, Algebra.adjoin_le ?_, Or.inr ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine Algebra.subset_adjoin ⟨Fin.natAdd (Y.M + 1) i, ?_⟩
      simp only [cone_coord_right]
      exact mul_div_mul_right _ _ hz
    · refine Algebra.subset_adjoin ⟨Fin.castAdd (Y.M + 1) b, ?_⟩
      simp only [cone_coord_left, cone_coord_right]
      field_simp

end exists_refinement_deciding_finite_set

theorem exists_refinement_deciding_finite_set : FiniteSetChartRefinement := by
  intro L K _ _ _ Y T
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨Y, fun b => ⟨b, le_rfl⟩, fun b z hz => absurd hz (Finset.notMem_empty z)⟩
  | insert a T _ ih =>
    obtain ⟨Y', hYProp, hT⟩ := ih
    by_cases h0 : a = 0
    · refine ⟨Y', hYProp, fun b z hz => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Or.inl (h0 ▸ zero_mem _)
      · exact hT b z hz
    · refine ⟨exists_refinement_deciding_finite_set.appendScaledCoordinates Y' a h0, fun j => ?_, fun j z hz => ?_⟩
      · obtain ⟨b', hb', -⟩ := exists_refinement_deciding_finite_set.cone_chart_contains_ratio Y' a h0 j
        obtain ⟨b, hb⟩ := hYProp b'
        exact ⟨b, hb.trans hb'⟩
      · obtain ⟨b', hb', ha'⟩ := exists_refinement_deciding_finite_set.cone_chart_contains_ratio Y' a h0 j
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact ha'
        · exact (hT b' z hz).imp (fun h => hb' h) (fun h => hb' h)

end ArithmeticCore.PluriformRegularity
