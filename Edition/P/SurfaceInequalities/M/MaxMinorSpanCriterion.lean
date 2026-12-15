/- Reading edition
Proves basic facts about weighted maximal minors over a field, such as minor bounds and
column-update determinant expansions, and assembles them into a criterion for when a
vector lies in the span.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph.SpanCriterion

open Matrix

variable {k J : Type} {r : ℕ}

theorem abs_value_sum_le_of_nonarchimedean [Field k] {ι : Type} {v : AbsoluteValue k ℝ} (hWitness : IsNonarchimedean v) (s : Finset ι)
    (f : ι → k) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, v (f i) ≤ M) : v (∑ i ∈ s, f i) ≤ M :=
  Finset.sum_induction f (fun x => v x ≤ M) (fun a b ha hb => (hWitness a b).trans (max_le ha hb))
    (by simpa using hM) h

theorem weightedMaxMinor_one_eq_iSup_det [Field k] (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) J k) :
    weightedMaxMinor v A 1 = ⨆ σ : Fin r → J, v (A.submatrix id σ).det := by
  simp [weightedMaxMinor]

theorem det_minor_le_weightedMaxMinor [Field k] [Finite J] (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) J k)
    (σ : Fin r → J) :
    v (A.submatrix id σ).det ≤ weightedMaxMinor v A 1 := by
  rw [weightedMaxMinor_one_eq_iSup_det]
  exact le_ciSup (f := fun σ : Fin r → J => v (A.submatrix id σ).det)
    (Set.finite_range _).bddAbove σ

theorem updateCol_submatrix_eq_submatrix_update [Field k] (A : Matrix (Fin r) J k) (σ : Fin r → J) (i : Fin r) (j : J) :
    (A.submatrix id σ).updateCol i (fun l => A l j) = A.submatrix id (Function.update σ i j) := by
  ext l m
  by_cases h : m = i
  · subst h
    simp
  · simp [Matrix.updateCol_ne h, Function.update_of_ne h]

theorem mul_vec_eq_sum_smul_columns [Field k] [Fintype J] (A : Matrix (Fin r) J k) (c : J → k) :
    A *ᵥ c = ∑ j, c j • fun l => A l j := by
  ext l
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem det_updateCol_mulVec_eq_sum [Field k] [Fintype J] (A : Matrix (Fin r) J k) (σ : Fin r → J)
    (i : Fin r) (c : J → k) :
    ((A.submatrix id σ).updateCol i (A *ᵥ c)).det =
      ∑ j, c j * (A.submatrix id (Function.update σ i j)).det := by
  rw [← Matrix.cramer_apply, mul_vec_eq_sum_smul_columns, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply,
    updateCol_submatrix_eq_submatrix_update]

theorem mulVec_scatter_eq_submatrix_mulVec [Field k] [Fintype J] [DecidableEq J] (A : Matrix (Fin r) J k)
    (σ : Fin r → J) (x : Fin r → k) :
    A *ᵥ (fun j => ∑ m, if σ m = j then x m else 0) = A.submatrix id σ *ᵥ x := by
  ext l
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph.SpanCriterion

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

open Matrix SpanCriterion

theorem span_of_weighted_minors : SpanOfWeightedMinors := by
  intro _ k J _ _ r v A ω hWitness _ hpos y
  classical
  constructor
  · rintro ⟨c, hc, rfl⟩ σ i
    rw [det_updateCol_mulVec_eq_sum]
    refine abs_value_sum_le_of_nonarchimedean hWitness _ _ hpos.le fun j _ => ?_
    rw [map_mul]
    calc v (c j) * v (A.submatrix id (Function.update σ i j)).det
        ≤ 1 * weightedMaxMinor v A 1 := mul_le_mul (hc j) (det_minor_le_weightedMaxMinor v A _) (v.nonneg _) zero_le_one
      _ = weightedMaxMinor v A 1 := one_mul _
  · intro H
    have hNonempty : Nonempty (Fin r → J) := by
      by_contra h
      rw [not_nonempty_iff] at h
      rw [weightedMaxMinor_one_eq_iSup_det, Real.iSup_of_isEmpty] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨σ, hσ⟩ := exists_eq_ciSup_of_finite (f := fun σ : Fin r → J => v (A.submatrix id σ).det)
    rw [← weightedMaxMinor_one_eq_iSup_det] at hσ
    set B := A.submatrix id σ with hB
    have hDetNeZero : B.det ≠ 0 := v.pos_iff.mp (hσ ▸ hpos)
    set x : Fin r → k := (B.det)⁻¹ • B.cramer y with hx
    have hxLeOne : ∀ m, v (x m) ≤ 1 := fun m => by
      rw [hx, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, Matrix.cramer_apply, hσ,
        inv_mul_le_iff₀ hpos, mul_one]
      exact H σ m
    refine ⟨fun j => ∑ m, if σ m = j then x m else 0, fun j => ?_, ?_⟩
    · refine abs_value_sum_le_of_nonarchimedean hWitness _ _ zero_le_one fun m _ => ?_
      split_ifs
      · exact hxLeOne m
      · simp
    · rw [mulVec_scatter_eq_submatrix_mulVec, ← hB, hx, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul,
        inv_mul_cancel₀ hDetNeZero, one_smul]

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
