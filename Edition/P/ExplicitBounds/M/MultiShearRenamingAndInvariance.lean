/- Reading edition
Decomposes disjoint multi-shears into elementary row updates to construct approximating
finite renaming actions and proves invariance of filtration approximations under dominated
multi-shears and frame shifts.
Warning: `hTowerUpdateIff` carries two meanings, a row update approximation bound and a
filtration invariance step. Neither is a step bound alone.
-/

import P.ExplicitBounds.W.WeightedRepresentationEstimates

open scoped NNReal
noncomputable section
namespace ArithBounds.PrimeFrameApproximation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore
open ArithmeticCore.G (WittCoordinateIndex PairedCoordinateIndex)

section FiniteIndices
variable {B σ : Type} [Fintype B] [DecidableEq σ]

private theorem multiShear_of_eq_zero (top bot : B → σ) {c : B → ℤ}
    (Z : σ → IntRandomVariable) (hc : ∀ β, c β = 0) : transformFrame (coordinateShear top bot c) Z = Z := by
  funext α ω
  simp [transformFrame, coordinateShear, hc]

private theorem multiShear_apply_bot {top bot : B → σ} (hs : separatedShearIndices top bot)
    (c : B → ℤ) (Z : σ → IntRandomVariable) (β : B) :
    transformFrame (coordinateShear top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp [transformFrame, coordinateShear, hs.2]

private theorem multiShear_insert_eq_rowComb [DecidableEq B] {top bot : B → σ}
    (hs : separatedShearIndices top bot) (c : B → ℤ) (Z : σ → IntRandomVariable) {b : B} {s : Finset B}
    (hb : b ∉ s) :
    transformFrame (coordinateShear top bot fun β => if β ∈ insert b s then c β else 0) Z =
      updateLinearCombination (transformFrame (coordinateShear top bot fun β => if β ∈ s then c β else 0) Z)
        (top b) (bot b) 1 (c b) := by
  funext α ω
  rw [updateLinearCombination, multiShear_apply_bot hs]
  by_cases hα : α = top b
  · subst hα
    simp only [Function.update_self, transformFrame, coordinateShear, hs.1.eq_iff]
    simp [hb]
  · simp only [Function.update_of_ne hα, transformFrame, coordinateShear]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · simp [hβ, show β ≠ b by rintro rfl; exact hα hβ.symm]
    · simp [hβ]

end FiniteIndices

namespace ScaleParameters
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ScaleParameters d n}

theorem ScaleInequalities.exists_renaming_approx_multiShear (h : K.ScaleInequalities) {σ : Type} [Fintype σ] [DecidableEq σ]
    {B : Type} [Fintype B] {top bot : B → σ} (c : B → ℤ) {Z : σ → IntRandomVariable} {z : σ → ℝ}
    (hs : separatedShearIndices top bot) (hB : Fintype.card B ≤ K.Q) (hDataZ : ApproxProductUniform Z z 0)
    (hc : ∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.scaleSq) ≤ Real.exp (z (top β))) :
    ∃ g : finiteRenamingGroup, FamilyDisagreementBound (renameFamily g Z) (transformFrame (coordinateShear top bot c) Z) (K.π / 4) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, hRowShearBound, hExistsApprox⟩ := coupling_laws_hold
  set ε := 2 * Real.exp (-K.scaleSq)
  have hε : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε := fun β => by
    rw [show z (bot β) - z (top β) = z (bot β) + K.scaleSq + (-K.scaleSq - z (top β)) by ring,
      Real.exp_add]
    calc 2 * |(c β : ℝ)| * (Real.exp (z (bot β) + K.scaleSq) * Real.exp (-K.scaleSq - z (top β)))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.scaleSq)) *
            Real.exp (-K.scaleSq - z (top β)) := by ring
      _ ≤ 2 * Real.exp (z (top β)) * Real.exp (-K.scaleSq - z (top β)) := by gcongr; exact hc β
      _ = ε := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have key : ∀ s : Finset B,
      ApproxProductUniform (transformFrame (coordinateShear top bot fun β => if β ∈ s then c β else 0) Z) z
        (s.card * ε) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [multiShear_of_eq_zero] using hDataZ
    | insert b s hb ih =>
      rw [multiShear_insert_eq_rowComb hs c Z hb, Finset.card_insert_of_notMem hb]
      have h := hRowShearBound _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by push_cast; linarith [hε b])⟩
  obtain ⟨g, hg⟩ := hExistsApprox Z _ z 0 _ hDataZ (by simpa using key Finset.univ)
  refine ⟨g, hg.trans ?_⟩
  have hQ : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := h.hundred_mul_q_pow_le_real (by norm_num)
  have hcard : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hB
  have he : 0 < Real.exp (-K.scaleSq) := Real.exp_pos _
  nlinarith [h.pi_lower_bounds.2.1, mul_le_mul_of_nonneg_right hcard he.le,
    mul_le_mul_of_nonneg_right hQ he.le]

theorem approxFiltration_multiShear_iff {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type}
    [Fintype B] {top bot : B → σ} (c : B → ℤ) (Z : σ → IntRandomVariable) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i m : ℕ) (hs : separatedShearIndices top bot)
    (hc : ∀ β, c β = 0 ∨
      ∀ l, tailWeight (fun j => a (top β, j)) l ≤ tailWeight (fun j => a (bot β, j)) l) :
    K.representsWeights (transformFrame (coordinateShear top bot c) Z) a y e i m ↔ K.representsWeights Z a y e i m := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTowerUpdateIff, -⟩ :=
    TowerApproximation2.general_approximation_statements
  refine and_congr_right' ?_
  have key : ∀ s : Finset B, TowerApproximation2.towerApproximation K.level
      (transformFrame (coordinateShear top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
        (m * K.μ) ↔ TowerApproximation2.towerApproximation K.level Z a y e (i * K.π) (m * K.μ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [multiShear_of_eq_zero]
    | insert b s hb ih =>
      rw [multiShear_insert_eq_rowComb hs c Z hb, ← ih]
      rcases hc b with h0 | hl
      · simp [h0, updateLinearCombination]
      · have h := hTowerUpdateIff K.level
          (transformFrame (coordinateShear top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
          (m * K.μ) (top b) (bot b) 1 (c b) 0 (hs.2 b b) one_ne_zero (by simp) hl
        simp only [mul_zero, add_zero] at h
        exact ⟨h.2, h.1⟩
  simpa using key Finset.univ

theorem representsWeights_shearCoordinates_iff {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (F : PairedCoordinateIndex dep → IntRandomVariable) (z : ι → ℤ) (s t : WittCoordinateIndex dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F)
    (e : ℝ)
    (i m : ℕ) (hst : ∀ β, s β ≤ t β ∨ z (G.WittCoordinateIndex.slot β) = 0) :
    K.representsWeights (G.shearCoordinates dep z F) (ξ • G.wt dep s t) y e i m ↔
      K.representsWeights F (ξ • G.wt dep s t) y e i m := by
  have hfr : G.shearCoordinates dep z F =
      transformFrame (coordinateShear (fun β : WittCoordinateIndex dep => ((β, false) : PairedCoordinateIndex dep)) (fun β => (β, true))
        fun β => z (G.WittCoordinateIndex.slot β)) F := by
    funext x ω
    rcases x with ⟨β, _ | _⟩ <;> simp [G.shearCoordinates, transformFrame, coordinateShear]
  rw [hfr]
  refine approxFiltration_multiShear_iff _ F _ y e i m
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩ fun β => ?_
  refine (hst β).symm.imp id fun h l => Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> simp_all [mul_le_mul_of_nonneg_left h ξ.2]

end ScaleParameters

end ArithBounds.PrimeFrameApproximation
