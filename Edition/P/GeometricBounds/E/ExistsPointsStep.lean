/- Reading edition
Proves that sections with positive vanishing order vanish at the base point and nonzero
sections do not vanish on positive-volume sets to establish the point existence step.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

open MeasureTheory Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Core

section
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma eq_zero_of_vanishesAt {U : BranchedDomain X n} {f : X → ℂ} {x : X} {m : ℕ} (hx : x ∈ U.Ω)
    (hm : 0 < m) (h : U.VanishesAt2 f x m) : f x = 0 := by
  obtain ⟨C, hC⟩ := h
  have hle := hC.self_of_nhdsWithin hx
  rw [sub_self, norm_zero, zero_pow hm.ne', mul_zero] at hle
  exact norm_le_zero_iff.mp hle

private lemma exists_ne_zero_of_volume_ne_zero (additionLawsExistIff : BoxEstimates) {U : BranchedDomain X n} (hU : U.IsConnectedFiniteCover)
    {φ : X → ℝ} {σ : X → ℂ} (hσ : σ ∈ U.boundedStepPoints φ) (hSigmaNeZero4 : σ ≠ 0) {S : Set X} (hS : S ⊆ U.Ω)
    (hvol : volume (U.p '' S) ≠ 0) : ∃ w ∈ S, σ w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hx : ∃ x ∈ U.Ω, σ x ≠ 0 := by
    by_contra h
    push Not at h
    apply hSigmaNeZero4
    funext x
    by_cases hx : x ∈ U.Ω
    · exact h x hx
    · exact hσ.2.1 x hx
  have hConn := ((additionLawsExistIff.hAddition3 n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected σ hσ.1 hx).2
  exact hvol (measure_mono_null (image_mono (t := {x ∈ U.Ω | σ x = 0}) fun w hw => ⟨hS hw, hcon w hw⟩) hConn)

end

theorem exists_points_step : ExistsPointsStep := by
  classical
  intro additionLawsExistIff _ hbound n c μ t X _ U Λ hU hΛ hμ ht hvol
  let Chain : ℕ → Prop := fun r => ∃ x : Fin r → X, ∀ i, x i ∈ U.Ω ∧ U.CombinationSystem c (x i) (t * μ) ∧
    ∃ k : ℕ, 0 < k ∧ ∃ σ ∈ U.boundedStepPoints ((k : ℝ) • Λ), σ (x i) ≠ 0 ∧ ∀ j < i, U.VanishesAt2 σ (x j) (k * μ)
  set N := ⌈U.volume3 (Λ + (c / t : ℝ) • U.α)⌉₊
  have hle : ∀ r, Chain r → r ≤ N := by
    rintro r ⟨x, hx⟩
    have hb := hbound n c μ t r X U Λ x hU hΛ ht hx
    have hOneLePow : (1 : ℝ) ≤ (μ : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast hμ)
    have hr : (r : ℝ) ≤ N :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg r) hOneLePow) (hb.trans (Nat.le_ceil _))
    exact_mod_cast hr
  have h0 : Chain 0 := ⟨Fin.elim0, fun i => i.elim0⟩
  obtain ⟨r, hrEq⟩ : ∃ r, r = Nat.findGreatest Chain N := ⟨_, rfl⟩
  have hr : Chain r := hrEq ▸ Nat.findGreatest_spec (Nat.zero_le N) h0
  obtain ⟨x, hx⟩ := hr
  refine ⟨r, x, ?_, fun i => (hx i).1, hbound n c μ t r X U Λ x hU hΛ ht hx, ?_⟩
  · intro i j hij
    by_contra hNonzero
    have key : ∀ a b : Fin r, a < b → x a ≠ x b := by
      intro a b hab heq
      obtain ⟨-, -, k, hk, σ, -, hSigmaSpec, hSigmaSpec20⟩ := hx b
      have := eq_zero_of_vanishesAt (hx a).1 (Nat.mul_pos hk hμ) (hSigmaSpec20 a hab)
      exact hSigmaSpec (heq ▸ this)
    rcases lt_or_gt_of_ne hNonzero with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · intro k hk σ hσ hSigmaProp
    by_contra hSigmaNeZero4
    obtain ⟨w, ⟨hwMem, hwProp⟩, hw⟩ :=
      exists_ne_zero_of_volume_ne_zero additionLawsExistIff hU hσ hSigmaNeZero4 (fun w hw => hw.1) hvol
    have hnext : Chain (r + 1) := by
      refine ⟨fun i => if h : (i : ℕ) < r then x ⟨i, h⟩ else w, fun i => ?_⟩
      by_cases hi : (i : ℕ) < r
      · obtain ⟨hm, hj, k', hk', σ', hσ', hNonzero, hSigmaSpec20⟩ := hx ⟨i, hi⟩
        simp only [hi, ↓reduceDIte]
        refine ⟨hm, hj, k', hk', σ', hσ', hNonzero, fun j hj => ?_⟩
        have hji : (j : ℕ) < i := hj
        have hJLtR : (j : ℕ) < r := hji.trans hi
        simp only [hJLtR, ↓reduceDIte]
        exact hSigmaSpec20 ⟨j, hJLtR⟩ hji
      · simp only [hi, ↓reduceDIte]
        refine ⟨hwMem, hwProp, k, hk, σ, hσ, hw, fun j hj => ?_⟩
        have hJLtR : (j : ℕ) < r := lt_of_lt_of_le hj (Nat.lt_succ_iff.mp i.isLt)
        simp only [hJLtR, ↓reduceDIte]
        exact hSigmaProp ⟨j, hJLtR⟩
    exact Nat.findGreatest_is_greatest (hrEq ▸ Nat.lt_succ_self r) (hle _ hnext) hnext

end ArithmeticCore.MilnorWood2.Core
