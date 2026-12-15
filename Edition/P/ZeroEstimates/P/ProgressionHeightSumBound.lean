/- Reading edition
Bounds a sum of local heights of fibers over one arithmetic progression by the
corresponding sum over a shifted progression plus an explicit term linear in the degree
bound.
-/

module
public import P.ZeroEstimates.E.EvaluationRecurrencesAndFiberHeight
public import P.ZeroEstimates.D.DyadicTauSumBounds

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.LocalModels

variable {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2}

theorem sum_heightAt_fiber_le_shift_add (b : DimensionRealization M T) (G : GradedSectionData M) {P : ℕ} (hP : P.Prime) (hPadicScaling : T.isPadicScaling P) {K : ℕ}
    (hK : 1 ≤ K) {x : T.Sub Unit} (hx : x ∈ T.L Unit) {φ : ℝ} (hxb : T.Bounded2 x φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (v₀ v₁ : ℤ) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), T.heightAt (b.placeImage (G.fib (v₀ + P * j))) x ≤
      ∑ j ∈ Finset.range (2 ^ (K - 1)), T.heightAt (b.placeImage (G.fib (v₁ + P * j))) x +
        2 ^ (K - 1) * (4 * (K + 1) * G.dg) := by
  classical
  have hE : (0 : ℝ) ≤ 2 ^ (K + 1) := by positivity
  have hOriginMemL : T.o ∈ T.L Unit := by
    have := T.base_mem_closed Unit
    rwa [Closed2.pow_unit] at this
  have hOriginMemC : T.o ∈ T.C Unit := T.closure3 Unit hOriginMemL
  have hxC : x ∈ T.C Unit := T.closure3 Unit hx
  have hTensorNegMemL : T.scale2 (-φ) x ∈ T.L Unit := Closed2.shift_mem_lattice _ hx
  have hon : T.o ≤ T.scale2 (-φ) x := by
    have h1 : T.scale2 (-φ) (T.scale2 φ T.o) ≤ T.scale2 (-φ) x :=
      (Closed2.shift_le_shift_iff (-φ) (T.tensorPow_mem _ _ hOriginMemC) hxC).2 hxb.1
    rwa [← Closed2.shift_add5 _ _ hOriginMemC, neg_add_cancel, Closed2.shift_zero hOriginMemC] at h1
  have hTensorNegLe : T.scale2 (-φ) x ≤ T.scale2 (-(2 ^ (K + 1))) T.o := by
    have h2 : T.scale2 (-φ) x ≤ T.scale2 (-φ) (T.scale2 (-φ) T.o) :=
      (Closed2.shift_le_shift_iff (-φ) hxC (T.tensorPow_mem _ _ hOriginMemC)).2 hxb.2
    rw [← Closed2.shift_add5 _ _ hOriginMemC] at h2
    exact h2.trans (Closed2.shift_antitone (by linarith) hOriginMemC)
  have hOriginLeTensor : T.o ≤ T.scale2 (-(2 ^ (K + 1))) T.o := by
    have h3 := Closed2.shift_antitone (show -(2 : ℝ) ^ (K + 1) ≤ 0 by linarith) hOriginMemC
    rwa [Closed2.shift_zero hOriginMemC] at h3
  have key : ∀ j : ℕ, T.heightAt (b.placeImage (G.fib (v₀ + P * j))) x ≤
      T.heightAt (b.placeImage (G.fib (v₁ + P * j))) x +
        tau2 b (T.scale2 (-φ) x) (2 ^ (K + 1)) G (2 ^ (K - 1) + 1) (v₀ + P * j) (2 ^ (K + 1)) +
        tau2 b T.o (2 ^ (K + 1)) G (2 ^ (K - 1) + 1) (v₁ + P * j) (2 ^ (K + 1)) := by
    intro j
    have s₀ := (fiber_height_bounds_of_section_difference b hE hTensorNegMemL hon hTensorNegLe G (2 ^ (K - 1)) (v₀ + P * j)).2
    have s₁ := (fiber_height_bounds_of_section_difference b hE hTensorNegMemL hon hTensorNegLe G (2 ^ (K - 1)) (v₁ + P * j)).1
    have p₀ := Closed2.heightAt_shift (b.pure (G.fib (v₀ + P * j))).1 hx φ
    have p₁ := Closed2.heightAt_shift (b.pure (G.fib (v₁ + P * j))).1 hx φ
    have r₀ := (b.pure (G.fib (v₀ + P * j))).2
    have r₁ := (b.pure (G.fib (v₁ + P * j))).2
    rw [G.dim_eval_eq_growthRate] at r₀ r₁
    rw [r₀] at p₀
    rw [r₁] at p₁
    linarith
  have a₀ := sum_tau_pow_succ_le b hP hPadicScaling hE hTensorNegMemL hon hTensorNegLe G v₀ hK (N := 2 ^ (K - 1) + 1) (Nat.le_succ _)
  have a₁ := sum_tau_pow_succ_le b hP hPadicScaling hE hOriginMemL le_rfl hOriginLeTensor G v₁ hK (N := 2 ^ (K - 1) + 1) (Nat.le_succ _)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 ^ (K - 1))) => key j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hsplit : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * G.dg) =
      2 ^ (K - 1) * (2 * (K + 1) * G.dg) + 2 ^ (K - 1) * (2 * (K + 1) * G.dg) := by ring
  linarith

end ZeroEstimates.Field.SlopeEstimates
