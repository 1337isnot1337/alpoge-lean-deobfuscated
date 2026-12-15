/- Reading edition
Uses a weighted exponential decomposition bound to find, for an integral tensor, a
congruent integral tensor modulo a high prime power whose valuation stays within a
prescribed shift.
-/

module

public import P.Auxiliary.P.PadicDecompositionCostBoundsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {F : TensorValuation P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ}
  {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private theorem partial_sum_val_le_of_exp_bound (hG : F.g y ≤ G) (hGPos3 : 0 < G) {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ}
    {m : Fin J → ℤ} (hw : ∑ j, Real.exp ((F.val (mkLabeled (t j) y) - m j) / G) ≤ Real.exp (r / G))
    {B : ℝ} {s : Finset (Fin J)} (hs : ∀ j ∈ s, m j ≤ B) (h0 : ∑ j ∈ s, t j ≠ 0) :
    F.val (mkLabeled (∑ j ∈ s, t j) y) ≤ r + B := by
  rw [← div_le_div_iff_of_pos_right hGPos3, ← Real.exp_le_exp, add_div, Real.exp_add]
  calc Real.exp _ ≤ _ := F.exp_val_sum_le s (nonempty_of_sum_ne_zero h0) t y hG hGPos3
    _ ≤ ∑ j ∈ s, Real.exp ((F.val (mkLabeled (t j) y) - m j) / G) * Real.exp (B / G) :=
      sum_le_sum fun j hj => by
        rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
        gcongr
        linarith [hs j hj]
    _ ≤ _ := by
      rw [← sum_mul]
      gcongr
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => by positivity).trans hw

theorem PadicDecompBound.eventually_exists_integral_approx (hG : F.g y ≤ G) (hGPos3 : 0 < G) (h : PadicDecompBound F ℓ G y S r)
    (hS : Integral S) (B : ℝ) :
    ∃ (b : ℕ) (U : (∀ v, X v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, S x - U x = ℓ ^ b * k) ∧ B ≤ b ∧
      (U ≠ 0 → F.val (mkLabeled U y) ≤ r + B) := by
  rcases le_or_gt B 0 with hB | hB
  · exact ⟨0, 0, fun _ => ⟨0, by simp⟩, fun x => (hS x).imp fun n hn => by simp [hn], by simpa,
      fun h => (h rfl).elim⟩
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  let s := univ.filter fun j => (m j : ℝ) < B
  rw [← sum_add_sum_compl s] at hS ⊢
  have hE : PadicTensorBound ℓ ⌈B⌉₊ (∑ j ∈ sᶜ, t j) := PadicTensorBound.sum2 fun j hj => (hm j).mono <|
    (Int.natCast_ceil_eq_ceil hB.le).trans_le (Int.ceil_le.2 (by simpa [s] using hj))
  have hR : PadicTensorBound ℓ 0 (∑ j ∈ s, t j) := by
    simpa using (PadicTensorBound.of_integral2 hS).sub2 (hE.mono (Nat.cast_nonneg _))
  obtain ⟨M, hMSpec, hMIntegral⟩ := hR.exists_integral_scaling ⌈B⌉₊
  refine ⟨_, _, hMSpec, PadicTensorBound.exists_prime_pow_mul_of_integral (S := _ - _) (by rw [← sub_add_eq_add_sub]; exact hMIntegral.add hE)
    fun x => ⟨_, by rw [Pi.sub_apply, (hS x).choose_spec, (hMSpec x).choose_spec, ← Int.cast_sub]⟩,
    Nat.le_ceil B, fun hU => (F.smul (fun h => hU (by simp [h])) _ _).trans_le ?_⟩
  exact partial_sum_val_le_of_exp_bound hG hGPos3 hw (fun j hj => (mem_filter.1 hj).2.le) fun h => hU (by simp [h])

end AuxiliaryTheory.PlanarValuation
