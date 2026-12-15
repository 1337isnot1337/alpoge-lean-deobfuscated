/- Reading edition
Bounds flattened step functions associated with Galois-indexed families by shifted orbit
sums, shows mutual exclusivity across distinct indices, and rewrites filtered finite sums
as sums over fiber subtypes.
-/

module

public import P.Zeta.F.FlattenedBandProfiles

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace ZetaTheory.FlattenedStepBounds

open ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {E : ZeroDensityData2 L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}

theorem flat_eq_zero_of_empty (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hj : E.bandSet j = ∅) :
    E.flat a₀ (S k) τ j = 0 := by
  simp [ZeroDensityData2.flat, hj]

theorem flat_le_eval_log_div (h : AdmissibleSplitting E a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) {μ : ℝ}
    (hμ : μ ∈ E.bandSet j) : (E.flat a₀ (S k) τ j : ℝ) ≤ S k τ (Real.log (a₀ / μ)) := by
  have hb : BddBelow ((fun μ => S k τ (Real.log (a₀ / μ))) '' E.bandSet j) :=
    ⟨0, by rintro _ ⟨μ', -, rfl⟩; exact h.nonneg _ _ _⟩
  have h0 : 0 ≤ sInf ((fun μ => S k τ (Real.log (a₀ / μ))) '' E.bandSet j) :=
    Real.sInf_nonneg (by rintro _ ⟨μ', -, rfl⟩; exact h.nonneg _ _ _)
  exact (Nat.floor_le h0).trans (csInf_le hb ⟨μ, hμ, rfl⟩)

theorem flat_le_of_shifted_sum_le (h : AdmissibleSplitting E a₀ S n J) {M : ℝ} (hMNonneg13 : 0 ≤ M)
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.index7 + 1), ∑ k, S k (E.Frame2 ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (k : κ) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : (E.flat a₀ (S k) τ j : ℝ) ≤ M := by
  rcases (E.bandSet j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
  · rw [flat_eq_zero_of_empty k τ j hj]
    simpa using hMNonneg13
  · refine (flat_le_eval_log_div h k τ j hμ).trans ?_
    have hnn : ∀ (i : ℕ) (k' : κ), 0 ≤ S k' (E.Frame2 ^ i * τ) (Real.log (a₀ / μ) + i * Real.log E.P) :=
      fun i k' => h.nonneg _ _ _
    have h1 : S k τ (Real.log (a₀ / μ)) ≤
        ∑ k', S k' (E.Frame2 ^ (0 : ℕ) * τ) (Real.log (a₀ / μ) + ((0 : ℕ) : ℝ) * Real.log E.P) := by
      have := Finset.single_le_sum (f := fun k' => S k' (E.Frame2 ^ (0 : ℕ) * τ)
        (Real.log (a₀ / μ) + ((0 : ℕ) : ℝ) * Real.log E.P)) (fun k' _ => hnn 0 k') (Finset.mem_univ k)
      simpa using this
    have h2 := Finset.single_le_sum (f := fun i : ℕ => ∑ k', S k' (E.Frame2 ^ i * τ)
      (Real.log (a₀ / μ) + (i : ℝ) * Real.log E.P))
      (fun i _ => Finset.sum_nonneg fun k' _ => hnn i k') (Finset.mem_range.2 (Nat.succ_pos E.index7))
    exact h1.trans (h2.trans (hM τ _))

theorem flat_eq_zero_of_disjoint_support (h : AdmissibleSplitting E a₀ S n J) {k k' : κ} (hk : k ≠ k') (τ : L ≃ₐ[ℚ] L) (j : ℕ)
    (hf : E.flat a₀ (S k) τ j ≠ 0) : E.flat a₀ (S k') τ j = 0 := by
  by_contra hf'
  rcases (E.bandSet j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
  · exact hf (flat_eq_zero_of_empty k τ j hj)
  · have h1 : (1 : ℝ) ≤ S k τ (Real.log (a₀ / μ)) :=
      le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hf) (flat_le_eval_log_div h k τ j hμ)
    have hOneLeS : (1 : ℝ) ≤ S k' τ (Real.log (a₀ / μ)) :=
      le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hf') (flat_le_eval_log_div h k' τ j hμ)
    rcases h.hDisjoint7 k k' τ (Real.log (a₀ / μ)) hk with h0 | h0 <;> linarith

open Classical in
theorem aggregate_sum_flat_le (h : AdmissibleSplitting E a₀ S n J) {M : ℝ}
    (hM : ∀ τ u, ∑ i ∈ Finset.range (E.index7 + 1), ∑ k, S k (E.Frame2 ^ i * τ) (u + i * Real.log E.P) ≤ M)
    (V : (L ≃ₐ[ℚ] L) × ℕ) : (E.classMass (fun τ j => ∑ k, E.flat a₀ (S k) τ j) V : ℝ) ≤ M := by
  have := ZeroDensityData2.sum_flat_fibre_le h hM V
  unfold ZeroDensityData2.classMass
  push_cast
  rw [Finset.sum_comm]
  exact this

theorem sum_filter_eq_sum_fiber {ι : Type} [DecidableEq ι] (matrixBlock : κ → ι) (b : ι) {M : Type*} [AddCommMonoid M]
    (g : κ → M) : ∑ k ∈ Finset.univ.filter (fun k => matrixBlock k = b), g k = ∑ k : {k // matrixBlock k = b}, g k.1 :=
  Finset.sum_subtype _ (by simp) g

end ZetaTheory.FlattenedStepBounds
