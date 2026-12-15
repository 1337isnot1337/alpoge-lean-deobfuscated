/- Reading edition
Shows that moving a transfer amount between two interlaced decreasing profiles keeps every
profile decreasing, and bounds the resulting subspace distance by 2·B·T after scaling by
k.
-/

module

public import P.AuxiliaryBounds.S.ShearedFieldElementsAndErrorBound
public import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
public import P.AuxiliaryBounds.S.ShearedConeFibreInterpolation
public import P.AuxiliaryBounds.C.ConeTransferGramImprovement
public import P.AuxiliaryBounds.P.ProfileTransferDistanceBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable {p : ℕ} [Fact p.Prime]

theorem transfer_preserves_decreasing (hW : StandardWindowConventions) {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, IsDecreasingProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k)
    (hsupp : ∀ β m μ, A β m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hac : ∀ i, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (hd : ∀ m, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p, A α m μ = A γ m μ ∨ (2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧ (A α m μ : ℝ) - A γ m μ ≤ μ)) :
    ∀ β, IsDecreasingProfile n ((Function.update (Function.update A α (A α - Cone.transferAmount k (A α) (A γ))) γ
        (A γ + Cone.transferAmount k (A α) (A γ))) β) := by
  have hWindowEq : AuxiliaryTheory.CoordinateModels.admissibleInterval p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hoff : ∀ β m μ, μ ∉ AuxiliaryTheory.CoordinateModels.admissibleInterval p → A β m μ = 0 := by
    intro β m μ hμ
    by_contra h
    exact hμ (hWindowEq ▸ hsupp β m μ h)
  set t := Cone.transferAmount k (A α) (A γ) with ht
  have hTZeroOutside : ∀ m μ, μ ∉ AuxiliaryTheory.CoordinateModels.admissibleInterval p → t m μ = 0 := by
    intro m μ hμ
    simp [ht, Cone.transferAmount, hoff α m μ hμ, hoff γ m μ hμ]
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hTwoTLeGap : ∀ m μ, (t m μ : ℝ) + t m μ ≤ (A α m μ : ℝ) - A γ m μ := by
    intro m μ
    by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p
    · rcases hd m μ hμ with h | ⟨h1, _⟩
      · simp [ht, Cone.transferAmount, h]
      · have hANe : A α m μ ≠ A γ m μ := by
          intro h; rw [h, sub_self] at h1
          have : (0 : ℝ) < 2 * μ / k := by
            have : (1 : ℝ) < μ := by rw [hWindowEq] at hμ; exact hμ.1
            positivity
          linarith
        have hμ0 : 0 ≤ μ := by rw [hWindowEq] at hμ; linarith [hμ.1]
        simp only [ht, Cone.transferAmount, hANe, if_false]
        rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0]
        have : μ / k + μ / k = 2 * μ / k := by ring
        push_cast
        linarith
    · simp [hTZeroOutside m μ hμ, hoff α m μ hμ, hoff γ m μ hμ]
  have hmeas : ∀ m, Measurable (t m) := by
    intro m
    have h1 : MeasurableSet {μ | A α m μ = A γ m μ} :=
      measurableSet_eq_fun ((hA α).1 m) ((hA γ).1 m)
    exact Measurable.ite h1 measurable_const (measurable_real_toNNReal.div_const _)
  have hTNonneg : ∀ m μ, (0 : ℝ) ≤ t m μ := fun m μ => (t m μ).2
  have hTLeA : ∀ m μ, t m μ ≤ A α m μ := by
    intro m μ
    have := hTwoTLeGap m μ
    have h2 := hTNonneg m μ
    have h3 : (0 : ℝ) ≤ A γ m μ := (A γ m μ).2
    exact_mod_cast (by linarith : (t m μ : ℝ) ≤ A α m μ)
  have hchain : ∀ m μ, (A α (m + 1) μ : ℝ) ≤ A γ m μ := by
    intro m μ
    by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p
    · exact_mod_cast (hac m μ hμ).2
    · simp [hoff α (m + 1) μ hμ, hoff γ m μ hμ]
  have hSubAntitone : ∀ m μ, (A α (m + 1) μ : ℝ) - t (m + 1) μ ≤ A α m μ - t m μ := by
    intro m μ
    have h1 := hTwoTLeGap m μ
    have h2 := hTNonneg (m + 1) μ
    have h3 := hchain m μ
    have h4 := hTNonneg m μ
    linarith
  have hAddAntitone : ∀ m μ, (A γ (m + 1) μ : ℝ) + t (m + 1) μ ≤ A γ m μ + t m μ := by
    intro m μ
    have h1 := hTwoTLeGap (m + 1) μ
    have h2 := hTNonneg (m + 1) μ
    have h3 := hchain m μ
    have h4 := hTNonneg m μ
    linarith
  have hTEventuallyZero : ∀ m, n ≤ m → t m = 0 := by
    intro m hm
    funext μ
    simp [ht, Cone.transferAmount, (hA α).2.2.2 m hm, (hA γ).2.2.2 m hm]
  have hsa : IsDecreasingProfile n (A α - t) := by
    refine ⟨fun m => ((hA α).1 m).sub (hmeas m), ?_, ?_, ?_⟩
    · obtain ⟨B, hB⟩ := (hA α).2.1
      exact ⟨B, fun m μ => (tsub_le_self).trans (hB m μ)⟩
    · intro m μ
      have e1 : ((A α - t) (m + 1) μ : ℝ) = A α (m + 1) μ - t (m + 1) μ := by
        simp only [Pi.sub_apply]; exact NNReal.coe_sub (hTLeA (m + 1) μ)
      have e2 : ((A α - t) m μ : ℝ) = A α m μ - t m μ := by
        simp only [Pi.sub_apply]; exact NNReal.coe_sub (hTLeA m μ)
      have := hSubAntitone m μ
      exact_mod_cast (show ((A α - t) (m + 1) μ : ℝ) ≤ (A α - t) m μ by rw [e1, e2]; exact this)
    · intro m hm
      show A α m - t m = 0
      rw [hTEventuallyZero m hm, (hA α).2.2.2 m hm]
      simp
  have hShiftedValid : IsDecreasingProfile n (A γ + t) := by
    refine ⟨fun m => ((hA γ).1 m).add (hmeas m), ?_, ?_, ?_⟩
    · obtain ⟨B, hB⟩ := (hA α).2.1
      obtain ⟨B', hB'⟩ := (hA γ).2.1
      refine ⟨B' + B, fun m μ => add_le_add (hB' m μ) ((hTLeA m μ).trans (hB m μ))⟩
    · intro m μ
      have := hAddAntitone m μ
      exact_mod_cast this
    · intro m hm
      show A γ m + t m = 0
      rw [hTEventuallyZero m hm, (hA γ).2.2.2 m hm]
      simp
  intro β
  by_cases hBetaEq5 : β = γ
  · subst hBetaEq5
    simpa [Function.update_apply] using hShiftedValid
  · by_cases hβα : β = α
    · subst hβα
      simpa [Function.update_apply, hBetaEq5] using hsa
    · simpa [Function.update_apply, hBetaEq5, hβα] using hA β

theorem transfer_energy_bound (hW : StandardWindowConventions) {n : ℕ} {T scale12 lo hi : ℝ} (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, IsDecreasingProfile n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k) (hhi : hi ≤ scale12)
    (hac : ∀ i, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (hEval13 : ∀ m μ, (A α m μ : ℝ) - A γ m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧
      (A α m μ : ℝ) - A γ m μ ≤ μ) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    (k : ℝ) * √(∑ β, Cone.logDistanceSq2 p n ((Function.update (Function.update A α (A α - Cone.transferAmount k (A α) (A γ))) γ
        (A γ + Cone.transferAmount k (A α) (A γ))) β) (A β)) ≤ 2 * scale12 * T := by
  exact transfer_subspaceDistSq_sqrt_le hW hT hn hA hαγ hk hhi hac hEval13 hlo hlh

end ZeroEstimates
