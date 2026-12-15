/- Reading edition
Proves that on the interior subinterval [a + β, a + Δ - β - η] the windowed block profile
is bounded below by (1 - β) times the profile sum.
-/

module

public import P.Zeta.T.TargetBlockApproximationDefinitions

@[expose] public section

namespace ZetaTheory.TargetApprox.WindowedBlock

open MeasureTheory

theorem windowedBlock_interior_lower_bound {η β a Δ : ℝ} (hη : 0 < η) (hEtaLeBeta : η ≤ β) (hBetaLe6 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (hPsiNonneg : ∀ k, 0 ≤ ψ k)
    (hPsiEqBeta : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) (u : ℝ) (hu1 : a + β ≤ u) (hu2 : u ≤ a + Δ - β - η) :
    (1 - β) * profileSum η β ψ ≤ dampedBlockSum η β a Δ ψ u := by
  have hBetaPos : 0 < β := lt_of_lt_of_le hη hEtaLeBeta
  have hu0 : 0 ≤ u := by linarith
  set m := ⌊u / η⌋₊ with hm
  have hm1 : (m : ℝ) * η ≤ u := by
    have h := Nat.floor_le (div_nonneg hu0 hη.le)
    rw [← hm] at h
    calc (m : ℝ) * η ≤ u / η * η := mul_le_mul_of_nonneg_right h hη.le
      _ = u := div_mul_cancel₀ u hη.ne'
  have huLtSucc : u < ((m : ℝ) + 1) * η := by
    have h := Nat.lt_floor_add_one (u / η)
    rw [← hm] at h
    calc u = u / η * η := (div_mul_cancel₀ u hη.ne').symm
      _ < ((m : ℝ) + 1) * η := mul_lt_mul_of_pos_right h hη
  set K := (Finset.range (⌊β / η⌋₊ + 1)).filter (fun k => ψ k ≠ 0) with hK
  have hKSuccLe : ∀ k ∈ K, ((k : ℝ) + 1) * η ≤ β := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).2
    by_contra h
    exact hk' (hPsiEqBeta k (lt_of_not_ge h))
  have hKLtM : ∀ k ∈ K, k < m := by
    intro k hk
    have h1 : ((k : ℝ) + 1) * η < ((m : ℝ) + 1) * η := by linarith [hKSuccLe k hk]
    have h2 := lt_of_mul_lt_mul_right h1 hη.le
    have h3 : (k : ℝ) < m := by linarith
    exact_mod_cast h3
  have hcast : ∀ k ∈ K, ((m - k : ℕ) : ℝ) = m - k := fun k hk => Nat.cast_sub (hKLtM k hk).le
  have hKLower : ∀ k ∈ K, (k : ℝ) * η ≤ u - ((m - k : ℕ) : ℝ) * η := by
    intro k hk
    rw [hcast k hk]
    have : ((m : ℝ) - k) * η = m * η - k * η := by ring
    linarith
  have hKUpper : ∀ k ∈ K, u - ((m - k : ℕ) : ℝ) * η < ((k : ℝ) + 1) * η := by
    intro k hk
    rw [hcast k hk]
    have : ((m : ℝ) - k) * η = m * η - k * η := by ring
    have : ((m : ℝ) + 1) * η = m * η + η := by ring
    have : ((k : ℝ) + 1) * η = k * η + η := by ring
    linarith
  have hcol : ∀ k ∈ K, shiftedStepFunction η ψ (m - k) u = ψ k := by
    intro k hk
    have hKEtaNonneg : (0 : ℝ) ≤ (k : ℝ) * η := mul_nonneg (Nat.cast_nonneg k) hη.le
    unfold shiftedStepFunction
    rw [if_pos (by linarith [hKLower k hk])]
    congr 1
    rw [Nat.floor_eq_iff (div_nonneg (by linarith [hKLower k hk]) hη.le), le_div_iff₀ hη,
      div_lt_iff₀ hη]
    exact ⟨hKLower k hk, hKUpper k hk⟩
  have hmem : ∀ k ∈ K, m - k ∈ blockIndices η β a Δ := by
    intro k hk
    have hDiffLe : ((m - k : ℕ) : ℝ) * η ≤ u := by
      have := hKLower k hk
      have : (0 : ℝ) ≤ (k : ℝ) * η := mul_nonneg (Nat.cast_nonneg k) hη.le
      linarith
    unfold blockIndices
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, by linarith⟩
    · have h1 : m ≤ ⌊(a + Δ) / η⌋₊ :=
        Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hη.le)
      have h2 := Nat.floor_le_ceil ((a + Δ) / η)
      omega
    · linarith [hKUpper k hk, hKSuccLe k hk]
  have hinj : Set.InjOn (fun k => m - k) (K : Set ℕ) := by
    intro boundExponent hOneLeK hKAddTwo hKBound h
    have := hKLtM boundExponent hOneLeK
    have := hKLtM hKAddTwo hKBound
    simp only at h
    omega
  have hsub : K.image (fun k => m - k) ⊆ blockIndices η β a Δ := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
    exact hmem k hk
  have hOutside : ∀ s ∈ blockIndices η β a Δ, s ∉ K.image (fun k => m - k) →
      0 ≤ Real.exp ((s : ℝ) * η / 2) * shiftedStepFunction η ψ s u := by
    intro s _ _
    refine mul_nonneg (Real.exp_pos _).le ?_
    unfold shiftedStepFunction
    split_ifs
    · exact hPsiNonneg _
    · exact le_rfl
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub hOutside
  rw [Finset.sum_image hinj] at hsum
  have hSumEq : profileSum η β ψ = ∑ k ∈ K, ψ k := by
    rw [profileSum, hK, Finset.sum_filter_ne_zero]
  unfold dampedBlockSum
  calc (1 - β) * profileSum η β ψ = ∑ k ∈ K, (1 - β) * ψ k := by rw [hSumEq, Finset.mul_sum]
    _ ≤ ∑ k ∈ K, Real.exp (-(u / 2)) *
          (Real.exp (((m - k : ℕ) : ℝ) * η / 2) * shiftedStepFunction η ψ (m - k) u) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [hcol k hk, ← mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_right ?_ (hPsiNonneg k)
        have h1 := Real.add_one_le_exp (-(u / 2) + ((m - k : ℕ) : ℝ) * η / 2)
        have h2 := hKUpper k hk
        have h3 := hKSuccLe k hk
        linarith
    _ = Real.exp (-(u / 2)) * ∑ k ∈ K,
          Real.exp (((m - k : ℕ) : ℝ) * η / 2) * shiftedStepFunction η ψ (m - k) u := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-(u / 2)) * ∑ s ∈ blockIndices η β a Δ,
          Real.exp ((s : ℝ) * η / 2) * shiftedStepFunction η ψ s u :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le

end ZetaTheory.TargetApprox.WindowedBlock
