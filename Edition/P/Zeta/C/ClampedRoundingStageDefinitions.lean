/- Reading edition
Defines clamped rounding of x/κ + R + θ down to multiples of b within [0, 2R] and proves
bounds and admissibility. Builds the combined filtration as the box sum of the shifted zero jet filtration
and the clamped jet filtration.
-/

module

public import P.Zeta.B.BlockFloorReparametrization

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.ClampedStage

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def clampedRound (κ : ℝ) (b radius : ℕ) (θ : ℝ) (x : ℝ) : ℝ :=
  b * ⌊min (max (x / κ + radius + θ) 0) (2 * (radius : ℝ)) / b⌋

theorem clampedRound_nonneg (κ : ℝ) (b radius : ℕ) (θ x : ℝ) : 0 ≤ clampedRound κ b radius θ x := by
  unfold clampedRound
  have hClampNonneg : 0 ≤ min (max (x / κ + radius + θ) 0) (2 * (radius : ℝ)) := le_min (le_max_right _ _) (by positivity)
  have hf : (0 : ℤ) ≤ ⌊min (max (x / κ + radius + θ) 0) (2 * (radius : ℝ)) / b⌋ :=
    Int.floor_nonneg.2 (div_nonneg hClampNonneg (Nat.cast_nonneg _))
  have hf' : (0 : ℝ) ≤ (⌊min (max (x / κ + radius + θ) 0) (2 * (radius : ℝ)) / b⌋ : ℝ) := by exact_mod_cast hf
  exact mul_nonneg (Nat.cast_nonneg _) hf'

theorem clampedRound_le (κ : ℝ) (b radius : ℕ) (θ x : ℝ) : clampedRound κ b radius θ x ≤ 2 * (radius : ℝ) := by
  unfold clampedRound
  have hv1 : min (max (x / κ + radius + θ) 0) (2 * (radius : ℝ)) ≤ 2 * (radius : ℝ) := min_le_right _ _
  rcases Nat.eq_zero_or_pos b with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · have hb' : (0 : ℝ) < b := by exact_mod_cast hpos
    have hfl := Int.floor_le (min (max (x / κ + radius + θ) 0) (2 * (radius : ℝ)) / b)
    calc (b : ℝ) * ⌊min (max (x / κ + radius + θ) 0) (2 * (radius : ℝ)) / b⌋
        ≤ b * (min (max (x / κ + radius + θ) 0) (2 * (radius : ℝ)) / b) := by gcongr
      _ = min (max (x / κ + radius + θ) 0) (2 * (radius : ℝ)) := by field_simp
      _ ≤ 2 * (radius : ℝ) := hv1

theorem clampedRound_isReparam {κ : ℝ} (hκ : 0 < κ) (b radius : ℕ) (θ : ℝ) : Filtration2.MonotoneWithLinearGrowth (clampedRound κ b radius θ) := by
  refine ⟨fun x y hxy => ?_, ⟨2 * (radius : ℝ), fun x => ?_⟩⟩
  · have h1 : x / κ + radius + θ ≤ y / κ + radius + θ := by gcongr
    have h2 : min (max (x / κ + radius + θ) 0) (2 * (radius : ℝ)) ≤ min (max (y / κ + radius + θ) 0) (2 * (radius : ℝ)) :=
      min_le_min_right _ (max_le_max_right _ h1)
    have h3 : min (max (x / κ + radius + θ) 0) (2 * (radius : ℝ)) / b ≤
        min (max (y / κ + radius + θ) 0) (2 * (radius : ℝ)) / b :=
      div_le_div_of_nonneg_right h2 (Nat.cast_nonneg           _)
    have h4 := Int.floor_mono h3
    have h5 : (⌊min (max (x / κ + radius + θ) 0) (2 * (radius : ℝ)) / b⌋ : ℝ) ≤
        (⌊min (max (y / κ + radius + θ) 0) (2 * (radius : ℝ)) / b⌋ : ℝ) := by exact_mod_cast h4
    unfold clampedRound
    exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg        _)
  · rw [abs_of_nonneg (clampedRound_nonneg κ b radius θ x)]
    have hClampLe := clampedRound_le κ b radius θ x
    have h7 : (0 : ℝ) ≤ 2 * (radius : ℝ) * |x| := by positivity
    nlinarith

def clampedJetFiltration (c : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b radius : ℕ) (θ : ℝ)
    (q : ℕ) : Filtration2 (M.Sub (Fin q)) :=
  Filtration2.comp (clampedRound κ b radius θ) (clampedRound_isReparam hκ b radius θ) (c.jets g hg q)

def clampedCombinedStage (c : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) {κ : ℝ} (hκ : 0 < κ) (b radius : ℕ) (θ : ℝ)
    (q : ℕ) : Filtration2 (M.Sub (Fin q)) :=
  shiftedJetFiltration (0 : M.F) q ⊞₂ clampedJetFiltration c g hg hκ b radius θ q

end ZetaTheory.Probabilistic.ClampedStage
