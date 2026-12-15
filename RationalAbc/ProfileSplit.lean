import RationalAbc.WindowMoments

/-!
# Pointwise weights for a split between two directions

For k nodes and an active frequency μ > 0 with 2μ ≤ kγ(μ), the
outgoing weights are kγ(μ) − μ and μ. This bound prevents truncated
subtraction and supplies the premise for the geometric split.
Both profiles vanish where γ vanishes. The geometric split is an input.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MeasureTheory
open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

variable {p k : ℕ} {γ : ℝ → ℝ≥0} {η l μ : ℝ}

-- Project 11 · P.M13756 · lines 80–106
theorem ValidProfile.const (c : ℝ≥0) : ValidProfile p (fun _ => c) := by
  refine ⟨measurable_const, c, ?_⟩
  rintro _ ⟨_, _, rfl⟩
  exact le_rfl

theorem ValidProfile.smul (h : ValidProfile p γ) (c : ℝ≥0) : ValidProfile p (c • γ) := by
  obtain ⟨b, hb⟩ := h.2
  refine ⟨measurable_const.mul h.1, c * b, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact mul_le_mul_of_nonneg_left (hb ⟨μ, hμ, rfl⟩) zero_le

private theorem ValidProfile.dominate (h : ValidProfile p γ) {f : ℝ → ℝ≥0}
    (hf : Measurable f) (le : ∀ μ, f μ ≤ γ μ) : ValidProfile p f := by
  obtain ⟨b, hb⟩ := h.2
  refine ⟨hf, b, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (le μ).trans (hb ⟨μ, hμ, rfl⟩)

theorem ValidProfile.indicator (h : ValidProfile p γ) {S : Set ℝ} (hs : MeasurableSet S) :
    ValidProfile p (S.indicator γ) :=
  h.dominate (h.1.indicator hs) (Set.indicator_le_self _ _)

theorem ValidProfile.toNNReal : ValidProfile p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_mono hμ.2.le

-- Project 11 · P.M68397 · line 39
theorem valid_windowProfile (η l : ℝ) : ValidProfile p (windowProfile η l) :=
  (ValidProfile.const 1).indicator (show MeasurableSet (levelInterval η l) from measurableSet_Ioo)

-- Project 11 · P.M83176 · lines 71–84
def onProfile (k : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => k * γ μ - μ.toNNReal
def offProfile (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | γ μ ≠ 0}.indicator Real.toNNReal

theorem ValidProfile.on_profile (h : ValidProfile p γ) (k : ℕ) : ValidProfile p (onProfile k γ) :=
  (h.smul k).dominate ((h.smul k).1.sub measurable_real_toNNReal) fun _ => tsub_le_self

theorem ValidProfile.off_profile (h : ValidProfile p γ) : ValidProfile p (offProfile γ) :=
  ValidProfile.toNNReal.indicator (h.1 (measurableSet_singleton 0).compl)

theorem profile_zero (h : γ μ = 0) : onProfile k γ μ = 0 ∧ offProfile γ μ = 0 := by
  simp [onProfile, offProfile, h]

theorem profile_active (h0 : 0 < μ) (h : 2 * μ ≤ k * (γ μ : ℝ)) :
    (onProfile k γ μ : ℝ) = k * γ μ - μ ∧ (offProfile γ μ : ℝ) = μ := by
  have ne : γ μ ≠ 0 := fun e => by rw [e] at h; simp at h; linarith
  have le : μ.toNNReal ≤ k * γ μ := Real.toNNReal_le_iff_le_coe.2 (by push_cast; linarith)
  rw [onProfile, NNReal.coe_sub le, offProfile, Set.indicator_of_mem (show μ ∈ {μ | γ μ ≠ 0} from ne),
    Real.coe_toNNReal _ h0.le]
  exact ⟨by push_cast; rfl, rfl⟩

-- Project 11 · P.M83176 · lines 19–21
theorem levelHi_ratio (hη : 0 < η) (hη' : η < 1 / 4) (l : ℝ) :
    levelHi η l = levelLo η l * Real.exp (logRatio η) := by
  have h : 0 < 1 - η / 4 := by linarith
  rw [logRatio, Real.exp_log (div_pos (by linarith) h), levelHi, levelLo, mul_assoc, mul_div_cancel₀ _ h.ne']

-- Project 11 · P.M47456 · lines 18–36
theorem split_window (hη : 0 < η) (hη' : η < 1 / 4) (hl : 0 < l)
    {α : ℝ≥0} (hα : α ≤ 1) (hk : 2 * Real.exp (logRatio η) ≤ k * α)
    (e : ∀ μ, (γ μ : ℝ) = levelLo η l * α * windowProfile η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
    (onProfile k γ μ : ℝ) = (k * α * levelLo η l - μ) * windowProfile η l μ ∧
    (offProfile γ μ : ℝ) = μ * windowProfile η l μ := by
  have lo := levelLo_pos hη' hl
  by_cases hw : μ ∈ levelInterval η l
  · have e₁ : (γ μ : ℝ) = levelLo η l * α := by simpa [windowProfile_mem hw] using e μ
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      have a := mul_le_mul_of_nonneg_left hk lo.le
      have b := hw.2.trans_eq (levelHi_ratio hη hη' l)
      rw [e₁]
      linarith
    obtain ⟨a, b⟩ := profile_active (lo.trans hw.1) two
    refine ⟨.inr ⟨two, e₁ ▸ (mul_le_of_le_one_right lo.le hα).trans hw.1.le⟩, ?_, ?_⟩
    · rw [a, e₁, windowProfile_mem hw, NNReal.coe_one]
      ring
    · rw [b, windowProfile_mem hw, NNReal.coe_one, mul_one]
  · have e₀ : γ μ = 0 := by simpa [windowProfile_notMem hw] using e μ
    simp [e₀, profile_zero (k := k) e₀, windowProfile_notMem hw]

end RationalAbcReading.Preliminary.Exchange
