/- Reading edition
Shows that the Dedekind zeta function is real on real arguments, and that for s slightly
above one, log ζ_K(s) differs from log(1/(s−1)) by a bounded amount.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

private lemma dedekindZeta_real_im_eq_zero (K : Type*) [Field K] [NumberField K] (s : ℝ) :
    (dedekindZeta K s).im = 0 := by
  have h : dedekindZeta K s = ((∑' n : ℕ, (if n = 0 then (0 : ℝ) else
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) / (n : ℝ) ^ s) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold dedekindZeta LSeries
    congr 1
    funext n
    rw [LSeries.term_def]
    split_ifs with hn
    · simp
    · rw [Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg n)]
      push_cast
      rfl
  rw [h, Complex.ofReal_im]

theorem log_dedekindZeta_near_one_bounded (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 1, 0 < (dedekindZeta K s).re ∧ (dedekindZeta K s).im = 0 ∧
      |Real.log (dedekindZeta K s).re - Real.log (1 / (s - 1))| ≤ C := by
  set r := dedekindZeta_residue K with hr
  have hr0 : 0 < r := dedekindZeta_residue_pos K
  have hg : Tendsto (fun s : ℝ ↦ (s - 1) * (dedekindZeta K s).re) (𝓝[>] 1) (𝓝 r) := by
    have h := (Complex.continuous_re.tendsto _).comp (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
    refine h.congr' (Eventually.of_forall fun s ↦ ?_) |>.trans (by simp [hr])
    simp [Complex.mul_re, dedekindZeta_real_im_eq_zero K s]
  refine ⟨max |Real.log (r / 2)| |Real.log (2 * r)|, ?_⟩
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] 1, r / 2 < (s - 1) * (dedekindZeta K s).re :=
    hg.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ s : ℝ in 𝓝[>] 1, (s - 1) * (dedekindZeta K s).re < 2 * r :=
    hg.eventually (gt_mem_nhds (by linarith))
  have h3 : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  filter_upwards [h1, h2, h3] with s hs1 hsBound9 hAuxBound2
  have hs : 0 < s - 1 := by linarith
  set g := (s - 1) * (dedekindZeta K s).re with hgDef
  have hGPos : 0 < g := by linarith
  have hZetaReEq : (dedekindZeta K s).re = g * (1 / (s - 1)) := by
    rw [hgDef]; field_simp
  have hpos : 0 < (dedekindZeta K s).re := by
    rw [hZetaReEq]; positivity
  refine ⟨hpos, dedekindZeta_real_im_eq_zero K s, ?_⟩
  have hLogDiffEqLogG : Real.log (dedekindZeta K s).re - Real.log (1 / (s - 1)) = Real.log g := by
    rw [hZetaReEq, Real.log_mul hGPos.ne' (by positivity)]; ring
  rw [hLogDiffEqLogG]
  have hLogHalfRLtLogG : Real.log (r / 2) < Real.log g := Real.log_lt_log (by positivity) hs1
  have hLogGLtLogTwoR : Real.log g < Real.log (2 * r) := Real.log_lt_log hGPos hsBound9
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log (r / 2))
    have := le_max_left |Real.log (r / 2)| |Real.log (2 * r)|
    linarith
  · have := le_abs_self (Real.log (2 * r))
    have := le_max_right |Real.log (r / 2)| |Real.log (2 * r)|
    linarith

end ResidueRing

end RayNormReciprocity

end Deduction2
