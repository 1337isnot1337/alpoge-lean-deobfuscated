import RationalAbc.ProfileDirections

/-!
# The scalar response of a projective interpolation problem

At a positive frequency μ, normalize the incoming profile to ω = γ(μ)/μ.
For a constant weight ω on the nodes, a polynomial extremal problem
returns a nonnegative gain and a map of directions. Half of the unused
weight contributes to the common profile. Only the selected direction
receives the gain.

We use four properties of that extremal problem as inputs. For
2 ≤ kω and ω ≤ 1 the common profile is μ, and all the extra weight
belongs to the evaluation direction. This also treats kω = 2, where
the gain vanishes and the selected direction is immaterial.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

variable {p k : ℕ} {S : Type} {γ : ℝ → ℝ≥0} {μ : ℝ}

-- Project 11 · P.M82173 · lines 13–16
def rescaleProfile (f : ℝ≥0 → ℝ≥0) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 :=
  μ.toNNReal * f (γ μ / μ.toNNReal)

structure ResponseBound (k : ℕ) (f : ℝ≥0 → ℝ≥0) : Prop where
  zero : f 0 = 0
  lip : ∀ ω ω', |(f ω : ℝ) - f ω'| ≤ k * |(ω : ℝ) - ω'|

-- Project 11 · P.M82173 · lines 19–22
theorem rescaleProfile_coe {f : ℝ≥0 → ℝ≥0} (hμ : 0 ≤ μ) :
    (rescaleProfile f γ μ : ℝ) = μ * f (γ μ / μ.toNNReal) := by
  rw [rescaleProfile, NNReal.coe_mul, Real.coe_toNNReal μ hμ]

theorem ratio_coe (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal μ hμ]

namespace ResponseBound

variable {f : ℝ≥0 → ℝ≥0} (h : ResponseBound k f)
include h

-- Project 11 · P.M82173 · lines 35–42
theorem continuous : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := k) fun ω ω' => by
    simpa [NNReal.dist_eq] using h.lip ω ω').continuous

theorem vanishes (h0 : γ μ = 0) : rescaleProfile f γ μ = 0 := by
  simp [rescaleProfile, h0, h.zero]

theorem rescale_lip {γ' : ℝ → ℝ≥0} (hμ : 0 < μ) :
    |(rescaleProfile f γ μ : ℝ) - rescaleProfile f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [rescaleProfile_coe hμ.le, rescaleProfile_coe hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  refine (mul_le_mul_of_nonneg_left (h.lip _ _) hμ.le).trans_eq ?_
  rw [ratio_coe hμ.le, ratio_coe hμ.le, ← sub_div, abs_div, abs_of_pos hμ]
  field_simp

-- Project 11 · P.M82173 · lines 43–52
theorem valid (hγ : ValidProfile p γ) : ValidProfile p (rescaleProfile f γ) := by
  refine ⟨measurable_real_toNNReal.mul (h.continuous.measurable.comp (hγ.1.div measurable_real_toNNReal)), ?_⟩
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have bound := h.rescale_lip (γ := γ) (γ' := 0) (zero_lt_one.trans_le hμ.1)
  rw [h.vanishes (γ := 0) rfl] at bound
  simp only [NNReal.coe_zero, sub_zero, Pi.zero_apply, NNReal.abs_eq] at bound
  have b : rescaleProfile f γ μ ≤ k * γ μ := by exact_mod_cast bound
  exact b.trans (mul_le_mul_right (hC ⟨μ, hμ, rfl⟩) k)

end ResponseBound

-- Project 11 · P.M34018 · lines 28–32, 58–62, 79–84
-- Project 11 · P.M06269 · lines 20–27
/-- Constant weights on k nodes. The last condition is the scalar
extremal input, including identification of the winning map when
the gain is positive. -/
structure ScalarResponse (k : ℕ) (S : Type) where
  gain : ℝ≥0 → ℝ≥0
  direction : ℝ≥0 → S → S
  bound : ∀ ω, gain ω ≤ k * ω
  lip : ∀ ω ω', |(gain ω : ℝ) - gain ω'| ≤ k * |(ω : ℝ) - ω'|
  switch : ∀ ω ω', direction ω ≠ direction ω' →
    min (gain ω) (gain ω') = 0 ∨ (gain ω : ℝ) + gain ω' ≤ k * |(ω : ℝ) - ω'|
  active : ∀ ω : ℝ≥0, 2 ≤ (k : ℝ) * ω → ω ≤ 1 →
    (gain ω : ℝ) = k * ω - 2 ∧ (0 < gain ω → direction ω = id)

namespace ScalarResponse

variable (R : ScalarResponse k S) (s t : S)

-- Project 11 · P.M82173 · lines 61–71
def common (ω : ℝ≥0) : ℝ≥0 := (k * ω - R.gain ω) / 2

open Classical in
def extra (ω : ℝ≥0) : ℝ≥0 := if R.direction ω s = t then R.gain ω else 0

theorem gain_zero : R.gain 0 = 0 := by simpa using R.bound 0

theorem common_coe (ω : ℝ≥0) : (R.common ω : ℝ) = (k * ω - R.gain ω) / 2 := by
  simp [common, NNReal.coe_sub (R.bound ω)]

-- Project 11 · P.M82173 · lines 72–79
theorem common_bound : ResponseBound k R.common where
  zero := by simp [common]
  lip ω ω' := by
    have h₁ := abs_le.1 (R.lip ω ω')
    have h₂ : |k * ((ω : ℝ) - ω')| = k * |(ω : ℝ) - ω'| := by rw [abs_mul, Nat.abs_cast]
    have h₃ := abs_le.1 h₂.le
    rw [R.common_coe, R.common_coe, abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₃.1, h₃.2]

-- Project 11 · P.M82173 · lines 80–96
theorem gain_le_of_switch {ω ω' : ℝ≥0} (h : R.direction ω s ≠ R.direction ω' s) :
    (R.gain ω : ℝ) ≤ k * |(ω : ℝ) - ω'| := by
  have lip := (abs_le.1 (R.lip ω ω')).2
  rcases R.switch ω ω' (fun e => h (congrFun e s)) with e | e
  · rcases min_eq_bot.1 e with e | e
    · rw [e]; positivity
    · rwa [show R.gain ω' = 0 from e, NNReal.coe_zero, sub_zero] at lip
  · exact (le_add_of_nonneg_right (NNReal.coe_nonneg _)).trans e

theorem extra_bound : ResponseBound k (R.extra s t) where
  zero := by simp [extra, R.gain_zero]
  lip ω ω' := by
    unfold extra
    split_ifs with h h' h'
    · exact R.lip ω ω'
    · simpa using R.gain_le_of_switch s fun e => h' (e ▸ h)
    · simpa [abs_sub_comm] using R.gain_le_of_switch s fun e => h (e ▸ h')
    · simp only [sub_self, abs_zero]; positivity

-- Project 11 · P.M82173 · lines 99–103
theorem extra_at {ω : ℝ≥0} (h : 0 < R.gain ω → R.direction ω s = t) :
    R.extra s t ω = R.gain ω ∧ ∀ u, u ≠ t → R.extra s u ω = 0 := by
  rcases eq_zero_or_pos (R.gain ω) with e | e
  · simp [extra, e]
  · exact ⟨by simp [extra, h e], fun u hu => by simp [extra, h e, hu.symm]⟩

-- Project 11 · P.M82173 · lines 105–123
theorem split_at (hμ : 1 ≤ μ)
    (h : γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    rescaleProfile R.common γ μ = offProfile γ μ ∧
    (∀ u, u ≠ s → rescaleProfile (R.extra s u) γ μ = 0) ∧
    rescaleProfile R.common γ μ + rescaleProfile (R.extra s s) γ μ = onProfile k γ μ := by
  have pos : 0 < μ := zero_lt_one.trans_le hμ
  rcases h with h | h
  · simp [R.common_bound.vanishes h, (R.extra_bound s _).vanishes h, offProfile, onProfile, h]
  have ne : γ μ ≠ 0 := fun e => by simp only [e, NNReal.coe_zero, mul_zero] at h; linarith [h.1]
  have r := R.active (γ μ / μ.toNNReal)
    (by rw [ratio_coe pos.le, ← mul_div_assoc, le_div_iff₀ pos]; exact h.1)
    (by rw [← NNReal.coe_le_coe, ratio_coe pos.le, NNReal.coe_one, div_le_one pos]; exact h.2)
  have g := R.extra_at s s fun e => congrFun (r.2 e) s
  have b : rescaleProfile R.common γ μ = μ.toNNReal := by
    have : R.common (γ μ / μ.toNNReal) = 1 := NNReal.coe_injective (by rw [R.common_coe, r.1]; simp)
    rw [rescaleProfile, this, mul_one]
  refine ⟨by simp [offProfile, b, ne], fun u hu => by simp [rescaleProfile, g.2 u hu], ?_⟩
  change _ = k * γ μ - μ.toNNReal
  refine eq_tsub_of_add_eq (NNReal.coe_injective ?_)
  rw [b, NNReal.coe_add, NNReal.coe_add, rescaleProfile_coe pos.le, g.1, r.1, ratio_coe pos.le,
    Real.coe_toNNReal μ pos.le]
  push_cast
  field_simp
  ring

end ScalarResponse

end RationalAbcReading.Preliminary.Exchange
