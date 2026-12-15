import RationalAbc.Lifts.MetricCone
import RationalAbc.Lifts.HalfScaleDistance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Analysis.Real.Sqrt

/-!
# Sum defect for the lift family

Reading edition of Alpöge–Anonymous–Claude, MIT Project 11.

The lift family uses two full-weight slots and `sampleCount t` half-weight
slots. The two full-weight slots incur a linear approximation error.
Radial contraction makes the error in each half-weight slot quadratic.

The test family supplies a lower bound on the polar pairing of the
combination with a reference point. The cone Cauchy–Schwarz inequality
then converts this bound into a lower bound on the combination norm.
Subtracting that bound from the sum of the individual norms gives the
sum defect.

The arithmetic construction of the test family stays external. The proof
works in any Hadamard metric cone. The parameters `lower` and `upper`
represent the values `lo η l` and `v579514 η l` in the source. Passing
these values directly keeps the geometric estimate independent of the
arithmetic scale construction.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Lifts

open MetricCone

/-! ## Numerical parameters -/

-- Project 11 · P.M54950 · line 21
/-- Number of half-weight samples at scale `t`. The ceiling gives an
integer sample count without decreasing the prescribed real scale. -/
def sampleCount (t : ℝ) : ℕ := ⌈t ^ 7⌉₊

-- Project 11 · P.M54950 · line 22
/-- The first two slots retain their full radial scale. Every subsequent
slot uses half scale so that its approximation error becomes quadratic. -/
def slotWeight {k : ℕ} (v : Fin k) : ℝ≥0 :=
  if (v : ℕ) < 2 then 1 else 1 / 2

-- Project 11 · P.M54950 · line 23
/-- Total radial weight of two full slots and `sampleCount t` half slots.
Its reciprocal normalizes the corresponding weighted combination. -/
def totalSlotWeight (t : ℝ) : ℝ≥0 :=
  2 + (sampleCount t : ℝ≥0) / 2

-- Project 11 · P.M54950 · lines 24, 26
/-- Upper bound for the loss between the sum of the slot norms and the
norm of their combination.

The first term comes from the test-family pairing estimate. The next two
terms account for the full-weight and half-weight slots. The last term
charges the same perturbation allowance `r` to every slot.

Here `lower` and `upper` are the two arithmetic scale values. Their
product `lower * (upper - lower)` is the source's test-family penalty. -/
def sumDefectBound (t lower upper ν e r : ℝ) : ℝ :=
  lower * (upper - lower) / (ν - 1) +
    4 * e + (sampleCount t : ℝ) * e ^ 2 / ν +
    r * ((sampleCount t : ℝ) + 2)

-- Project 11 · P.M54950 · line 27
/-- Decay factor for one lift step. The square-root denominator gives
an additional half power of decay beyond the fifth inverse power. -/
def stepDecay (t : ℝ) : ℝ :=
  t⁻¹ ^ 5 / Real.sqrt t

/-! ## Weight normalization -/

-- Project 11 · P.M55760 · lines 10–13
/-- The two initial slots contribute `2`. Each of the remaining `k`
slots contributes `1 / 2`. Splitting the finite sum twice isolates the
two exceptional weights and leaves a constant sum. -/
theorem sum_slotWeight (k : ℕ) :
    ∑ v : Fin (k + 2), (slotWeight v : ℝ) = 2 + (k : ℝ) / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [slotWeight, Fin.val_succ]; ring

/-! ## Geometric control of the sum defect -/

section SumDefect

variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

-- Project 11 · P.M54950 · lines 55–58
-- Project 11 · P.M40305 · lines 29–83
/-- Control the sum defect of a combination in a Hadamard metric cone.

The map `index` assigns a test-family index to each slot. The predicate
`eligible` records the external restriction on the input points. In the
arithmetic application, this restriction requires zero mean.

The hypothesis `hT` supplies a test family `γ` of common radius `μ`.
It stays within `3 / t` of the reference family `q` and gives a polar
pairing lower bound for every eligible input family. The proof needs
no further algebraic properties of `comb`.

The reference radius and the scale assumptions imply `0 < μ`. We can
therefore cancel `μ` after applying the cone Cauchy–Schwarz inequality.

For a full-weight slot, the triangle inequality bounds the loss by
`2 * e`. For a half-weight slot, the half-scale distance estimate bounds
it by `e ^ 2 / ν`. Moving the weighted point to `a v` changes both its
norm and its distance to the test point by at most `r₀`. This accounts
for the allowance `2 * r₀` in every slot. -/
theorem control_sum_defect
    {t lower upper ν r e r₀ : ℝ}
    (index : Fin (sampleCount t + 2) → ℤ)
    (comb : (Fin (sampleCount t + 2) → X) → ℤ → X)
    (eligible : X → Prop)
    (q : ℤ → X)
    (hT : ∃ (γ : ℤ → X) (μ : ℝ), ∀ σ : ℤ,
      coneNorm (γ σ) = μ ∧
      dist (γ σ) (q σ) ≤ 3 / t ∧
      ∀ b : Fin (sampleCount t + 2) → X, (∀ v, eligible (b v)) →
        μ * ((∑ v, (μ - dist (b v) (γ (index v)))) -
          lower * (upper - lower) / (ν - 1)) ≤
          coneInner (comb b σ) (γ σ))
    (y a : Fin (sampleCount t + 2) → X)
    (σ : ℤ)
    (ht : 10 ^ 6 ≤ t)
    (hν : 10 ≤ ν)
    (hq : ∀ τ : ℤ, coneNorm (q τ) = ν)
    (he : e ≤ ν / 5)
    (hslots : ∀ v,
      coneNorm (y v) = r ∧
      dist (y v) (q (index v)) ≤ e - 1 ∧
      eligible (a v) ∧
      dist (a v) (slotWeight v • y v) ≤ r₀) :
    (∑ v, coneNorm (a v)) - coneNorm (comb a σ) ≤
      sumDefectBound t lower upper ν e (2 * r₀) := by
  -- Project 11 · P.M40305 · lines 31–39
  -- The reference radius controls the test radius from below.
  obtain ⟨γ, μ, hγ⟩ := hT
  have ht_pos : 0 < t := by
    linarith
  have hscale : 3 / t ≤ 1 := by
    rw [div_le_one ht_pos]
    linarith
  have hμ : ν - 3 / t ≤ μ := by
    have h := MetricCone.coneNorm_le_add_dist (q σ) (γ σ)
    rw [hq σ, (hγ σ).1, dist_comm (q σ) (γ σ)] at h
    linarith [(hγ σ).2.1]
  have hμ_pos : 0 < μ := by
    linarith
  have hν_pos : 0 < ν := by
    linarith
  have hmargin : ν / 2 + e ≤ μ := by
    linarith

  -- Project 11 · P.M40305 · lines 40–44
  -- The pairing estimate and the cone Cauchy–Schwarz inequality have
  -- the same positive factor μ. Cancelling it gives the norm estimate.
  have hS :
      (∑ v, (μ - dist (a v) (γ (index v)))) -
        lower * (upper - lower) / (ν - 1) ≤
        coneNorm (comb a σ) := by
    have h :=
      ((hγ σ).2.2 a (fun v => (hslots v).2.2.1)).trans
        (MetricCone.coneInner_le_mul_coneNorm (comb a σ) (γ σ))
    rw [(hγ σ).1, mul_comm (coneNorm (comb a σ)) μ] at h
    exact le_of_mul_le_mul_left h hμ_pos

  -- Project 11 · P.M40305 · lines 45–66
  -- Each slot contributes its norm minus the radial gain certified
  -- by the test family. Compare first with the exact weighted point.
  have hslot : ∀ v : Fin (sampleCount t + 2),
      coneNorm (a v) - μ + dist (a v) (γ (index v)) ≤
        if (v : ℕ) < 2 then 2 * e + 2 * r₀
        else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, hyq, _, ha⟩ := hslots v
    obtain ⟨hγnorm, hγq, _⟩ := hγ (index v)
    have hqnorm := hq (index v)
    have hyγ : dist (y v) (γ (index v)) ≤ e - 1 + 3 / t := by
      have htri :=
        dist_triangle (y v) (q (index v)) (γ (index v))
      rw [dist_comm (q (index v)) (γ (index v))] at htri
      linarith
    have hay :=
      MetricCone.coneNorm_le_add_dist (a v) (slotWeight v • y v)
    have htri :=
      dist_triangle (a v) (slotWeight v • y v) (γ (index v))
    unfold slotWeight at hay htri ha
    split_ifs at hay htri ha ⊢ with hv
    · -- Full scale leaves two linear distance errors.
      rw [one_smul] at hay htri ha
      have hr := MetricCone.coneNorm_le_add_dist (y v) (q (index v))
      rw [hy, hqnorm] at hr
      rw [hy] at hay
      linarith
    · -- At half scale, the radial norm cancels the first-order term
      -- in the distance estimate. Only the quadratic error remains.
      have hd : dist (y v) (γ (index v)) ≤ e := by
        linarith
      have hx : ν / 2 + e ≤ coneNorm (γ (index v)) := by
        rw [hγnorm]
        exact hmargin
      have hhalf :=
        dist_half_smul_le (γ (index v)) (y v) e ν hd hν_pos hx
      rw [MetricCone.coneNorm_smul, hy] at hay
      rw [hγnorm, hy] at hhalf
      have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by
        push_cast
        rfl
      rw [hcoe] at hay
      linarith

  -- Project 11 · P.M40305 · lines 67–73
  -- Separate the first two terms. The remaining sum has exactly
  -- sampleCount t copies of the half-scale error.
  have hsum :
      (∑ v : Fin (sampleCount t + 2),
        (coneNorm (a v) - μ + dist (a v) (γ (index v)))) ≤
        2 * (2 * e + 2 * r₀) +
          (sampleCount t : ℝ) * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => hslot v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

  -- Project 11 · P.M40305 · lines 74–77
  -- Express the difference of the two sums as the sum of the local
  -- losses. This puts the norm estimate and the slot estimate in
  -- the same algebraic form.
  have hsplit :
      (∑ v, coneNorm (a v)) -
        (∑ v, (μ - dist (a v) (γ (index v)))) =
      ∑ v, (coneNorm (a v) - μ + dist (a v) (γ (index v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring

  -- Project 11 · P.M40305 · lines 78–83
  -- Collect the test-family penalty, the two linear errors, the
  -- quadratic sample errors, and the perturbation of every slot.
  have hbound :
      sumDefectBound t lower upper ν e (2 * r₀) =
        lower * (upper - lower) / (ν - 1) +
          (2 * (2 * e + 2 * r₀) +
            (sampleCount t : ℝ) * (e ^ 2 / ν + 2 * r₀)) := by
    unfold sumDefectBound
    ring
  rw [hbound]
  linarith only [hS, hsum, hsplit]

end SumDefect

end RationalAbcReading.Lifts
