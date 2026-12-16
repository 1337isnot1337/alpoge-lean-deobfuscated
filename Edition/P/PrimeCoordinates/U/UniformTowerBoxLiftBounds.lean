/- Reading edition
The two inductions choose the required accuracy first and the size bound second.
In exists_rat_approx_exponent_by_level, read the successor step backwards from
the requested accuracy a. The four-point step needs two estimates at level j
with accuracy a₄. One comes directly from induction at a₄. The other starts
with induction at a₂ and passes through explicit abc to give uniform coordinate
approximation. The first two mono lemmas raise both size exponents to max C₃ c₄
without changing a₄, so the four-point step can use a single bound.

The box induction instead pairs bounded input lifts at j + 1 with the box bound
at j, both at accuracy b. It takes max c₁ c₂ for this pair. Finally fix accuracy
5 and choose an exponent for each level j + 1 with j in Fin n. Taking their
finite supremum bounds all levels, and Filter.eventually_all makes the scale
condition simultaneous. The linear term in z still depends on the level.
-/

module

public import P.PrimeCoordinates.C.CombinationSystemConstraints
public import P.PrimeCoordinates.I.IntegerLiftsAndBoxPairsOfDigits
import P.PrimeCoordinates.I.IntervalModelToAuxiliaryStructure
import P.PrimeCoordinates.B.BoundedInputLiftInduction
import P.PrimeCoordinates.B.BoxLawLiftInductionStep

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}

private theorem HasBoundedInputLifts.mono {j a a' c c' : ℕ} (h : HasBoundedInputLifts d n C₀ j a c) (ha : a' ≤ a)
    (hc : c ≤ c') : HasBoundedInputLifts d n C₀ j a' c' := by
  filter_upwards [h, eventually_invPowers_pos_antitone, eventually_le_lambda 1] with s h he hl 𝒮 V hV hs
  obtain ⟨y, hy, hL⟩ := h 𝒮 V hV hs
  refine ⟨y, hy.mono le_rfl (pow_le_pow_right₀ hl hc), ?_⟩
  unfold GoodApprox at hL ⊢
  exact hL.mono (he.2.1 ha) fun p hp E hE => (hp E hE).trans (he.2.1 ha)
private theorem HasUniformCoordinateApproximation.mono {j a c c' : ℕ} (h : HasUniformCoordinateApproximation d n C₀ j a c) (hc : c ≤ c') :
    HasUniformCoordinateApproximation d n C₀ j a c' := by
  filter_upwards [h, eventually_le_lambda 1] with s h hl 𝒮
  obtain ⟨l, y, hy, hm⟩ := h 𝒮
  exact ⟨l, y, hy.mono le_rfl (pow_le_pow_right₀ hl hc), hm⟩
private theorem HasLinearBoxLiftBound.mono {C₁ : ℝ} {j a c c' : ℕ} (h : HasLinearBoxLiftBound d n C₀ C₁ j a c)
    (hc : c ≤ c') : HasLinearBoxLiftBound d n C₀ C₁ j a c' := by
  filter_upwards [h, eventually_le_lambda 1] with s h hl 𝒮 z hz hzJ L hL
  obtain ⟨y, hy, hl'⟩ := h 𝒮 z hz hzJ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [pow_le_pow_right₀ hl hc]), hl'⟩
private theorem exists_rat_approx_exponent_by_level (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, ∃ c, HasBoundedInputLifts d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, rat_approx_zero hA h₀ a⟩
  | succ j ih =>
    intro hj a
    obtain ⟨a₅, h₅⟩ := rat_approx_succ_of_four_point hA h₀ hj a
    obtain ⟨a₄, h₄⟩ := four_point_of_aux_and_rat_approx hA h₀ hj a₅
    obtain ⟨a₃, h₃⟩ := aux_rat_approx_of_explicit_abc hA h₀ hj a₄
    obtain ⟨a₂, h₂⟩ := explicit_abc_of_rat_approx hA h₀ hj a₃
    obtain ⟨c₂, t₂⟩ := ih (by omega) a₂
    obtain ⟨c₄, t₄⟩ := ih (by omega) a₄
    obtain ⟨C₂, e₂⟩ := h₂ c₂
    obtain ⟨C₃, e₃⟩ := h₃ C₂
    obtain ⟨C₄, e₄⟩ := h₄ (max C₃ c₄)
    exact (h₅ C₄).imp fun _ e =>
      e (e₄ ((e₃ (e₂ t₂)).mono (le_max_left _ _)) (t₄.mono le_rfl (le_max_right _ _)))
private theorem exists_approx_exponent_by_level (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) :
    ∀ j ≤ n, ∀ a, ∃ c, HasLinearBoxLiftBound d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, graded_approximation_zero hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a
    obtain ⟨b, h⟩ := graded_approximation_succ hA h₀ C₁ hj a
    obtain ⟨c₁, t₁⟩ := exists_rat_approx_exponent_by_level hA h₀ (j + 1) hj b
    obtain ⟨c₂, t₂⟩ := ih (by omega) b
    exact (h (max c₁ c₂)).imp fun _ e =>
      e (t₁.mono le_rfl (le_max_left _ _)) (t₂.mono (le_max_right _ _))
private theorem exists_uniform_tower_approx_exponent (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) :
    ∃ c : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ j : Fin n,
    ∀ (𝒮 : StructuralData A n C₀ s) (z : ℝ), 10 * s.logSizeBound n C₀ ≤ z → z ≤ C₁ * s.J →
      HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.invLogPow 5)
        (s.residueRatio * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => exists_approx_exponent_by_level hA h₀ C₁ (j + 1) j.2 5
  exact ⟨_, Filter.eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩
end AuxiliaryTheory.PrimeCoordinates
