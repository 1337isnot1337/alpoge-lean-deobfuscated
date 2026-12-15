/- Reading edition
Defines the dilation μ ↦ l·e(μ/l) of a nonnegative profile, shows it commutes with shaving
steps, computes its integral, and proves shaving never increases a profile.
-/

module
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
namespace ImportedChain
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def dilateProfile (l : ℝ) (e : ℝ → ℝ≥0) : ℝ → ℝ≥0 := fun μ => l.toNNReal * e (μ / l)

theorem shaveStep_dilate {l : ℝ} (hl : 0 < l) (k : ℕ) (e : ℝ → ℝ≥0) :
    reduceProfile k (dilateProfile l e) = dilateProfile l (reduceProfile k e) := by
  funext μ
  simp only [reduceProfile, dilateProfile]
  have h1 : Real.toNNReal μ = l.toNNReal * Real.toNNReal (μ / l) := by
    rw [← Real.toNNReal_mul hl.le, mul_div_cancel₀ μ hl.ne']
  rw [h1, mul_div_assoc, ← mul_tsub, mul_div_assoc (l.toNNReal) (e (μ / l)) 2,
    ← mul_max_of_nonneg _ _ (by positivity)]

theorem dilate_div_eq {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) (μ : ℝ) : dilateProfile l e μ / l.toNNReal = e (μ / l) := by
  unfold dilateProfile
  exact mul_div_cancel_left₀ _ (Real.toNNReal_pos.mpr hl).ne'

theorem integral_dilate {l : ℝ} (hl : 0 < l) (e : ℝ → ℝ≥0) :
    ∫ μ, (dilateProfile l e μ : ℝ) = l * (l * ∫ x, (e x : ℝ)) := by
  have h : ∀ μ, (dilateProfile l e μ : ℝ) = l * (e (μ / l) : ℝ) := fun μ => by
    simp [dilateProfile, Real.coe_toNNReal l hl.le]
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => (e x : ℝ)) l, abs_of_pos hl, smul_eq_mul]

theorem shaveStep_le (k : ℕ) (e : ℝ → ℝ≥0) (x : ℝ) : reduceProfile k e x ≤ e x :=
  max_le tsub_le_self (half_le_self (by positivity))

theorem measurable_shaveStep (k : ℕ) {e : ℝ → ℝ≥0} (he : Measurable e) : Measurable (reduceProfile k e) := by
  unfold reduceProfile
  exact (he.sub (measurable_real_toNNReal.div_const _)).max (he.div_const _)

theorem has_mono2 (w : Setup2) {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.Has2 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.Has2 ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, hf, hsum, hP⟩ := h X hX
  exact ⟨y, f, { hy with ht := hy.ht.trans hB }, hf, hsum.trans he, hP⟩


end ImportedChain
end ZeroEstimates
