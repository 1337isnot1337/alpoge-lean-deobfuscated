/- Reading edition
Interval integrability for products of bounded measurable functions damped by
`Real.exp (-u)`, and additivity in both arguments for the prime correlation form
`primeCorrelation` on bounded step functions. The step width `η'` is positive and every
function value is bounded by `B` in absolute value.
Warning: the plain binder `hGPrimeLe3` bounds `|g' τ u|` by `B`. It states no bound
by three.
-/

module

public import P.Zeta.C.ComplementProfileBlocks

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ZetaTheory.PrimeShiftBilinear

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]


private theorem measurable_of_is_lift_step {η' : ℝ} {f : ℝ → ℝ} (hf : IsStepConstant η' f) : Measurable f := by
  have e : f = (fun k : ℤ => f (η' * k)) ∘ (fun u : ℝ => ⌊u / η'⌋) := funext hf
  rw [e]
  exact (measurable_of_countable _).comp ((Int.floor_mono.measurable).comp (measurable_id.div_const η'))

private theorem intervalIntegrable_mul_exp_neg {a b : ℝ → ℝ} {B : ℝ} (U : ℝ) (ha : Measurable a)
    (hb : Measurable b) (hab : ∀ u, |a u| ≤ B) (hbBound : ∀ u, |b u| ≤ B) :
    IntervalIntegrable (fun u => a u * b u * Real.exp (-u)) MeasureTheory.volume 0 U := by
  have he : IntervalIntegrable (fun u => Real.exp (-u)) MeasureTheory.volume 0 U :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _
  rw [intervalIntegrable_iff] at he ⊢
  refine MeasureTheory.Integrable.bdd_mul (c := B * B) he (ha.mul hb).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hab 0)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hab u) (hbBound u) (abs_nonneg _) hB

theorem primeShiftBilinear_add_add (sh : G → ℕ → ℝ) (K₀ : ℕ) (Z U : ℝ) {η' B : ℝ} (hη : 0 < η') (f f' g g' : G → ℝ → ℝ)
    (hf : ∀ τ, IsStepConstant η' (f τ)) (hf' : ∀ τ, IsStepConstant η' (f' τ)) (hg : ∀ τ, IsStepConstant η' (g τ))
    (hg' : ∀ τ, IsStepConstant η' (g' τ)) (hfb : ∀ τ u, |f τ u| ≤ B) (hfPrimeBound : ∀ τ u, |f' τ u| ≤ B)
    (hgb : ∀ τ u, |g τ u| ≤ B) (hGPrimeLe3 : ∀ τ u, |g' τ u| ≤ B) :
    primeCorrelation sh K₀ Z U (f + f') (g + g') =
      primeCorrelation sh K₀ Z U f g + primeCorrelation sh K₀ Z U f g' + primeCorrelation sh K₀ Z U f' g +
        primeCorrelation sh K₀ Z U f' g' := by
  have key : ∀ (p j : ℕ) (c τ : G),
      ∫ u in (0 : ℝ)..U, (f + f') τ (u - j * Real.log p) * (g + g') (c ^ j * τ) u * Real.exp (-u) =
        (∫ u in (0 : ℝ)..U, f τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f τ (u - j * Real.log p) * g' (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f' τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f' τ (u - j * Real.log p) * g' (c ^ j * τ) u * Real.exp (-u)) := by
    intro p j c τ
    have hShiftedFMeasurable : Measurable (fun u => f τ (u - (j : ℝ) * Real.log p)) := (measurable_of_is_lift_step (hf τ)).comp (measurable_id.sub_const ((j : ℝ) * Real.log p))
    have mf' : Measurable (fun u => f' τ (u - (j : ℝ) * Real.log p)) := (measurable_of_is_lift_step (hf' τ)).comp (measurable_id.sub_const ((j : ℝ) * Real.log p))
    have hGMeasurable := measurable_of_is_lift_step (hg (c ^ j * τ))
    have hGPrimeMeasurable := measurable_of_is_lift_step (hg' (c ^ j * τ))
    have hShiftedFG := intervalIntegrable_mul_exp_neg U hShiftedFMeasurable hGMeasurable (fun u => hfb τ _) (hgb _)
    have hShiftedFGPrime := intervalIntegrable_mul_exp_neg U hShiftedFMeasurable hGPrimeMeasurable (fun u => hfb τ _) (hGPrimeLe3 _)
    have hFPrimeG := intervalIntegrable_mul_exp_neg U mf' hGMeasurable (fun u => hfPrimeBound τ _) (hgb _)
    have hFPrimeGPrime := intervalIntegrable_mul_exp_neg U mf' hGPrimeMeasurable (fun u => hfPrimeBound τ _) (hGPrimeLe3 _)
    rw [← intervalIntegral.integral_add hShiftedFG hShiftedFGPrime, ← intervalIntegral.integral_add (hShiftedFG.add hShiftedFGPrime) hFPrimeG,
      ← intervalIntegral.integral_add ((hShiftedFG.add hShiftedFGPrime).add hFPrimeG) hFPrimeGPrime]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  unfold primeCorrelation
  simp_rw [key]
  simp only [mul_add, Finset.sum_add_distrib]

end ZetaTheory.PrimeShiftBilinear
