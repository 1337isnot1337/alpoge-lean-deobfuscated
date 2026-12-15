/- Reading edition
Proves norm estimates for filtrations with bounded range under unit mass, including norm
at most the radius, Gram pairing with indicators bounded by the norm, and a discrete step
decomposition of pairings.
-/

module

public import P.PrimeCoordinates.E.EvaluationTransferPenalizedEnergy
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
namespace AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling
open MetricCone

variable {L : Type*} [CompleteValuedLattice L] {x z : Filtration2 L} {R ϑ : ℝ} {r : ℕ}

theorem isBoundedBy_zero (hR : 0 ≤ R) : IsBoundedBy (0 : Filtration2 L) R :=
  ⟨by rw [Filtration2.zero_step]; exact ite_eq_left (by linarith),
    fun a ha => by rw [Filtration2.zero_step]; exact ite_eq_right (not_le.2 (by linarith))⟩

theorem norm_le_of_bounded2 (hL : mass2 L = 1) (hR : 0 ≤ R) (hx : IsBoundedBy x R) : norm2 x ≤ R := by
  have h := Filtration2.norm_sq_le_of_step_bounds hx.1 hx.2
  rw [hL, mul_one] at h
  nlinarith [normOf_nonneg x]

theorem norm_from_zero_bool_indicator_le_one (hL : mass2 L = 1) (S : L) : norm2 (Filtration2.indicator2 S) ≤ 1 := by
  nlinarith [Filtration2.norm_indicator_sq S, CompleteValuedLattice.val_le_total S, normOf_nonneg (Filtration2.indicator2 S)]

theorem abs_gram_indicator_le_norm (hL : mass2 L = 1) (S : L) (x : Filtration2 L) : |pairing2 (Filtration2.indicator2 S) x| ≤ norm2 x :=
  (abs_inner_le_norm_mul_norm _ _).trans (mul_le_of_le_one_left (normOf_nonneg x) (norm_from_zero_bool_indicator_le_one hL S))

theorem abs_degree_le (hL : mass2 L = 1) (x : Filtration2 L) : |x.mean2| ≤ norm2 x := by
  have h := abs_gram_indicator_le_norm hL ⊤ x
  rwa [Filtration2.indicator_top, Filtration2.inner_const_left, one_mul] at h

theorem gram_eq_sum_of_discrete_bounded (hTheta13 : 0 < ϑ) (hz : IsDiscreteBounded z ϑ (r * ϑ)) (u : Filtration2 L) :
    pairing2 z u = -(r * ϑ) * u.mean2
      + ϑ * ∑ v : Fin (2 * r), pairing2 (Filtration2.indicator2 (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  obtain ⟨hm, h₁, h₂⟩ := hz
  rw [Filtration2.inner_eq_integral_of_step_bounds (by positivity) h₁ h₂ u]
  congr 1
  have hStepIntegral (k : ℕ) : ∫ a in ((k : ℝ) - r) * ϑ..((k : ℝ) + 1 - r) * ϑ, pairing2 (Filtration2.indicator2 (z.step a)) u
      = ϑ * pairing2 (Filtration2.indicator2 (z.step (((k : ℝ) + 1 - r) * ϑ))) u := by
    rw [intervalIntegral.integral_congr_ae
      (g := fun _ => pairing2 (Filtration2.indicator2 (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
      intervalIntegral.integral_const, smul_eq_mul]
    · ring
    refine Filter.Eventually.of_forall fun a ha => ?_
    rw [Set.uIoc_of_le (by linarith)] at ha
    have hc : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ hTheta13, div_le_iff₀ hTheta13]
      push_cast
      constructor <;> linarith [ha.1, ha.2]
    rw [hm a, hc]
    push_cast
    ring_nf
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) (n := 2 * r) (f := fun a => pairing2 (Filtration2.indicator2 (z.step a)) u)
    fun k _ => Filtration2.intervalIntegrable_inner_indicator z u _ _
  push_cast at hs
  rw [show (0 - (r : ℝ)) * ϑ = -(r * ϑ) by ring, show (2 * (r : ℝ) - r) * ϑ = r * ϑ by ring] at hs
  rw [← hs, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k => ϑ * pairing2 (Filtration2.indicator2 (z.step (((k : ℝ) + 1 - r) * ϑ))) u)]
  exact Finset.sum_congr rfl fun k _ => hStepIntegral k

theorem discretize_isDiscreteBounded (hTheta13 : 0 < ϑ) (hz : IsBoundedBy z R) (hr : R ≤ r * ϑ) :
    IsDiscreteBounded (z.discretize ϑ 0 hTheta13) ϑ (r * ϑ) := by
  simp only [IsDiscreteBounded, IsBoundedBy, Filtration2.step_discretize, sub_zero, zero_add]
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [mul_div_assoc, show ϑ * (⌈a / ϑ⌉ / ϑ) = (⌈a / ϑ⌉ : ℝ) by field_simp, Int.ceil_intCast]
  · rw [show -(r * ϑ) / ϑ = ((-(r : ℤ) : ℤ) : ℝ) by push_cast; field_simp, Int.ceil_intCast]
    exact top_unique (hz.1 ▸ z.anti (by push_cast; linarith))
  · exact hz.2 _ (by linarith [(div_le_iff₀' hTheta13).1 (Int.le_ceil (a / ϑ))])

end AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling
