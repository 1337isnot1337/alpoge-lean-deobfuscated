/- Reading edition
Shows that a rational point of radius R and height B admits a nearby finite discrete point
at mesh δ and radius R+2δ with height at most B. The new point has small first moment and
is interleaved with the original within 2δ.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
public import P.AuxiliaryBounds.F.FiltrationInterleavingAndDiscretization
import P.Auxiliary.F.FiltrationDiscretizationEstimates
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.A.AdjustedDegreeDefectEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_discrete_interleaved_approx (w : Setup2 L) {y : w.W.M.F} {R B : ℝ} (h : w.IsRat y R B) {δ R' : ℝ}
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ u, w.isFiniteBasic u ∧ IsDiscreteBounded u δ R' ∧ w.negativeDegreeIntegral u ≤ B ∧ dist u y ≤ 2 * δ ∧ |u.mean2| ≤ 2 * δ ∧
      IsInterleaved (2 * δ) u y := by
  have hm : mass2 (w.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact w.W.mass
  obtain ⟨θ, ⟨hThetaLower, hThetaUpper⟩, hD⟩ := w.exists_dyadic_approx h.fin hδ
  have hStepEq : ∀ a, ((y.discretize δ θ hδ).translate2 (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := by
    intro a
    rw [Filtration2.step_translate, Filtration2.step_discretize]
    have e : a - -θ - θ = a := by ring
    rw [e]
  have hlo : ∀ a, a ≤ θ + δ * ⌈a / δ⌉ := by
    intro a
    have h1 := Int.le_ceil (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  have hhi : ∀ a, θ + δ * ⌈a / δ⌉ < a + 2 * δ := by
    intro a
    have h1 := Int.ceil_lt_add_one (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  obtain ⟨hFinLeft, hFinRight⟩ := h.fin
  obtain ⟨hyT, hyRange⟩ := h.range
  have hdist : dist ((y.discretize δ θ hδ).translate2 (-θ)) y ≤ 2 * δ := by
    have hr := Filtration2.dist_discretize_le (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at hr
    calc dist ((y.discretize δ θ hδ).translate2 (-θ)) y
        ≤ dist ((y.discretize δ θ hδ).translate2 (-θ)) (y.discretize δ θ hδ) + dist (y.discretize δ θ hδ) y :=
          dist_triangle _ _ _
      _ = |-θ| + dist y (y.discretize δ θ hδ) := by
          rw [Filtration2.dist_translate_self hm, dist_comm (y.discretize δ θ hδ) y]
      _ ≤ δ + δ := by
          rw [abs_neg, abs_of_nonneg hThetaLower]
          exact add_le_add hThetaUpper.le hr
      _ = 2 * δ := by ring
  refine ⟨(y.discretize δ θ hδ).translate2 (-θ), ⟨hFinLeft.subset ?_, fun a => ?_⟩, ⟨fun a => ?_, ?_, ?_⟩, ?_, hdist, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, (hStepEq a).symm⟩
  · rw [hStepEq a]
    exact hFinRight _
  · rw [hStepEq a, hStepEq (δ * ⌈a / δ⌉)]
    have e : δ * (⌈a / δ⌉ : ℝ) / δ = ⌈a / δ⌉ := by field_simp
    rw [e, Int.ceil_intCast]
  · rw [hStepEq]
    apply top_unique
    calc ⊤ = y.step (-R) := hyT.symm
      _ ≤ y.step (θ + δ * ⌈-R' / δ⌉) := y.anti (by linarith [hhi (-R')])
  · intro a ha
    rw [hStepEq]
    exact hyRange _ (by linarith [hlo a])
  · have e := w.height_smul_translate 1 (-θ) (y.discretize δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hD.trans h.ht
  · have hmn := Filtration2.abs_degree_sub_le_dist hm ((y.discretize δ θ hδ).translate2 (-θ)) y
    rw [h.mean, sub_zero] at hmn
    exact hmn.trans hdist
  · intro a
    rw [hStepEq a]
    exact ⟨y.anti (by linarith [hhi a]), y.anti (by linarith [hlo a])⟩

end ZeroEstimates.Field.Quantitative2
