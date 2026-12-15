/- Reading edition
Defines interleaving by shifted filtration steps, proves symmetry, composition and
monotonicity, and constructs discrete basic approximants within twice the grid spacing
under degree estimates.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
import P.PrimeCoordinates.F.FiltrationStepReuseAndOpposites
import P.Auxiliary.F.FiltrationDiscretizationEstimates
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.A.AdjustedDegreeDefectEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def IsInterleaved {L : Type*} [CompleteValuedLattice L] (r : ℝ) (x y : Filtration2 L) : Prop :=
  ∀ a, y.step (a + r) ≤ x.step a ∧ x.step a ≤ y.step (a - r)

section Lat
variable {L : Type*} [CompleteValuedLattice L]

theorem IsInterleaved.symm {r : ℝ} {x y : Filtration2 L} (h : IsInterleaved r x y) : IsInterleaved r y x := by
  intro a
  refine ⟨?_, ?_⟩
  · simpa using (h (a + r)).2
  · simpa using (h (a - r)).1

theorem IsInterleaved.trans {r r' : ℝ} {x y z : Filtration2 L} (h : IsInterleaved r x y) (h' : IsInterleaved r' y z) : IsInterleaved (r + r') x z := by
  intro a
  refine ⟨?_, ?_⟩
  · calc z.step (a + (r + r')) = z.step (a + r + r') := by rw [add_assoc]
      _ ≤ y.step (a + r) := (h' (a + r)).1
      _ ≤ x.step a := (h a).1
  · calc x.step a ≤ y.step (a - r) := (h a).2
      _ ≤ z.step (a - r - r') := (h' (a - r)).2
      _ = z.step (a - (r + r')) := by rw [sub_add_eq_sub_sub]

theorem IsInterleaved.mono {r r' : ℝ} {x y : Filtration2 L} (h : IsInterleaved r x y) (hr : r ≤ r') : IsInterleaved r' x y := by
  intro a
  exact ⟨le_trans (y.anti (by linarith)) (h a).1, le_trans (h a).2 (y.anti (by linarith))⟩

theorem IsInterleaved.smul_step_of_ne_zero {r : ℝ} {x y : Filtration2 L} (h : IsInterleaved r x y) {t : ℝ≥0} (ht : t ≠ 0) (a : ℝ) :
    y.step (a / t + r) ≤ (t • x).step a ∧ (t • x).step a ≤ y.step (a / t - r) := by
  rw [Filtration2.smul_step_of_ne_zero ht]
  exact h (a / t)

end Lat

variable {A : ArithmeticModel} {d : DegreeTheory A}

theorem exists_discrete_interleaved_approx {C : ℝ} (hA : d.DegreeEstimates C) {y : A.M.F} {R B : ℝ} (h : IsRat d y R B) {δ R' : ℝ}
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, A.isFiniteBasic w ∧ IsDiscreteBounded w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.mean2| ≤ 2 * δ ∧ IsInterleaved (2 * δ) w y := by
  obtain ⟨θ, ⟨hThetaLo, hThetaHi⟩, hD⟩ := d.exists_dyadic_approx h.fin hδ
  have hDeltaNe : δ ≠ 0 := hδ.ne'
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
    rw [mass_sub_eq_one, Real.sqrt_one, mul_one] at hr
    calc dist ((y.discretize δ θ hδ).translate2 (-θ)) y
        ≤ dist ((y.discretize δ θ hδ).translate2 (-θ)) (y.discretize δ θ hδ) + dist (y.discretize δ θ hδ) y :=
          dist_triangle _ _ _
      _ = |-θ| + dist y (y.discretize δ θ hδ) := by
          rw [Filtration2.dist_translate_self (mass_sub_eq_one A), dist_comm (y.discretize δ θ hδ) y]
      _ ≤ δ + δ := by
          rw [abs_neg, abs_of_nonneg hThetaLo]
          exact add_le_add hThetaHi.le hr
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
  · have e := d.D_smul_translate 1 (-θ) (y.discretize δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hD.trans h.ht
  · have hm := Filtration2.abs_degree_sub_le_dist (mass_sub_eq_one A) ((y.discretize δ θ hδ).translate2 (-θ)) y
    rw [h.mean, sub_zero] at hm
    exact hm.trans hdist
  · intro a
    rw [hStepEq a]
    exact ⟨y.anti (by linarith [hhi a]), y.anti (by linarith [hlo a])⟩

end ZeroEstimates
