/- Reading edition
Defines functions on places with finite degree steps and prescribed first moment, proves
closure under sums, scaling, negation and differences, monotonicity, and computes means of
comparison and gauge logarithms.
-/

import P.SurfaceInequalities.M.MultiplicativeLogFunctions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def HasMeanValue (φ : NormalizedPlace L t → ℝ) (r : ℝ) : Prop := IsAdmissiblePlaceFunction φ ∧ mean2 φ = r

namespace HasMeanValue

variable (h : MeanValueAxioms L t) {φ ψ : NormalizedPlace L t → ℝ} {r r' : ℝ}
include h

theorem map_zero10 : HasMeanValue (fun _ : NormalizedPlace L t => 0) 0 := ⟨hasFiniteDegreeSteps_zero, h.linear2.map_zero10⟩

theorem add (a : HasMeanValue φ r) (a' : HasMeanValue ψ r') : HasMeanValue (fun b => φ b + ψ b) (r + r') :=
  ⟨h.map₂ (· + ·) _ _ (by simp) a.1 a'.1, (h.linear2.add _ _ a.1 a'.1).trans (by rw [a.2, a'.2])⟩

theorem const_mul2 (c : ℝ) (a : HasMeanValue φ r) : HasMeanValue (fun b => c * φ b) (c * r) :=
  ⟨h.map₂ (fun x _ => c * x) _ _ (by simp) a.1 a.1, (h.linear2.smul c _ a.1).trans (by rw [a.2])⟩

theorem mul_const2 (c : ℝ) (a : HasMeanValue φ r) : HasMeanValue (fun b => φ b * c) (r * c) := by
  simpa only [mul_comm] using a.const_mul2 h c

theorem neg2 (a : HasMeanValue φ r) : HasMeanValue (fun b => -φ b) (-r) := by simpa using a.const_mul2 h (-1)

theorem sub2 (a : HasMeanValue φ r) (a' : HasMeanValue ψ r') : HasMeanValue (fun b => φ b - ψ b) (r - r') := by
  simpa only [sub_eq_add_neg] using a.add h (a'.neg2 h)

theorem sum2 {J : Type} (s : Finset J) {φ : J → NormalizedPlace L t → ℝ} {r : J → ℝ} (a : ∀ j ∈ s, HasMeanValue (φ j) (r j)) :
    HasMeanValue (fun b => ∑ j ∈ s, φ j b) (∑ j ∈ s, r j) := by
  induction s using Finset.induction_on with
  | empty => simpa using map_zero10 h
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (a j (Finset.mem_insert_self _ _)).add h (ih fun i hi => a i (Finset.mem_insert_of_mem hi))

theorem le (a : HasMeanValue φ r) (a' : HasMeanValue ψ r') (hle : ∀ b, φ b ≤ ψ b) : r ≤ r' :=
  a.2 ▸ a'.2 ▸ h.linear2.mono h.both a.1 a'.1 hle

end HasMeanValue

variable {F ι : Type} [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] [Fintype ι] {s : ι → F}

theorem mean_compare_eq_neg_affine_height (hF : StructuralData) (ht : FunctionFieldBase L t) (hs : s ≠ 0) (x : Place5 Ω F) :
    HasMeanValue (fun b : NormalizedPlace L t => size2 (localizationAt s x b.1)) (-negativeFirstMoment L s t x) :=
  ⟨((hF L Ω F t ht ι s hs).1 x).2.2.2.2.1, by simp [negativeFirstMoment]⟩

theorem mean_section_gauge_eq_coeff_degree (k : GaloisBasis) (hN : SectionGaugeAdmissibility) (ht : FunctionFieldBase L t) (hs : s ≠ 0) {σ : F} (h0 : σ ≠ 0)
    (hσ : σ ∈ riemannRochSpace2 Ω (poleDivisor Ω s)) :
    HasMeanValue (fun b : NormalizedPlace L t => size2 (sectionGauge s 1 b.1 σ)) (vectorDegree (fun b : NormalizedPlace L t => sectionGauge s 1 b.1) σ) :=
  ⟨((k.degreeSub.degree L Ω t ht F F F).line _ _ σ (hN L Ω F t ht ι s hs 1) (by simpa using hσ) h0).1, rfl⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
