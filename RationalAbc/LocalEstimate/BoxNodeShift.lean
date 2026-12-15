import RationalAbc.FrameSamples
import RationalAbc.LocalEstimate.BoxShear
import RationalAbc.LocalEstimate.CongruencePath

/-!
# Aligning a tuple with the shear at a node

P.M40564:22–47,66–71 and P.M93939:60–78. Use a permutation on the
outcome space induced by permuting a finite set of coordinates' joint
values. It compares the entire tuples with one failure bound. Both
directions leave coordinates outside that finite set unchanged.

For the application the initial tuple has the exact box law. With a
node χ of size at most k, the mismatch costs at most
2k exp(z γ − z α), uniformly in the choice of χ.
-/

noncomputable section
open MeasureTheory
namespace RationalAbcReading.Preliminary
open ResidueSampling Selection
open LocalGeometry.PrimeCosts.Congruence

namespace ResidueSampling.Coordinates

theorem NearBox.align {σ : Type} [Fintype σ] {Z Z' : σ → IntegerSample}
    {z : σ → ℝ} {π π' : ℝ} (box : NearBox Z z π) (box' : NearBox Z' z π') :
    ∃ r : Equiv.Perm Outcome, Reindexes (X := experiment) rfl r ∧
      Reindexes (X := experiment) rfl r.symm ∧
      probability (fun ω => ∃ i, Z i (r ω) ≠ Z' i ω) ≤ π + π' := by
  have hZ : IsProbabilityMeasure (tupleLaw Z) := by unfold tupleLaw; infer_instance
  have hZ' : IsProbabilityMeasure (tupleLaw Z') := by unfold tupleLaw; infer_instance
  have first := IsLocal.tuple box.1
  have second := IsLocal.tuple box'.1
  obtain ⟨I, a, b⟩ := common_support first second
  have near : variation (tupleLaw Z) (tupleLaw Z') ≤ π + π' := by
    refine (variation_triangle _ (Measure.pi fun i => boxLaw (z i)) _).trans ?_
    exact add_le_add box.2 ((variation_comm _ _).le.trans box'.2)
  obtain ⟨g, hg, hi, agree⟩ := align_local a b (ε := π + π') fun C => by
    have h := abs_sub_le_variation (tupleLaw Z) (tupleLaw Z') C
    rw [tupleLaw, tupleLaw, map_measureReal_apply first.measurable MeasurableSet.of_discrete,
      map_measureReal_apply second.measurable MeasurableSet.of_discrete] at h
    exact (le_abs_self _).trans (h.trans near)
  refine ⟨g.symm, ⟨g.symm, I, hi, rfl⟩, ⟨g, I, hg, rfl⟩, ?_⟩
  refine (probability_mono ?_).trans agree
  rintro ω ⟨i, bad⟩ eq
  exact bad (congrFun eq i)

end ResidueSampling.Coordinates

variable {σ : Type} [Fintype σ] [DecidableEq σ] {X : Experiment}
  {h : X = Coordinates.experiment} {Z : σ → X.Ω → ℤ} {z : σ → ℝ}
  {α γ : σ} {k : ℕ}

theorem Selection.BoxTuple.align_shear (box : BoxTuple h Z z) (ne : α ≠ γ)
    {χ : ℤ} (bound : |χ| ≤ (k : ℤ)) :
    ∃ r : Equiv.Perm X.Ω, Reindexes h r ∧ Reindexes h r.symm ∧
      X.probability (fun ω => ∃ i, Z i (r ω) ≠ undo Z α γ (-χ) i ω) ≤
        2 * k * Real.exp (z γ - z α) := by
  subst X
  have first : Coordinates.NearBox Z z 0 := box
  have second := Coordinates.shear_estimate Z z 0 first α γ ne χ
  obtain ⟨r, hr, hi, close⟩ := first.align second
  have same : Coordinates.updateRow Z α γ 1 χ = undo Z α γ (-χ) := by
    simp [Coordinates.updateRow, undo]
  rw [same, zero_add, zero_add] at close
  refine ⟨r, hr, hi, close.trans ?_⟩
  have hχ : |(χ : ℝ)| ≤ k := by exact_mod_cast bound
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχ (by norm_num))
    (Real.exp_pos _).le

end RationalAbcReading.Preliminary
