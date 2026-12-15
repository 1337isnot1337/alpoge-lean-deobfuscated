import RationalAbc.LocalEstimate.BasisOrbits

/-!
# Addition of letters and rescaling a label

The projected frame uses a coordinate pair defined from complementary
submodules. The weighted frame uses the indicator of a single coordinate.
The equality of these pairs gives the formula in P.M39982:16–19.
For every label the letters respect addition of vectors. At label zero
they act by the identity. Conjugating by the torus for the same pair
singlePair a multiplies the label by the selected unit.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open BlockSubmodule BlockLaws

variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
    {κ : ℝ} {ops : FrameOperations Ω} {ι : Type}
namespace WeightedFrame
variable (X : WeightedFrame m Ω κ ops)

open Classical in
theorem letter_formula (a : ℕ) (u : BlockVector p m) (D : ℕ) (t : PrimeFieldClosure p) :
    X.project.letterAt a u D t =
      if ht : t = 0 then 1 else
        unitAction ((X.singlePair a).torus p D (Units.mk0 t ht))⁻¹ *
          X.actionHom (BlockFrame.shear a u) * unitAction ((X.singlePair a).torus p D (Units.mk0 t ht)) := by
  rw [singlePair_eq_project] <;> rfl

-- P.M39982:21–23,28–39
private theorem letter_unit (a : ℕ) (u : BlockVector p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.project.letterAt a u D t =
      unitAction ((X.singlePair a).torus p D t)⁻¹ * X.actionHom (BlockFrame.shear a u) *
        unitAction ((X.singlePair a).torus p D t) := by
  rw [X.letter_formula, dite_eq_right t.ne_zero, Units.mk0_val]

theorem letter_add (a : ℕ) (u u' : BlockVector p m) (D : ℕ) (t : PrimeFieldClosure p) :
    X.project.letterAt a (u + u') D t = X.project.letterAt a u D t * X.project.letterAt a u' D t := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · simp only [FrameSystem.letterAt_zero, mul_one]
  · simp only [X.letter_unit, BlockFrame.shear_add, map_mul, map_inv unitAction]
    group

theorem torus_letter (a : ℕ) (u : BlockVector p m) (D : ℕ) (r : (PrimeFieldClosure p)ˣ)
    (t : PrimeFieldClosure p) :
    unitAction ((X.singlePair a).torus p D r)⁻¹ * X.project.letterAt a u D t *
      unitAction ((X.singlePair a).torus p D r) = X.project.letterAt a u D (r * t) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [mul_zero, FrameSystem.letterAt_zero, mul_one, map_inv, inv_mul_cancel]
  · rw [← Units.val_mul, mul_comm r t]
    simp only [X.letter_unit, map_mul, map_inv unitAction]
    group

-- P.M30984:26 for the projection of a weighted frame.
theorem empty_orbit (D : ℕ) (i : ι) :
    X.project.familyOrbit ([] : BlockWord p m ι) D i = X.assign (vectorSpan (basisVector 0)) :=
  X.project.familyOrbit_nil D i

end WeightedFrame
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
