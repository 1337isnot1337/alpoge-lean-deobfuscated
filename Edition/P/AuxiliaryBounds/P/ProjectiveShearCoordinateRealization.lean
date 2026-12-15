/- Reading edition
Identifies a projective linear form with a shear of the first two coordinates and
expresses its weighted interpolation value as the corresponding weighted support.
-/

module
public import P.PrimeCoordinates.I.InterpolationFormulaForAdmissibleWeights
public import P.AuxiliaryBounds.H.HyperplaneElementsFinitaryAction
public import P.AuxiliaryBounds.W.WeightedSupportSystemLinearity
public import P.AuxiliaryBounds.I.IntegerFibreInterpolationEstimates
public import P.AuxiliaryBounds.P.PrimeShiftInvarianceAndBranchPoints
public import P.AuxiliaryBounds.N.NondegeneratePairToolkit

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {p : ℕ} [Fact p.Prime]

theorem linear_form_eq_coordinate_shear (v : ZMod p) :
    tripleForm p (Function.Embedding.refl ℕ) (e p 0 + v • e p 1) = fun ω => coord2 p 0 ω + v * coord2 p 1 ω := by
  rw [linear_form_add, linear_form_smul]
  simp only [e, linear_form_single_one]
  rfl

theorem projective_vector_ne_zero (v : ZMod p) : (e p 0 + v • e p 1 : CoordSpace p) ≠ 0 := by
  intro h
  have := congrArg (fun f : CoordSpace p => f 0) h
  simp [e] at this

theorem nondegenerate_shear (v : ZMod p) : Uniform2 fun ω => coord2 p 0 ω + v * coord2 p 1 ω := by
  rw [← linear_form_eq_coordinate_shear]
  exact Admissibility.nondegenerate_tripleForm2 (projective_vector_ne_zero v)

theorem nondegenerate_pair_first_two_coords : Uniform2 (pair2 (coord2 p 0) (coord2 p 1)) := by
  have h := Admissibility.nondegenerate_pair_linear_forms (p := p) (ι := Function.Embedding.refl ℕ) Admissibility.linearIndependent_pair_basisVectors
  simpa only [e, linear_form_single_one, Function.Embedding.refl_apply] using h

theorem projective_value_eq_shear_support {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportData W) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (v : ZMod p) :
    ImportedGap.ratio_scalar_descends (D.B (Function.Embedding.refl ℕ)) γ (v : OnePoint (ZMod p)) =
      D.digitCone γ fun ω => coord2 p 0 ω + v * coord2 p 1 ω := by
  show (D.B (Function.Embedding.refl ℕ)).F γ (e p 0 + v • e p 1) = _
  rw [D.link _ γ _ hγ (projective_vector_ne_zero v), linear_form_eq_coordinate_shear]

end ZeroEstimates
