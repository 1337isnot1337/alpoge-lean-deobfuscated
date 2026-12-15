/- Reading edition
Shows that if a derivation of ℂ is bounded on the images of a valuation frame, then it is
bounded on the image of every valuation-integral element under an embedding compatible
with the valuations.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.ComplexTranscendence
open ArithmeticCore.AbelianHeights2.Neron2 ArithmeticCore.AbelianHeights2.Dual ArithmeticCore.AbelianHeights2.Semistable2 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
theorem derivation_bound_of_frame [Algebra AlgebraicNumbers3 ℂ] {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {g : ℕ} {v : Valuation F ℝ≥0}
    {T : Fin g → F} (hT : IsBoundedDifferentialFrame v T) (a : F →ₐ[AlgebraicNumbers3] ℂ) (w : Valuation ℂ ℝ≥0) (hw : ∀ y, w (a y) = v y)
    (D : Derivation AlgebraicNumbers3 ℂ ℂ) (hD : ∀ j, w (D (a (T j))) ≤ 1) (y : F) (hy : v y ≤ 1) : w (D (a y)) ≤ 1 := by
  let _ : Algebra F ℂ := a.toRingHom.toAlgebra
  have hSmulEq : ∀ (x : F) (z : ℂ), x • z = a x * z := fun x z => Algebra.smul_def x z
  have _ : IsScalarTower AlgebraicNumbers3 F ℂ := IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  let D' : Derivation AlgebraicNumbers3 F ℂ := Derivation.mk' (D.toLinearMap ∘ₗ a.toLinearMap) fun x z => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hSmulEq]
    exact D.leibniz (a x) (a z)
  obtain ⟨c, hc, hSpanSum⟩ := hT.span y hy
  have key : D (a y) = ∑ i, a (c i) * D (a (T i)) := by
    have h1 := congrArg D'.liftKaehlerDifferential hSpanSum
    simp only [Derivation.liftKaehlerDifferential_comp_D, map_sum, map_smul, hSmulEq] at h1
    exact h1
  rw [key]
  refine Valuation.map_sum_le w fun i _ => ?_
  rw [map_mul, hw]
  exact mul_le_one' (hc i) (hD i)

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.ComplexTranscendence
