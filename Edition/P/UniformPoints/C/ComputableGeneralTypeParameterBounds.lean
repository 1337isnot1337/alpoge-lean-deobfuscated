/- Reading edition
Obtains a computable size parameter for general type subfields embedded in finitely
generated fields and proves monotonicity of defining complexity.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.UniformPoints.B.BoundedFieldRegularSections
import P.UniformPoints.T.TranscendenceDegreeAndComputabilityLemmas
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.UniformBoundReduction
open IntermediateField GT Set MvPolynomial
theorem exists_computable_recursiveStep_bound (le : UniformPoints2.uniformGeneralTypeBound) : ∃ c : ℕ → ℕ, Computable c ∧ (∀ σ, σ ≤ c σ) ∧ ∀ (σ N : ℕ), N ≤ σ → ∀ {k L W : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Field W] [Algebra k L] [Algebra k W]
    (ξ : Fin N → L) (j : W →ₐ[k] L), (∀ w, j w ∈ adjoin k (range ξ)) → GeneralType2 k W → recursiveStep (c σ) k W := by
  obtain ⟨m, cm, hm⟩ := le
  refine ⟨fun n => n + m n, computable_add_self cm, fun _ => Nat.le_add_right _ _, ?_⟩
  intro σ N l k L W _ _ _ _ _ _ _ ξ j h gt
  obtain ⟨n, z, D, a, g, h1, h2, h3, h4, h5⟩ := UniformPoints2.BoundedFieldRepresentations.level2 (hm σ).1 ((hm σ).2 k W UniformBounds2.BoundedFieldRepresentations.interp ((trdeg_le_of_maps_into_adjoin j h).trans (Nat.cast_le.2 l)) gt)
  exact ⟨n, z, D, a, g, h1, h2, h3, h4.trans (Nat.le_add_left _ _), h5⟩
theorem cutOutInWeight_mono {k : Type} [Field k] {N δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : UniformBounds2.GeneralPosition2.CutOutInWeight2 δ X) : UniformBounds2.GeneralPosition2.CutOutInWeight2 δ' X := c.imp fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩
end UniformPoints2.UniformBoundReduction
