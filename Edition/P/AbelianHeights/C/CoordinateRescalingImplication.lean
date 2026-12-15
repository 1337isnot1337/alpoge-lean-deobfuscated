/- Reading edition
Proves one named proposition implies another by rescaling sections through division by a
power of an origin coordinate. The exact meaning depends on predicates not defined in the
excerpt.
-/

module
public import P.AbelianHeights.R.ReductionStepStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct

theorem rescaled_coordinate_implication : formsMatchReduction := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ hMuProp hμ s z hz E j l
  set v := gradedPieceToTorus B F.coord F.origin F.order s
  set p : gradedPiece B F.coord (F.order + 2) :=
    ⟨_, π.polynomial2.scaled_field_div_mem_graded_piece F.genericCoord_ne_zero E j F.origin s.2⟩
  have hvCoe : ((v : ratioAlgebra B F.coord) : K) = (s : K) / F.coord F.origin ^ F.order := rfl
  have key : π.polynomial2.minor π.base • gradedPieceToTorus B F.coord F.origin _ p =
      ∑ i, π.weightedReplacementMinor E j i • 𝒟.baseDeriv i v := by
    apply Subtype.ext
    have hw := hMuProp.2.2.2.2.2.2
    simp only [Algebra.smul_def, PolynomialFrameModel.weightedReplacementMinor, map_mul, mul_assoc]
    push_cast
    simp only [hw]
    rw [← (hF B K _ _ g F.coord π.polynomial2 π.injective).1 π.base E j]
    simp [gradedPieceToTorus, p, hvCoe, mul_div_cancel_left₀ _ (pow_ne_zero _ (F.genericCoord_ne_zero _))]
  rw [hμ.2 E j l (𝒟.derivVector z) ((1 : T) ⊗ₜ[B] p)]
  · simp [baseChangeForm, p, Algebra.algebraMap_eq_smul_one]
  · have hd : ∀ i, (𝒟.derivVector z : Fin g → T ⊗[B] ratioAlgebra B F.coord) i =
        (1 : T) ⊗ₜ[B] 𝒟.baseDeriv i v := fun i => by
      change 𝒟.field i z = _
      rw [hz, ← hMuProp.2.1, 𝒟.field_red, hMuProp.2.1]
    simp only [hd, gradedToChartBase, LinearMap.baseChange_tmul, algebraMap_smul, ← tmul_smul,
      ← tmul_sum, key]

end ArithmeticCore.AbelianHeights2.LogChartPatching
