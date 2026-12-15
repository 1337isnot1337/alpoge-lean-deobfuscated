/- Reading edition
Proves the scaling properties of a smooth chart system, showing how the scaling
automorphism acts on minors and chart fields through a determinant formula for minors.
-/

module
public import P.AbelianHeights.P.PatchMorphismAndScalingStatements

public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open ArithmeticCore.VarietyChartAndMorphismExistence Matrix

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ScaledDerivationSetup R K g}
  {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K]

private theorem algebra_map_minor_eq_volume_mul_det (π : PolynomialFrameModel F B) (E : Fin g → F.Target5) :
    algebraMap R K (F.minor E) = F.volume * (of fun i j => F.coordinates2 (E i) j).det := by
  rw [IsScalarTower.algebraMap_apply R B K, ← π.minorEq, π.polynomial2.rootSpec,
    π.volume_eq, π.coordinatesEq]

theorem systemScalingProperties_holds : MinorAndFieldScaling := by
  intro R K _ _ _ g F B _ _ _ _ π
  refine ⟨fun E => ?_, fun E j f => ?_⟩
  · have h : F.scale.mapMatrix (of fun i j => F.coordinates2 (E i) j) =
        (2 ^ F.dimension3 : K) • of fun i j => F.coordinates2 (E i) j := by
      ext i j
      simp [F.scaleCoordinates2]
    rw [algebra_map_minor_eq_volume_mul_det π, map_mul, RingHom.map_det, F.mapIdentity, h, det_smul,
      Fintype.card_fin, pow_add, pow_mul]
    ring
  · simp_rw [π.polynomial2.field_apply_eq_scaled_det, π.deriv_eq, π.volume_eq, π.coordinatesEq]
    have h : F.scale.mapMatrix ((of fun i j => F.coordinates2 (E i) j).updateRow j
        fun l => F.deriv l f) = of fun i l => (if i = j then 1 else 2 ^ F.dimension3) *
          ((of fun i j => F.coordinates2 (E i) j).updateRow j fun l => F.deriv l (F.scale f)) i l := by
      ext i l
      by_cases hi : i = j <;> simp [updateRow_apply, hi, F.scaleCoordinates2, F.scaleDeriv]
    rw [map_mul, RingHom.map_det, F.mapIdentity, h, det_mul_column]
    cases g with
    | zero => exact j.elim0
    | succ g =>
      rw [Fin.prod_univ_succAbove _ j]
      simp [Fin.succAbove_ne, pow_add, pow_mul]
      ring

end ArithmeticCore.AbelianHeights2.LogChartPatching
