/- Reading edition
Derives a consequence of the prime power combination bounds using the assumed incidence,
movement and composition laws, then supplies it under additional hypotheses.
-/

import P.Arithmetic.D.DegreeTransferReductionStatementsPart2
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.C.ConeGenerationAndReduction

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.DegreeCompatible.isWindowWeight.RenamingCombinationConsequences
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible

theorem of_combination_bounds_and_renaming (hV : wittCoordinateLaws) (hZAux9 : PrimePowerCombinationBounds) : RenamingCombinationConsequences := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hLift9, -, -, -, incidentLineFiber, hMove, -, -, -, -, -, -, -,
      hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π p α j ξ hz hDataZ hp
  have hZero : 0 ≤ z α := S.sqLe _ hz
  obtain ⟨g, hg⟩ := hLift9 (Z α) (z α) π hDataZ hZero
  obtain ⟨fL, lL, hDepL, hL⟩ := S.hSizesSpec (z α) hz j
  obtain ⟨y, hFixE, hApprox, ny, ly⟩ := FiltrationApproximation.exists_finite_approx_smul d (fL.modularAction g) ξ
  refine ⟨y, hFixE, ly _ (FiltrationApproximation.isIntegerStep_modularAction lL g), ?_, ?_⟩
  · rw [d.D_modularAction g fL] at hApprox
    exact hApprox.trans (mul_le_mul_of_nonneg_left hDepL ξ.coe_nonneg)
  intro P hP E hE
  have hZNonneg2 := S.scheme_tensor_admissible P hP
  obtain ⟨hCastNonneg2, hENonneg, hLocalBound14⟩ := hL P hP
  have loc : Loc (PrimeCoordinates.centeredCoord (z α) 0) := ⟨_, PrimeCoordinates.centeredCoord_dependsOn_singleton (z α) 0⟩
  have h1 := hMove _ _ _ _ hENonneg (fun _ => loc) g
  have hoff : IsAdapted (renameFamily2 g fun _ : Unit => PrimeCoordinates.centeredCoord (z α) 0) (fun _ : Unit => Z α) π := by
    unfold IsAdapted renameFamily2
    simpa using hg
  have hFirst := incidentLineFiber _ _ _ _ _ _ h1 hoff
  have h2 := hComp _ _ _ _ hE (TaggedLimits.only α)
  have controlled_approx_of_same_point := hZAux9 S (fun _ : Unit => Z α) P (fun u => rename2 g (hCastNonneg2 u)) (E ∘ TaggedLimits.only α)
      (S.piImage + π) p
    (Pi.single ((), j) 1) hP hFirst h2 (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul] at controlled_approx_of_same_point
  have coordinate_eq_one_of_equiv : g • S.ζ P hCastNonneg2 (Pi.single ((), j) 1) =
      S.ζ P (fun u => rename2 g (hCastNonneg2 u)) (Pi.single ((), j) 1) :=
    hZNonneg2.hEquivariant hCastNonneg2 _ g hENonneg.1
  have xs2 : S.ζ P E (Pi.single (α, j) 1) = S.ζ P (E ∘ TaggedLimits.only α) (Pi.single ((), j) 1) :=
    TaggedLimits.zeta_single hZNonneg2 hE.1 (α, j) 1
  have scaleChain : S.ζ P E (Pi.single (α, j) ξ) = ξ • S.ζ P E (Pi.single (α, j) 1) := by
    rw [← hZNonneg2.smul E ξ _ hE.1]
    congr 1
    funext x
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have red : A.restrictValue P (ξ • A.toEquivariantModel.modularAction g (S.lift (z α) j)) =
      ξ • (A.res P).modularAction g (A.restrictValue P (S.lift (z α) j)) := by
    rw [ArithmeticModel.reduce_smul, ArithmeticModel.reduce_action]
  have t1 : dist (A.restrictValue P y) (A.restrictValue P (ξ • A.toEquivariantModel.modularAction g (S.lift (z α) j))) ≤ 2 :=
    ((ArithmeticModel.lipschitz_reduce P).dist_le_mul _ _).trans (by simpa using ny)
  have iso : dist ((A.res P).modularAction g (A.restrictValue P (S.lift (z α) j)))
      (g • S.ζ P hCastNonneg2 (Pi.single ((), j) 1)) ≤ S.eL := by
    rw [EquivariantModel.smul_eq_actOn, ((A.res P).isometry_actOn g).dist_eq]
    exact hLocalBound14
  have t2 : dist ((A.res P).modularAction g (A.restrictValue P (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) 1)) ≤
      S.eL + S.conditionalEntropy_le_error_bound (S.piImage + π + p) := by
    rw [xs2]
    calc _ ≤ dist ((A.res P).modularAction g (A.restrictValue P (S.lift (z α) j)))
          (g • S.ζ P hCastNonneg2 (Pi.single ((), j) 1)) +
          dist (g • S.ζ P hCastNonneg2 (Pi.single ((), j) 1))
              (S.ζ P (E ∘ TaggedLimits.only α) (Pi.single ((), j) 1)) :=
          dist_triangle _ _ _
      _ ≤ S.eL + S.conditionalEntropy_le_error_bound (S.piImage + π + p) := by
          exact add_le_add iso (by rw [coordinate_eq_one_of_equiv]; exact controlled_approx_of_same_point)
  calc dist (A.restrictValue P y) (S.ζ P E (Pi.single (α, j) ξ))
      ≤ dist (A.restrictValue P y) (A.restrictValue P (ξ • A.toEquivariantModel.modularAction g (S.lift (z α) j))) +
        dist (A.restrictValue P (ξ • A.toEquivariantModel.modularAction g (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) ξ)) :=
        dist_triangle _ _ _
    _ ≤ 2 + ξ * (S.eL + S.conditionalEntropy_le_error_bound (S.piImage + π + p)) := by
        refine add_le_add t1 ?_
        rw [red, scaleChain, MetricCone.dist_smul_smul]
        exact mul_le_mul_of_nonneg_left t2 ξ.coe_nonneg
    _ = ξ * (S.eL + S.conditionalEntropy_le_error_bound (S.piImage + π + p)) + 2 := by ring

theorem renaming_consequence_of_bounds : SingleWeightTransferReduction := fun hV _ hZAux9 _ => of_combination_bounds_and_renaming hV hZAux9

end ArithmeticCore.E.DegreeCompatible.isWindowWeight.RenamingCombinationConsequences
