/- Reading edition
Proves that frame determinant relations, vanishing of degenerate frames and linear theta
relations all lie in the kernel ideal of the cone presentation.
-/

module
public import P.AbelianHeights.T.ThetaRelationHolomorphicEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.BoxEstimatesHold
open MvPolynomial Matrix ArithmeticCore.HeightUnderFieldExtension

public theorem ideal_relations_hold : ThetaRelations := by
  intro g M s T R U hM _ hR _
  have hg : 0 < g := by have := hM.1; omega
  have hmem : ∀ P, T.ρ P = 0 → P ∈ T.cone.I := fun P h => by rw [← T.hRhoDef4]; exact h
  let scaledCoeff : FunctionField3 g := (T.c : FunctionField3 g) * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (scaleCoordinate2 g ^ (g + 2))
  let V : EvenChar g M → Fin g → FunctionField3 g :=
    fun e j => algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (derivedThetaFunction {j} M e.1)
  have hD : ∀ E : Fin g → (thetaConeData T R U).E, T.ρ ((thetaConeData T R U).D E) =
      scaledCoeff * (Matrix.of fun i j => V (E i) j).det := by
    intro E
    change T.ρ (T.D (Subtype.val ∘ E)) = _
    rw [T.hD4, scaledGradientDet, map_mul, RingHom.map_det, mul_assoc]
    rfl
  refine ⟨fun E₀ E => hmem _ ?_, fun E₀ i j hij => hmem _ ?_, fun a e e' => hmem _ ?_⟩
  ·
    let A₀ : Matrix (Fin g) (Fin g) (FunctionField3 g) := Matrix.of fun i j => V (E₀ i) j
    let B : Matrix (Fin g) (Fin g) (FunctionField3 g) := Matrix.of fun i j => V (E i) j
    have hUpdateRow : ∀ i j, (Matrix.of fun i' j' => V (Function.update E₀ j (E i) i') j') = A₀.updateRow j (B i) := by
      intro i j
      ext i' j'
      by_cases h : i' = j
      · subst h
        simp [A₀, B]
      · simp [A₀, B, updateRow_apply, Function.update_apply, h]
    have hC : T.ρ.mapMatrix (Matrix.of fun i j => (thetaConeData T R U).D (Function.update E₀ j (E i))) =
        scaledCoeff • Matrix.of fun i j => (A₀.updateRow j (B i)).det := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, hD, hUpdateRow, Matrix.smul_apply, of_apply, smul_eq_mul]
    have hPowSucc : ∀ y : FunctionField3 g, y ^ g = y * y ^ (g - 1) := fun y => by
      rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [map_sub, sub_eq_zero, map_mul, map_pow, map_mul, RingHom.map_det, hC, det_smul, det_updateRow_matrix,
      Fintype.card_fin, hD, hD]
    change (scaledCoeff * A₀.det) ^ g * (scaledCoeff * B.det) = scaledCoeff * A₀.det * (scaledCoeff ^ g * (B.det * A₀.det ^ (g - 1)))
    rw [mul_pow, hPowSucc A₀.det]
    ring
  ·
    rw [hD, Matrix.det_zero_of_row_eq hij, mul_zero]
    ext j'
    simp [Function.update_apply, hij]
  ·
    have hρ : T.ρ (∑ c, (thetaConeData T R U).R a e e' c * X (.inl c)) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g)
        (∑ c, relationCoeffHolomorphic R (T.thetaEquiv a) e e' (T.thetaEquiv c) * thetaGenerator M (T.thetaEquiv c)) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [map_mul, map_mul, rho_relation_coeff, T.hRhoX2]
    rw [hρ]
    convert map_zero (algebraMap (SiegelChartAlgebra g) (FunctionField3 g))
    apply holomorphic_ext
    intro p
    have hτ : sourceSiegel (symmetricMatrixOfCoordinates p.1) := p.2
    have h : ∑ c', aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (thetaRootOfUnity M)
        (thetaConstant M (symmetricMatrixOfCoordinates p.1))) (R (T.thetaEquiv a) e e' c') * thetaConstant M (symmetricMatrixOfCoordinates p.1) c' = 0 :=
      ((hR (T.thetaEquiv a) e e').2 _ hτ).1
    rw [map_sum, map_zero]
    simp only [map_mul]
    rw [Equiv.sum_comp T.thetaEquiv (fun c' => holomorphicAlgebra.value2 p (relationCoeffHolomorphic R (T.thetaEquiv a) e e' c') *
      holomorphicAlgebra.value2 p (thetaGenerator M c'))]
    simp only [value_thetaConstant]
    have hsum : ∑ c', holomorphicAlgebra.value2 p (relationCoeffHolomorphic R (T.thetaEquiv a) e e' c') *
        (p.1 none * thetaConstant M (symmetricMatrixOfCoordinates p.1) c') = p.1 none ^ 4 * ∑ c', aeval (fun o : Option (ThetaCharacteristic g M) =>
          o.elim (thetaRootOfUnity M) (thetaConstant M (symmetricMatrixOfCoordinates p.1))) (R (T.thetaEquiv a) e e' c') *
            thetaConstant M (symmetricMatrixOfCoordinates p.1) c' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c' _ => by rw [value_relation_coeff hR p (T.thetaEquiv a) e e' c']; ring
    rw [hsum, h, mul_zero]

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.BoxEstimatesHold
