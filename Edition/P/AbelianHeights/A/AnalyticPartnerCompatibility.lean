/- Reading edition
Proves the analytic partner compatibility property by differentiating theta constants
along coordinate directions and expanding symmetrized products through a determinant
row-update identity.
-/

module
public import P.AbelianHeights.T.ThetaRelationHolomorphicEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.BoxEstimatesHold
open MvPolynomial Matrix ArithmeticCore.HeightUnderFieldExtension Complex

private theorem value_theta_coordinate_deriv {g M : ℕ} (p : siegelChartOpen g) (c : ThetaCharacteristic g M) (t : ExtendedSymmetricIndex g) :
    holomorphicAlgebra.value2 p (holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (thetaGenerator M c)) =
      t.elim (thetaConstant M (symmetricMatrixOfCoordinates p.1) c) fun q =>
        p.1 none * (2 * Real.pi * I) * weightedThetaSeries2 {q.1.1, q.1.2} M (symmetricMatrixOfCoordinates p.1) 0 c := by
  rw [thetaGenerator, Derivation.leibniz, deriv_scaleCoordinate]
  cases t with
  | none =>
    rw [scaleDeriv_derivedTheta_eq_zero, smul_zero, zero_add, if_pos rfl, smul_eq_mul, mul_one]
    show weightedThetaSeries2 0 M (symmetricMatrixOfCoordinates p.1) 0 c = thetaConstant M (symmetricMatrixOfCoordinates p.1) c
    rw [thetaConstant, theta_eq_weightedTheta_zero]
  | some q =>
    rw [periodDeriv_derivedTheta_eq_heat, if_neg (Option.some_ne_none q), smul_zero, add_zero, smul_eq_mul,
      map_mul, map_smul]
    show p.1 none * ((2 * Real.pi * I) * weightedThetaSeries2 (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (symmetricMatrixOfCoordinates p.1) 0 c) =
      p.1 none * (2 * Real.pi * I) * weightedThetaSeries2 (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (symmetricMatrixOfCoordinates p.1) 0 c
    ring

private theorem det_mul_symmetric_product_expand {g : ℕ} (N : Matrix (Fin g) (Fin g) ℂ) (w w' : Fin g → ℂ) (j k : Fin g) :
    N.det * (w j * w' k + w k * w' j) = ∑ i, (N.updateRow i w).det * (N i j * w' k + N i k * w' j) := by
  have h₁ := det_mul_eq_sum_updateRow N w j
  have h₂ := det_mul_eq_sum_updateRow N w k
  calc N.det * (w j * w' k + w k * w' j) = (N.det * w j) * w' k + (N.det * w k) * w' j := by ring
    _ = (∑ i, (N.updateRow i w).det * N i j) * w' k + (∑ i, (N.updateRow i w).det * N i k) * w' j := by
      rw [h₁, h₂]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring

public theorem analytic_partner_compatibility_holds : AnalyticPartnerCompatibility := by
  intro g M s T R U _ _ hR _ t
  obtain ⟨delta, hDeltaSpec⟩ : ∃ delta : ThetaCharacteristic g M → SiegelChartAlgebra g,
      ∀ c, delta c = holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (thetaGenerator M c) := ⟨_, fun _ => rfl⟩
  have hu : ∀ c, coordinateDerivation2 g t (T.ρ (X (.inl c))) =
      algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (delta (T.thetaEquiv c)) := fun c => by
    rw [T.hRhoX2, hDeltaSpec]
    exact ArithmeticCore.HeightUnderFieldExtension.Derivation.extend_to_fraction_field_algebra_map _ _
  obtain ⟨PB, hPBSpec⟩ : ∃ PB : ThetaCharacteristic g M → (thetaConeData T R U).E → (thetaConeData T R U).E → SiegelChartAlgebra g,
      ∀ a e e', PB a e e' = ∑ c, relationCoeffHolomorphic R a e e' c * delta c := ⟨_, fun _ _ _ => rfl⟩
  have hP : ∀ (a : T.cone.θ) (e e' : (thetaConeData T R U).E), (thetaConeData T R U).relationPairing (fun l => T.ρ (X l)) a
      (fun l => coordinateDerivation2 g t (T.ρ (X l))) e e' =
        algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (PB (T.thetaEquiv a) e e') := by
    intro a e e'
    rw [hPBSpec, map_sum, ← Equiv.sum_comp T.thetaEquiv]
    unfold ConePolynomialData.relationPairing
    exact Finset.sum_congr rfl fun c _ => by
      rw [← rho_eq_aeval, rho_relation_coeff T U a e e' c]
      dsimp only
      rw [hu, map_mul]
  have hPairEstimate4 : ∀ (p : siegelChartOpen g) (a : ThetaCharacteristic g M) (e e' : (thetaConeData T R U).E),
      holomorphicAlgebra.value2 p (PB a e e') = t.elim 0 fun q => p.1 none ^ 4 * (2 * Real.pi * I) *
        (2 ^ g * thetaConstant M (symmetricMatrixOfCoordinates p.1) a ^ 2 *
          (thetaGradient2 (symmetricMatrixOfCoordinates p.1) e q.1.1 * thetaGradient2 (symmetricMatrixOfCoordinates p.1) e' q.1.2 +
            thetaGradient2 (symmetricMatrixOfCoordinates p.1) e q.1.2 * thetaGradient2 (symmetricMatrixOfCoordinates p.1) e' q.1.1)) := by
    intro p a e e'
    have hτ : sourceSiegel (symmetricMatrixOfCoordinates p.1) := p.2
    have hRel := (hR a e e').2 _ hτ
    have h₁ : ∑ c, aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (thetaRootOfUnity M)
        (thetaConstant M (symmetricMatrixOfCoordinates p.1))) (R a e e' c) * thetaConstant M (symmetricMatrixOfCoordinates p.1) c = 0 := hRel.1
    have h₂ : ∀ j k, 2 ^ g * thetaConstant M (symmetricMatrixOfCoordinates p.1) a ^ 2 *
        (thetaGradient2 (symmetricMatrixOfCoordinates p.1) e j * thetaGradient2 (symmetricMatrixOfCoordinates p.1) e' k +
          thetaGradient2 (symmetricMatrixOfCoordinates p.1) e k * thetaGradient2 (symmetricMatrixOfCoordinates p.1) e' j) =
        ∑ c, aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (thetaRootOfUnity M)
          (thetaConstant M (symmetricMatrixOfCoordinates p.1))) (R a e e' c) * weightedThetaSeries2 {j, k} M (symmetricMatrixOfCoordinates p.1) 0 c := hRel.2
    rw [hPBSpec, map_sum]
    have hEvalEq : ∀ c, holomorphicAlgebra.value2 p (relationCoeffHolomorphic R a e e' c * delta c) = p.1 none ^ 3 *
        (aeval (fun o : Option (ThetaCharacteristic g M) => o.elim (thetaRootOfUnity M) (thetaConstant M (symmetricMatrixOfCoordinates p.1)))
          (R a e e' c) * holomorphicAlgebra.value2 p (delta c)) := fun c => by
      rw [map_mul, value_relation_coeff hR p a e e' c, mul_assoc]
    simp only [hEvalEq]
    simp only [hDeltaSpec, value_theta_coordinate_deriv, ← Finset.mul_sum]
    cases t with
    | none =>
      simp only [Option.elim_none, Option.elim_some]
      rw [h₁, mul_zero]
    | some q =>
      simp only [Option.elim_none, Option.elim_some]
      rw [h₂ q.1.1 q.1.2]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
  intro a e e'
  refine ⟨?_, fun b => ?_, fun E₀ => ?_⟩
  ·
    rw [hP, hP]
    congr 1
    apply holomorphic_ext
    intro p
    rw [hPairEstimate4, hPairEstimate4]
    cases t with
    | none => rfl
    | some q => simp only [Option.elim_none, Option.elim_some]; ring
  ·
    have hB : thetaGenerator M (T.thetaEquiv b) ^ 2 * PB (T.thetaEquiv a) e e' = thetaGenerator M (T.thetaEquiv a) ^ 2 * PB (T.thetaEquiv b) e e' := by
      apply holomorphic_ext
      intro p
      simp only [map_mul, map_pow, value_thetaConstant]
      rw [hPairEstimate4, hPairEstimate4]
      cases t with
      | none => simp
      | some q => simp only [Option.elim_none, Option.elim_some]; ring
    have h := congrArg (algebraMap (SiegelChartAlgebra g) (FunctionField3 g)) hB
    simp only [map_mul, map_pow] at h
    rw [hP, hP]
    show T.ρ (X (.inl b)) ^ 2 * _ = T.ρ (X (.inl a)) ^ 2 * _
    rw [T.hRhoX2, T.hRhoX2]
    exact h
  ·
    let periodMat : siegelChartOpen g → Matrix (Fin g) (Fin g) ℂ := fun p =>
      Matrix.of fun i j => thetaGradient2 (symmetricMatrixOfCoordinates p.1) (E₀ i) j
    have hUpdate : ∀ (p : siegelChartOpen g) j, gradientThetaDet M (symmetricMatrixOfCoordinates p.1) (Subtype.val ∘ Function.update E₀ j e) =
        ((periodMat p).updateRow j fun k => thetaGradient2 (symmetricMatrixOfCoordinates p.1) e k).det := by
      intro p j
      unfold gradientThetaDet
      congr 1
      ext i k
      simp only [of_apply, updateRow_apply, Function.comp_apply]
      split_ifs with h
      · subst h
        show weightedThetaSeries2 {k} M (symmetricMatrixOfCoordinates p.1) 0 (Function.update E₀ i e i).1 =
          weightedThetaSeries2 {k} M (symmetricMatrixOfCoordinates p.1) 0 e.1
        simp
      · show weightedThetaSeries2 {k} M (symmetricMatrixOfCoordinates p.1) 0 (Function.update E₀ j e i).1 =
          weightedThetaSeries2 {k} M (symmetricMatrixOfCoordinates p.1) 0 (E₀ i).1
        simp [h]
    have hB : scaledGradientDet M (Subtype.val ∘ E₀) * PB (T.thetaEquiv a) e e' =
        ∑ j, scaledGradientDet M (Subtype.val ∘ Function.update E₀ j e) * PB (T.thetaEquiv a) (E₀ j) e' := by
      apply holomorphic_ext
      intro p
      rw [map_mul, map_sum]
      simp only [map_mul, value_frame_det, hUpdate, hPairEstimate4]
      have hA : gradientThetaDet M (symmetricMatrixOfCoordinates p.1) (Subtype.val ∘ E₀) = (periodMat p).det := rfl
      rw [hA]
      cases t with
      | none => simp
      | some q =>
        simp only [Option.elim_none, Option.elim_some]
        have hc := det_mul_symmetric_product_expand (periodMat p) (fun k => thetaGradient2 (symmetricMatrixOfCoordinates p.1) e k)
          (fun k => thetaGradient2 (symmetricMatrixOfCoordinates p.1) e' k) q.1.1 q.1.2
        calc p.1 none ^ (g + 2) * (periodMat p).det * (p.1 none ^ 4 * (2 * Real.pi * I) *
              (2 ^ g * thetaConstant M (symmetricMatrixOfCoordinates p.1) (T.thetaEquiv a) ^ 2 *
                (thetaGradient2 (symmetricMatrixOfCoordinates p.1) e q.1.1 * thetaGradient2 (symmetricMatrixOfCoordinates p.1) e' q.1.2 +
                  thetaGradient2 (symmetricMatrixOfCoordinates p.1) e q.1.2 * thetaGradient2 (symmetricMatrixOfCoordinates p.1) e' q.1.1)))
            = (p.1 none ^ (g + 2) * (p.1 none ^ 4 * (2 * Real.pi * I) *
                (2 ^ g * thetaConstant M (symmetricMatrixOfCoordinates p.1) (T.thetaEquiv a) ^ 2))) *
              ((periodMat p).det * (thetaGradient2 (symmetricMatrixOfCoordinates p.1) e q.1.1 * thetaGradient2 (symmetricMatrixOfCoordinates p.1) e' q.1.2 +
                thetaGradient2 (symmetricMatrixOfCoordinates p.1) e q.1.2 * thetaGradient2 (symmetricMatrixOfCoordinates p.1) e' q.1.1)) := by ring
          _ = _ := by
            rw [hc, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by simp only [periodMat, of_apply]; ring
    have h := congrArg (fun z => (T.c : FunctionField3 g) * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) z) hB
    simp only [map_mul, map_sum, Finset.mul_sum] at h
    have hD : ∀ E : Fin g → (thetaConeData T R U).E, aeval (fun l => T.ρ (X l)) ((thetaConeData T R U).D E) =
        T.c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (scaledGradientDet M (Subtype.val ∘ E)) := fun E => by
      rw [← rho_eq_aeval]
      exact T.hD4 _
    simp only [ConePolynomialData.coordinate8, hD, hP]
    rw [mul_assoc, h]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.BoxEstimatesHold
