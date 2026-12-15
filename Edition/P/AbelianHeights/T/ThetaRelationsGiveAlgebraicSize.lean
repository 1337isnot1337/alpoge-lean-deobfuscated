/- Reading edition
Converts bounded polynomial relations among theta constants on the Siegel space into
algebraic size bounds for the corresponding modular functions over frame theta
coordinates.
-/

module
public import P.AbelianHeights.T.ThetaGeneratorsAndWeights

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence Fintype
open scoped Nat

variable {g M s : ℕ}

private theorem map_aeval_eq_aeval_comp2 {σ A B F : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] [FunLike F A B]
    [RingHomClass F A B]
    (e : F) (v : σ → A) (P : MvPolynomial σ ℤ) : e (aeval v P) = aeval (fun i => e (v i)) P := by
  rw [← RingHom.coe_coe e, map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

private theorem bounded_rename44 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 b P) : Bounded2 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem fractionMap_generator_eq (o : Option (ThetaCharacteristic g M ⊕ Frame g M ⊕ (Fin g → ThetaCharacteristic g M))) :
    baseFractionToFiberField g (thetaGenerator2 g M o) = thetaGeneratorMap g M (.inl o) :=
  IsFractionRing.lift_algebraMap _ _

private theorem alg_of_size_of_relation {k : ℕ} {u : Matrix (Fin g) (Fin g) ℂ → ℂ} (h : ThetaRelationBound s M k u)
    (f : Frame g M) {F : SiegelChartAlgebra g} (hF : ∀ x : siegelChartOpen g, F.1 x = x.1 none ^ k * u (symmetricMatrixOfCoordinates x.1)) :
    AlgOfSize2 s (fun i => baseFractionToFiberField g (thetaFraction M (f i))) (baseToFiberField g F) := by
  obtain ⟨P, hP0, hPb, hP⟩ := h f
  refine ⟨P, hP0, hPb, ?_⟩
  have hWitness : (fun o : Option (Option (SymmetricIndex g)) =>
      o.elim (baseToFiberField g F) fun i => baseFractionToFiberField g (thetaFraction M (f i))) =
      fun o => baseToFiberField g (o.elim F fun i => thetaGenerator M (f i)) := by
    funext o
    cases o with
    | none => rfl
    | some i => exact IsFractionRing.lift_algebraMap _ _
  rw [hWitness, ← map_aeval_eq_aeval_comp2 (baseToFiberField g)]
  convert map_zero (baseToFiberField g)
  refine Subtype.ext (funext fun x => ?_)
  change ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x (aeval _ P) = 0
  rw [map_aeval_eq_aeval_comp2]
  convert hP (x.1 none, symmetricMatrixOfCoordinates x.1) x.2 using 2
  congr 1
  funext o
  cases o with
  | none => exact hF x
  | some i => exact scaledThetaConstant_apply M (f i) x

theorem alg_of_size_generator (hR : allThetaRelationsBounded g M s) (f : Frame g M)
    (o : ThetaCharacteristic g M ⊕ Frame g M ⊕ (Fin g → ThetaCharacteristic g M)) :
    AlgOfSize2 s (fun i => baseFractionToFiberField g (thetaFraction M (f i))) (thetaGeneratorMap g M (.inl (some o))) := by
  obtain ⟨h1, h2, h3, -⟩ := hR
  rcases o with a | f' | E
  · exact alg_of_size_of_relation (h1 a) f fun x => (scaledThetaConstant_apply M a x).trans (by rw [pow_one])
  · exact alg_of_size_of_relation (h2 f') f (frameJacobianForm_apply M f')
  · exact alg_of_size_of_relation (h3 E) f (scaledGradientDet_apply M E)

private def indexEmbedding (g : ℕ) :
    Option (SymmetricIndex g) ⊕ Fin (g + 2) → Option (Option (SymmetricIndex g) ⊕ Fin (g + 1)) :=
  Sum.elim (fun i => some (.inl i)) (Fin.snoc (α := fun _ => Option (Option (SymmetricIndex g) ⊕ Fin (g + 1)))
    (fun j => some (.inr j)) none)

private theorem reindexVars_injective : Function.Injective (indexEmbedding g) := by
  rintro (i | j) (i' | j') h
  · simpa [indexEmbedding] using h
  · induction j' using Fin.lastCases <;> simp [indexEmbedding] at h
  · induction j using Fin.lastCases <;> simp [indexEmbedding] at h
  · induction j using Fin.lastCases <;> induction j' using Fin.lastCases <;> simp_all [indexEmbedding]

theorem alg_of_size_theta_constant (hR : allThetaRelationsBounded g M s) (f : Frame g M) (c : Fin (g + 1) → ThetaCharacteristic g M)
    (a : ThetaCharacteristic g M) :
    AlgOfSize2 s (Sum.elim (fun i => baseFractionToFiberField g (thetaFraction M (f i))) fun j => fiberTheta M (c j))
      (fiberTheta M a) := by
  set c' : Fin (g + 2) → ThetaCharacteristic g M := Fin.snoc (α := fun _ => ThetaCharacteristic g M) c a with hc'
  obtain ⟨P, hP0, hPb, hP⟩ := hR.2.2.2 f c'
  refine ⟨rename (indexEmbedding g) P, fun h => hP0 (rename_injective _ reindexVars_injective (by rw [h, map_zero])),
    bounded_rename44 reindexVars_injective hPb, ?_⟩
  let W : Option (SymmetricIndex g) ⊕ Fin (g + 2) → ExtendedChartAlgebra g :=
    Sum.elim (fun i => basePullback g (thetaGenerator M (f i))) fun j => scaledThetaGenerator M (c' j)
  have hWitness : (fun o : Option (Option (SymmetricIndex g) ⊕ Fin (g + 1)) => o.elim (fiberTheta M a)
      (Sum.elim (fun i => baseFractionToFiberField g (thetaFraction M (f i))) fun j => fiberTheta M (c j))) ∘
      indexEmbedding g = fun i => algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (W i) := by
    funext i
    rcases i with i | j
    · exact IsFractionRing.lift_algebraMap _ _
    · induction j using Fin.lastCases with
      | last => simp [indexEmbedding, W, hc', fiberTheta]
      | cast j => simp [indexEmbedding, W, hc', fiberTheta]
  rw [aeval_rename, hWitness, ← map_aeval_eq_aeval_comp2 (algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g))]
  convert map_zero (algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g))
  refine Subtype.ext (funext fun x => ?_)
  change ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x (aeval W P) = 0
  rw [map_aeval_eq_aeval_comp2]
  convert hP ((x.1 (.inl none), x.1 (.inr none)), symmetricMatrixOfCoordinates (fun t => x.1 (.inl t)), fun j => x.1 (.inr (some j)))
    x.2 using 2
  congr 1
  funext i
  rcases i with i | j
  · exact scaledThetaConstant_apply M (f i) ⟨fun t => x.1 (.inl t), x.2⟩
  · change x.1 (.inr none) * weightedThetaSeries2 0 M _ _ (c' j) = _
    simp only [Sum.elim_inr, theta_eq_weightedTheta_zero, one_smul]

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
