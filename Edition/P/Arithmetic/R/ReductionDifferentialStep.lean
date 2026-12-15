/- Reading edition
Establishes a differential reduction step using shift derivations, rational phase
finiteness and progression hypotheses on a filtered family of derivation data.
-/

import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical NNReal

theorem derivation_reduction_compatibility : ReductionCompatibilityOfInputs := by
  intro cl hCompat hReduce la hLift L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a i hd hf ha hz
  have le := hM.exists_dualising_nodal_derivation2 i a (fun c => by rw [ha c, hM.ext]; exact hd c) hz
  choose s s1 s2 using hM.evaluate3 i
  have key : ∀ h, M.v i h ≤ 1 → M.red i (a (s (M.red i h))) = M.red i (a h) := fun h hh => by
    rw [hM.toIsReductionModel.red_eq_red_iff ((le _).trans (s1 _)) ((le _).trans hh), ← map_sub]
    exact (le _).trans_lt ((hM.toIsReductionModel.red_eq_red_iff (s1 _) hh).1 (s2 _))
  have hLeBound := fun y => (le _).trans (s1 y)
  have mul : ∀ y y', M.red i (a (s (y * y'))) = y * M.red i (a (s y')) + y' * M.red i (a (s y)) := fun y y' => by
    have := key _ (hM.toIsReductionModel.val_mul_le_one2 (s1 y) (s1 y'))
    rwa [hM.addLe i _ _ (s1 y) (s1 y'), a.leibniz, smul_eq_mul, smul_eq_mul, hM.mulLe i _ _
      (hM.toIsReductionModel.val_mul_le_one2 (s1 y) (hLeBound y')) (hM.toIsReductionModel.val_mul_le_one2 (s1 y') (hLeBound y)), hM.addLe i _ _ (s1 y) (hLeBound y'),
      hM.addLe i _ _ (s1 y') (hLeBound y), s2, s2] at this
  have hRedConst : ∀ l : L, M.red i (a (s (algebraMap L _ l))) = 0 := fun l => by
    have h : M.v i (a (algebraMap Ω F (algebraMap L Ω l))) < 1 := by rw [ha, hM.ext]; exact hf l
    rw [← hM.chartRegular, key _ (by rw [hM.ext]; exact b.valuation_algebra_map_le_one12 l), (hM.regularMem i _ h.le).2 h]
  let δ : Derivation L (S.K i) (S.K i) := Derivation.mk'
    { toFun := fun y => M.red i (a (s y))
      map_add' := fun y y' => by
        have := key _ ((M.v i).map_add_le (s1 y) (s1 y'))
        rwa [hM.mulLe i _ _ (s1 y) (s1 y'), map_add, hM.mulLe i _ _ (hLeBound y) (hLeBound y'), s2, s2] at this
      map_smul' := fun l y => by simp [Algebra.smul_def, mul, hRedConst] } mul
  have one : ∀ h, M.v i h ≤ 1 → M.red i (a h) = reducedVectorCoeff M a i * (S.X i).D (M.red i h) := fun h hh => by
    have := congrArg (fun D : Derivation L (S.K i) (S.K i) => D (M.red i h))
      (cl.valInv L _ (S.X i).D δ _ (S.X i).hD)
    rw [← key h hh, reducedVectorCoeff, ← key _ (hM.frame i).1, (hM.frame i).2]
    exact this
  refine ⟨one, fun n q hq => ?_⟩
  have z0 := (hCompat.vertex L Ω F t ht X b S M hM.pre i).2.2
  have h1 : M.v i (X.D (a (M.z i)) / X.D (M.z i)) ≤ 1 := by
    rw [div_eq_inv_mul]
    exact (hM.exists_dualising_nodal_derivation2 i (scaledDerivation2 X (X.D (M.z i))⁻¹) (by simp) (by simp [z0]) _).trans hz
  have h2 := (hReduce L Ω F t ht hg X b S M hM).1 i _ hz
  rw [GaussianRayAgreement.reduceQuotientByDerivPow, zpow_one] at h2
  obtain ⟨h3, h4⟩ := valuation_le_one_and_reduction_smul hM (reduces_to_intCast n) (hM.toIsReductionModel.val_mul_le_one2 h1 hq)
  rw [Algebra.smul_def, map_intCast, ← mul_assoc] at h3 h4
  rw [GaussianRayAgreement.differentialNorm, GaussianRayAgreement.reduceQuotientByDerivPow, (((la Ω F X).2.2.2 d a ha).2 n _ q z0)]
  refine ⟨(M.v i).map_add_le ((le _).trans hq) h3, ?_⟩
  rw [hM.mulLe i _ _ ((le _).trans hq) h3, h4, hM.addLe i _ _ h1 hq, h2, one _ hq]
  simp [reducedLieAction, weightedLieDerivative, (S.X i).hD, GaussianRayAgreement.reduceQuotientByDerivPow, reducedVectorCoeff, Algebra.smul_def, mul_assoc]

end ArithmeticCore.ValuedFunctionFields.Conjugation
