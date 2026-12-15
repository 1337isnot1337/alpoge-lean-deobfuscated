/- Reading edition
Proves nonnegativity, growth-rate linear upper bounds for nonnegative parameters, and
vanishing on constant top and bottom saturated families for the local evaluation defect
functional.
-/

module
public import P.ZeroEstimates.S.ShearMatrixAndLocalFiberInfimum
public import P.ZeroEstimates.F.FrobeniusLiftLatticePreservation
public import P.ZeroEstimates.C.ConstraintOperatorAlgebraicProperties
import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems
import P.Auxiliary.T.TwistedRelativeRankIdentities

@[expose] public section

noncomputable section
open scoped ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace IntegralModelData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓)

theorem local_error_nonneg (𝔟 : SaturatedFamily M) (s : O) (E : ℝ) : 0 ≤ B.frobeniusEvaluationDefect 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem local_error_le_mul_growth_rate (𝔟 : SaturatedFamily M) (s : O) {E : ℝ} (hE : 0 ≤ E) : B.frobeniusEvaluationDefect 𝔟 s E ≤ E * 𝔟.growthRate := by
  set T := B.T
  set I := B.placeImage (𝔟.eval2 (algebraMap O 𝔽 s, 1))
  have hp : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := B.pure2 (𝔟.eval2 (algebraMap O 𝔽 s, 1))
  have hrk : T.growthRate I = 𝔟.growthRate := by rw [hpure.2, SaturatedFamily.dim_eval_eq_growthRate 𝔟 hp]
  have hRelTensorPow : T.rel I (T.scale2 E I) = ENNReal.ofReal (E * 𝔟.growthRate) := by
    have h := EvaluationDefects.rel_add_rel_eq_mul_growth_rate (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I) hE
    rw [bot_sup_eq, T.rel_eq_zero_of_le bot_le, add_zero, hrk] at h
    exact h
  have hbdd : BddBelow (Set.range fun e : ℕ => (T.rel I
      (B.map25 (evalRow (s, 1) e) (B.placeImage (𝔟.b e)) ⊔ T.scale2 E I)).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 0).trans ?_
  have hle : T.rel I (B.map25 (evalRow (s, 1) 0) (B.placeImage (𝔟.b 0)) ⊔ T.scale2 E I) ≤ T.rel I (T.scale2 E I) :=
    MeasuredSystem2.rel_anti_right _ _ le_sup_right
  have hnn : 0 ≤ E * 𝔟.growthRate := mul_nonneg hE (by rw [← hrk]; exact ENNReal.toReal_nonneg)
  calc _ ≤ (T.rel I (T.scale2 E I)).toReal := ENNReal.toReal_mono (by rw [hRelTensorPow]; exact ENNReal.ofReal_ne_top) hle
    _ = E * 𝔟.growthRate := by rw [hRelTensorPow, ENNReal.toReal_ofReal hnn]

theorem evaluationDefect_const_top (s : O) (E : ℝ) : B.frobeniusEvaluationDefect (SaturatedFamily.const (⊤ : M.Sub Unit)) s E = 0 := by
  classical
  refine le_antisymm ?_ (B.local_error_nonneg _ s E)
  have hbdd : BddBelow (Set.range fun e : ℕ =>
      (B.T.rel (B.placeImage ((SaturatedFamily.const (⊤ : M.Sub Unit)).eval2 (algebraMap O 𝔽 s, 1)))
        (B.map25 (evalRow (s, 1) e) (B.placeImage ((SaturatedFamily.const (⊤ : M.Sub Unit)).b e)) ⊔
          B.T.scale2 E (B.placeImage ((SaturatedFamily.const (⊤ : M.Sub Unit)).eval2 (algebraMap O 𝔽 s, 1))))).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 1).trans (le_of_eq ?_)
  rw [SaturatedFamily.eval_const2, SaturatedFamily.const_top_apply]
  set t : Matrix Unit (Fin 1) O := evalRow (s, 1) 1 with ht
  set r : Matrix (Fin 1) Unit O := Matrix.of fun _ _ => 1 with hr
  have hMulEqOne : t * r = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [ht, hr, evalRow]
  have hmono : ∀ {X Y : B.T.Sub (Fin 1)}, X ≤ Y → B.map25 t X ≤ B.map25 t Y := fun h =>
    (B.iso Unit).monotone (SubmoduleModel.Sub.map_mono2 _ ((B.iso (Fin 1)).symm.monotone h))
  have hr' : B.map25 r (B.placeImage (⊤ : M.Sub Unit)) ≤ B.placeImage (⊤ : M.Sub (Fin 1)) :=
    le_trans (B.map_frobenius_lift2 r ⊤) (B.placeImage.monotone le_top)
  have hle : B.placeImage (⊤ : M.Sub Unit) ≤ B.map25 t (B.placeImage (⊤ : M.Sub (Fin 1))) := by
    calc B.placeImage (⊤ : M.Sub Unit) = B.map25 (t * r) (B.placeImage (⊤ : M.Sub Unit)) := by rw [hMulEqOne, B.constraint_op_one]
      _ = B.map25 t (B.map25 r (B.placeImage (⊤ : M.Sub Unit))) := (B.constraint_op_comp t r _).symm
      _ ≤ B.map25 t (B.placeImage (⊤ : M.Sub (Fin 1))) := hmono hr'
  rw [B.T.rel_eq_zero_of_le (le_sup_of_le_left hle)]
  simp

theorem evaluationDefect_const_bot (s : O) (E : ℝ) : B.frobeniusEvaluationDefect (SaturatedFamily.const (⊥ : M.Sub Unit)) s E = 0 := by
  unfold frobeniusEvaluationDefect
  simp only [SaturatedFamily.eval_const2, B.lift_bot]
  simp [B.T.rel_eq_zero_of_le bot_le]

end IntegralModelData
end ZeroEstimates.Field
