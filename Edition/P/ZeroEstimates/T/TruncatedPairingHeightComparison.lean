/- Reading edition
Proves finiteness of the step range for integer-step filtrations and bounds the
valuation-weighted excess of a truncated local pairing over its first-moment and
discrepancy terms by a lifted height quantity.
-/

module
public import P.ZeroEstimates.S.ShearMatrixAndLocalFiberInfimum
public import P.Auxiliary.S.SaturatedFiltrationInvariants
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices
import P.ZeroEstimates.S.ShiftStableEvaluationRelativeBound
import P.ZeroEstimates.E.EvaluationRowTruncationBound
import P.ZeroEstimates.C.ConstraintOperatorAlgebraicProperties
import P.ZeroEstimates.F.FrobeniusLiftLatticePreservation
import P.Auxiliary.S.SymmetricPowerMatricesAndFrobeniusShifts
import P.Auxiliary.S.SaturatedFamilyJetsAndTransformations
import P.Auxiliary.S.SaturatedFamilyGrowthAndDegreePart2
import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems
import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems
import P.Auxiliary.S.ShiftCalculusOnClosedSubobjects
import P.Auxiliary.T.TwistedRelativeRankIdentities
import P.Auxiliary.O.OffsetEvaluationSlopeEstimates

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels Polynomial

namespace IntegralModelData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓)

theorem finite_range_step_of_integerStep {K : Type} [Field K] {M : FiniteRankModel.{0} K} {z : M.F} {R : ℕ} (hz : IsIntegerStep z R) :
    (Set.range z.step).Finite := by
  classical
  refine ((Finset.Icc (-(R : ℤ)) (R + 1)).image fun i : ℤ => z.step (i : ℝ)).finite_toSet.subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
  rw [hz.1 a]
  by_cases h1 : ⌈a⌉ ≤ -(R : ℤ)
  · refine ⟨-(R : ℤ), ⟨le_rfl, by omega⟩, ?_⟩
    have hle : ((⌈a⌉ : ℤ) : ℝ) ≤ ((-(R : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
    have e1 : z.step (((-(R : ℤ)) : ℤ) : ℝ) = ⊤ := by simpa using hz.2.1
    rw [e1]
    exact (top_le_iff.1 (e1 ▸ z.anti hle)).symm
  by_cases h2 : (R : ℤ) + 1 ≤ ⌈a⌉
  · refine ⟨(R : ℤ) + 1, ⟨by omega, le_rfl⟩, ?_⟩
    have hle : (((R : ℤ) + 1 : ℤ) : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h2
    have e1 : z.step ((((R : ℤ) + 1 : ℤ)) : ℝ) = ⊥ := by simpa using hz.2.2
    rw [e1]
    exact (le_bot_iff.1 (e1 ▸ z.anti hle)).symm
  · exact ⟨⌈a⌉, ⟨by omega, by omega⟩, rfl⟩

theorem val_mul_truncated_pairing_sub_le_height {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {s u : O} (hsu : s ≠ u) (hP : s - u ∈ 𝔓)
    {z : M.F} {R : ℕ} (hz : IsIntegerStep z R) :
    (B.val (s - u) : ℝ) * (𝔟.truncatedLocalPairing (toF (upperShear2 u)) z R - z.mean2 * 𝔟.growthRate - B.frobeniusEvaluationDefect 𝔟 s (2 * R)) ≤
      B.T.heightAt (B.placeImage (𝔟.eval2 (algebraMap O 𝔽 s, 1))) (B.stageFactor.nu2 ((B.val (s - u) : ℝ≥0) • z)).pt.1 := by
  classical
  set T := B.T with hT
  set n := 2 * R with hn
  set w : ℕ := B.val (s - u) with hwDef
  set weight : ℝ≥0 := (w : ℝ≥0) with hqDef3
  have hSubNeZero : s - u ≠ 0 := sub_ne_zero.2 hsu
  have hw1 : 1 ≤ w := by
    have h := (B.basePlace (s - u) hSubNeZero 1).1 (by rw [pow_one]; exact hP)
    exact h
  set I := B.placeImage (𝔟.eval2 (algebraMap O 𝔽 s, 1)) with hI
  have hp : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := B.pure2 (𝔟.eval2 (algebraMap O 𝔽 s, 1))
  have hrk : T.growthRate I = 𝔟.growthRate := by rw [hpure.2, SaturatedFamily.dim_eval_eq_growthRate 𝔟 hp]
  have hILePow : I ≤ T.o.pow Unit := hpure.1.2.1
  have hg : (toF (upperShear2 u) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [upperShear2, Matrix.det_fin_two]
  set jetSpace : M.Sub (Fin n) := 𝔟.jets (toF (upperShear2 u)) n with hComponents3
  have hN : jetSpace.map (LocalModels.multMatrix (Polynomial.X : 𝔽[X]) n n) ≤ jetSpace := SaturatedFamily.map_poly_jets_le 𝔟 hg Polynomial.X n
  have hDimJet : FiniteRankModel.size2 jetSpace = n * 𝔟.growthRate := SaturatedFamily.val_jet 𝔟 hg n
  have hfin : (Set.range z.step).Finite := finite_range_step_of_integerStep hz
  let U : ℕ → M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have mono : Monotone U := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact z.anti (by linarith)
  have top : U n = ⊤ := by
    have hc : (R : ℝ) - ((2 * R : ℕ) : ℝ) = -(R : ℝ) := by push_cast; ring
    simp only [U, hn, hc]
    exact hz.2.1
  have hqr : ((weight : ℝ≥0) : ℝ) = (w : ℝ) := by simp [hqDef3]
  set N := T.scale2 ((R : ℝ) * (weight : ℝ)) (B.stageFactor.lubMap (weight • z)).pt.1 with hNSpec
  have hnq : ∀ i : ℕ, T.scale2 ((i * w : ℕ) : ℝ) (B.placeImage (U i)) ≤ N := by
    intro i
    have h' := EvaluationDefects.scaled_step_lift_le_scaled_point B.stageFactor hfin weight (R : ℝ) (i : ℝ)
    have e : ((i * w : ℕ) : ℝ) = (i : ℝ) * (weight : ℝ) := by rw [hqr]; push_cast; ring
    rw [e]
    exact h'
  set Y := T.scale2 ((n * w : ℕ) : ℝ) (T.o.pow Unit) with hYDef
  have hYLeN : Y ≤ N := by
    have h' := hnq n
    rwa [top, B.lift_top2] at h'
  have hJetEstimate := B.eval_rel_bound_of_shift_stable hSubNeZero mono top hnq hN
  set jetConstraint := B.map25 (LocalModels.evalRow (s - u, 1) n) (B.placeImage jetSpace) with hCAgreement
  have key : ∀ e : ℕ, T.rel I N ≤ (w : ENNReal) *
      T.rel I (B.map25 (LocalModels.evalRow (s, 1) e) (B.placeImage (𝔟.b e)) ⊔ T.scale2 (2 * R) I) + T.rel jetConstraint N := by
    intro e
    set F' : Matrix (Fin e) (Fin e) O := LocalModels.symPowMatrix !![1, u; 0, 1] e with hF'
    set G' : M.Sub (Fin e) := (𝔟.b e).map (toF F') with hG'
    have hReductionEqSymPow : toF F' = LocalModels.symPowMatrix ((!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map (algebraMap O 𝔽)) e :=
      LocalModels.map_symPowMatrix (algebraMap O 𝔽) _ e
    have hShearProduct : ((!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) O).map (algebraMap O 𝔽)) *
        (toF (upperShear2 u) : Matrix (Fin 2) (Fin 2) 𝔽) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [upperShear2, Matrix.mul_apply, Fin.sum_univ_two]
    have hMapGEq : G'.map (LocalModels.symPowMatrix (toF (upperShear2 u)) e) = 𝔟.b e := by
      rw [hG', hReductionEqSymPow, SubmoduleModel.Sub.map_map2, ← LocalModels.symPowMatrix_mul, hShearProduct, LocalModels.symPowMatrix_one, SubmoduleModel.Sub.map_one2]
    have hTruncMapLeJetSpace : G'.map (LocalModels.trunc 𝔽 n e) ≤ jetSpace := by
      have hGLeComap : G' ≤ (𝔟.b e).comap2 (LocalModels.symPowMatrix (toF (upperShear2 u)) e) := by
        rw [← SubmoduleModel.Sub.map_le_iff_le_comap2, hMapGEq]
      exact le_trans (SubmoduleModel.Sub.map_mono2 _ hGLeComap) (le_iSup (fun e' =>
        ((𝔟.b e').comap2 (LocalModels.symPowMatrix (toF (upperShear2 u)) e')).map (LocalModels.trunc 𝔽 n e')) e)
    have hEvalRowMul : LocalModels.evalRow (s - u, 1) e * F' = LocalModels.evalRow (s, 1) e := by
      rw [hF', LocalModels.evalRow_mul_symPowMatrix]
      congr 1
      simp
    have h2 : B.map25 (LocalModels.evalRow (s, 1) e) (B.placeImage (𝔟.b e)) ≤ B.map25 (LocalModels.evalRow (s - u, 1) e) (B.placeImage G') := by
      rw [← hEvalRowMul, ← B.constraint_op_comp]
      exact (B.gc_constraintOp_pullback _).monotone_l (B.map_frobenius_lift2 F' (𝔟.b e))
    have h3 := B.map_ev_le_of_trunc_le hSubNeZero hTruncMapLeJetSpace
    set evalConstraint := B.map25 (LocalModels.evalRow (s, 1) e) (B.placeImage (𝔟.b e)) with hAction2
    have hConstraintMem : evalConstraint ∈ T.C Unit := B.weight5 _ _ (B.pure2 (𝔟.b e)).1.1
    have t1 : T.rel I N ≤ T.rel I (evalConstraint ⊔ T.scale2 ((w : ℕ) * (2 * R : ℝ)) I) +
        T.rel (evalConstraint ⊔ T.scale2 ((w : ℕ) * (2 * R : ℝ)) I) N :=
      MeasuredSystem.rel_triangle _ _ _ _
    have hGrowthLeN : T.scale2 ((w : ℕ) * (2 * R : ℝ)) I ≤ N := by
      refine le_trans ?_ hYLeN
      have e1 : ((w : ℕ) : ℝ) * (2 * R : ℝ) = ((n * w : ℕ) : ℝ) := by
        rw [hn]; push_cast; ring
      rw [hYDef, e1]
      exact (T.shift_le_shift_iff _ hpure.1.1 T.base_pow_mem_closed).2 hILePow
    have t2 : T.rel (evalConstraint ⊔ T.scale2 ((w : ℕ) * (2 * R : ℝ)) I) N ≤ T.rel jetConstraint N := by
      calc _ ≤ T.rel evalConstraint N + T.rel (T.scale2 ((w : ℕ) * (2 * R : ℝ)) I) N := by
            simpa using MeasuredSystem2.rel_sup_le_add _ evalConstraint N _ N
        _ = T.rel evalConstraint N := by rw [T.rel_eq_zero_of_le hGrowthLeN, add_zero]
        _ ≤ T.rel (jetConstraint ⊔ Y) N := MeasuredSystem2.rel_mono_left _ (h2.trans h3) N
        _ ≤ T.rel jetConstraint N + T.rel Y N := by simpa using MeasuredSystem2.rel_sup_le_add _ jetConstraint N Y N
        _ = T.rel jetConstraint N := by rw [T.rel_eq_zero_of_le hYLeN, add_zero]
    have hWeightEstimate := EvaluationDefects.rel_scaled_nat_mul_le (T := T) hpure.1.1 hConstraintMem (by positivity : (0 : ℝ) ≤ 2 * R) w
    calc T.rel I N ≤ _ := t1
      _ ≤ _ := add_le_add hWeightEstimate t2
      _ = _ := rfl
  have hGrowthNonneg : 0 ≤ 𝔟.growthRate := by rw [← hrk]; exact ENNReal.toReal_nonneg
  set wr : ℝ := (w : ℝ) with hwr
  have hWrPos : 0 < wr := by rw [hwr]; exact_mod_cast hw1
  set dimMeet := FiniteRankModel.size2 (jetSpace ⊓ LocalModels.productSub fun j : Fin n => U j) with hDimMeetDef
  have hRelNeTop : T.rel jetConstraint N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add hJetEstimate)
  have hJetRelLe : (T.rel jetConstraint N).toReal ≤ wr * (2 * R * 𝔟.growthRate - dimMeet) := by
    have e2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJetEstimate
    rw [ENNReal.toReal_add hRelNeTop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at e2
    have hn' : (n : ℝ) = 2 * R := by rw [hn]; push_cast; ring
    rw [hDimJet, hn'] at e2
    have h1 := le_max_left (wr * dimMeet) 0
    have h2 : max (wr * (2 * R * 𝔟.growthRate)) 0 = wr * (2 * R * 𝔟.growthRate) := max_eq_left (by positivity)
    rw [h2] at e2
    nlinarith
  have hRelDiffDivLe : ∀ e : ℕ, ((T.rel I N).toReal - wr * (2 * R * 𝔟.growthRate - dimMeet)) / wr ≤
      (T.rel I (B.map25 (LocalModels.evalRow (s, 1) e) (B.placeImage (𝔟.b e)) ⊔ T.scale2 (2 * R) I)).toReal := by
    intro e
    have hte : T.rel I (B.map25 (LocalModels.evalRow (s, 1) e) (B.placeImage (𝔟.b e)) ⊔ T.scale2 (2 * R) I) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (MeasuredSystem2.rel_anti_right _ _ le_sup_right)
      have h' := EvaluationDefects.rel_add_rel_eq_mul_growth_rate (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I)
        (by positivity : (0 : ℝ) ≤ 2 * R)
      rw [bot_sup_eq, T.rel_eq_zero_of_le bot_le, add_zero] at h'
      rw [h']
      exact ENNReal.ofReal_ne_top
    have hm : (w : ENNReal) *
        T.rel I (B.map25 (LocalModels.evalRow (s, 1) e) (B.placeImage (𝔟.b e)) ⊔ T.scale2 (2 * R) I) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hte
    have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm, hRelNeTop⟩) (key e)
    rw [ENNReal.toReal_add hm hRelNeTop, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hk
    rw [div_le_iff₀ hWrPos, mul_comm]
    linarith
  have hτ : ((T.rel I N).toReal - wr * (2 * R * 𝔟.growthRate - dimMeet)) / wr ≤ B.frobeniusEvaluationDefect 𝔟 s (2 * R) :=
    le_ciInf hRelDiffDivLe
  have hτ' : (T.rel I N).toReal ≤ wr * (2 * R * 𝔟.growthRate - dimMeet) + wr * B.frobeniusEvaluationDefect 𝔟 s (2 * R) := by
    rw [div_le_iff₀ hWrPos] at hτ
    linarith [mul_comm (B.frobeniusEvaluationDefect 𝔟 s (2 * R)) wr]
  have hb : ((R : ℝ) - z.mean2) * (weight : ℝ) * T.growthRate I - (T.rel I N).toReal ≤
      T.heightAt I (B.stageFactor.nu2 (weight • z)).pt.1 := EvaluationDefects.first_moment_rel_le_height B.stageFactor hpure.1 z weight (R : ℝ)
  rw [hqr, hrk] at hb
  have hcon : 𝔟.truncatedLocalPairing (toF (upperShear2 u)) z R = dimMeet - R * 𝔟.growthRate := rfl
  show wr * (𝔟.truncatedLocalPairing (toF (upperShear2 u)) z R - z.mean2 * 𝔟.growthRate - B.frobeniusEvaluationDefect 𝔟 s (2 * R)) ≤
    T.heightAt I (B.stageFactor.nu2 (weight • z)).pt.1
  rw [hcon]
  calc wr * (dimMeet - R * 𝔟.growthRate - z.mean2 * 𝔟.growthRate - B.frobeniusEvaluationDefect 𝔟 s (2 * R))
      = ((R : ℝ) - z.mean2) * wr * 𝔟.growthRate -
          (wr * (2 * R * 𝔟.growthRate - dimMeet) + wr * B.frobeniusEvaluationDefect 𝔟 s (2 * R)) := by ring
    _ ≤ ((R : ℝ) - z.mean2) * wr * 𝔟.growthRate - (T.rel I N).toReal := by linarith
    _ ≤ _ := hb

end IntegralModelData
end ZeroEstimates.Field
