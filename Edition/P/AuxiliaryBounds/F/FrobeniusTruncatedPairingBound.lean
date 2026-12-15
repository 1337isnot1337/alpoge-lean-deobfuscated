/- Reading edition
Proves integrability of the Frobenius evaluation defect over a saturated filtration and
bounds a corrected truncated local pairing by the generic-fiber stage factor term.
-/

module
public import P.ZeroEstimates.S.ShearMatrixAndLocalFiberInfimum
public import P.Auxiliary.S.SaturatedFiltrationInvariants
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices
public import P.ZeroEstimates.L.LocalEvaluationDefectBounds
public import P.ZeroEstimates.T.TruncatedPairingHeightComparison
public import P.AuxiliaryBounds.C.CenteredFiltrationPairingConcavity
public import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions
public import P.Auxiliary.H.HeightFunctionsOnClosedSystems
public import P.Auxiliary.B.BusemannSlopeHeightIntegral
public import P.Auxiliary.F.FirstMomentIntegralFormula
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
public import P.Auxiliary.S.SaturatedFiltrationIntegrals
public import P.Auxiliary.S.SaturatedFamilyGrowthAndDegreePart2

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace IntegralModelData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓)

theorem evaluationDefect_integrable (c : SaturatedFiltration M) (s : O) (E : ℝ) :
    MeasureTheory.Integrable fun a => B.frobeniusEvaluationDefect (c.step a) s E := by
  have h := LocalModels.DataLemmas.integrable_step c (fun 𝔟 => B.frobeniusEvaluationDefect 𝔟 s E) (B.evaluationDefect_const_bot s E)
    (B.evaluationDefect_const_top s E)
  simpa using h

theorem corrected_truncated_pairing_le (c : SaturatedFiltration M) {s u : O} (hsu : s ≠ u) (hP : s - u ∈ 𝔓) {z : M.F} {R : ℕ}
    (hz : IsIntegerStep z R) :
    c.truncatedLocalPairing (toF (upperShear2 u)) z R - z.mean2 * (c.eval2 (algebraMap O 𝔽 s, 1)).mean2 -
        ∫ a, B.frobeniusEvaluationDefect (c.step a) s (2 * R) ≤
      B.stageFactor.b (c.eval2 (algebraMap O 𝔽 s, 1)) (B.stageFactor.nu2 z) := by
  classical
  set p : 𝔽 × 𝔽 := (algebraMap O 𝔽 s, 1) with hpDef
  have hp : p ≠ 0 := by simp [hpDef, Prod.ext_iff]
  have hSubNeZero : s - u ≠ 0 := sub_ne_zero.2 hsu
  have hw1 : 1 ≤ B.val (s - u) := (B.basePlace (s - u) hSubNeZero 1).1 (by simpa using hP)
  set valWeight : ℝ≥0 := (B.val (s - u) : ℝ≥0) with hqDef3
  set w : ℝ := (B.val (s - u) : ℝ) with hw
  have hWPos : 0 < w := by rw [hw]; exact_mod_cast hw1
  have hqr : ((valWeight : ℝ≥0) : ℝ) = w := by simp [hqDef3, hw]
  have hm : mass2 (M.Sub Unit) = 1 := B.mass_eq_one
  set y := c.eval2 p with hy
  have hStepFiber : ∀ a, y.step a = (c.step a).eval2 p := fun a => IsFiltration.toFiltration_step _ a
  have hRangeFinite : (Set.range y.step).Finite := by
    have hsub : Set.range y.step ⊆ (fun 𝔟 : SaturatedFamily M => 𝔟.eval2 p) '' Set.range c.step := by
      rintro _ ⟨a, rfl⟩
      exact ⟨c.step a, ⟨a, rfl⟩, (hStepFiber a).symm⟩
    exact (c.fin.image _).subset hsub
  set n0 := B.stageFactor.nu2 (valWeight • z) with hnNonneg
  have hStageZero : B.stageFactor.volume3 n0 = 0 := (B.stageFactor.center_properties (valWeight • z) 0).2.1
  have hg : (toF (upperShear2 u) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [upperShear2, Matrix.det_fin_two]
  set f : SaturatedFamily M → ℝ := fun 𝔟 =>
    𝔟.truncatedLocalPairing (toF (upperShear2 u)) z R - z.mean2 * 𝔟.growthRate - B.frobeniusEvaluationDefect 𝔟 s (2 * R) with hf
  have hI1 : MeasureTheory.Integrable fun a =>
      (c.step a).truncatedLocalPairing (toF (upperShear2 u)) z R - if a < 0 then z.mean2 else 0 :=
    LocalModels.DataLemmas.integrable_step c (fun 𝔟 => 𝔟.truncatedLocalPairing (toF (upperShear2 u)) z R)
      (by simp only [LocalModels.DataLemmas.truncated_local_pairing_const hg hz, Filtration2.indicator_bot, gram_zero_left4])
      (by simp only [LocalModels.DataLemmas.truncated_local_pairing_const hg hz, Filtration2.inner_indicator_top])
  have hI2 := Filtration2.integrable_val_step_sub y
  have hBStep := B.evaluationDefect_integrable c s (2 * R)
  have hfeq : (fun a => f (c.step a)) = fun a =>
      ((c.step a).truncatedLocalPairing (toF (upperShear2 u)) z R - if a < 0 then z.mean2 else 0) -
        z.mean2 * (ValuedLattice.val (y.step a) - if a < 0 then mass2 (M.Sub Unit) else 0) -
          B.frobeniusEvaluationDefect (c.step a) s (2 * R) := by
    funext a
    rw [hStepFiber a, FiniteRankModel.val_eq_dim, SaturatedFamily.dim_eval_eq_growthRate _ hp, hm]
    simp only [hf]
    split_ifs <;> ring
  have hIntegrable : MeasureTheory.Integrable fun a =>
      ((c.step a).truncatedLocalPairing (toF (upperShear2 u)) z R - if a < 0 then z.mean2 else 0) -
        z.mean2 * (ValuedLattice.val (y.step a) - if a < 0 then mass2 (M.Sub Unit) else 0) :=
    hI1.sub (hI2.const_mul _)
  have hIntegralEq : ∫ a, f (c.step a) =
      c.truncatedLocalPairing (toF (upperShear2 u)) z R - z.mean2 * y.mean2 - ∫ a, B.frobeniusEvaluationDefect (c.step a) s (2 * R) := by
    rw [hfeq, MeasureTheory.integral_sub hIntegrable hBStep,
      MeasureTheory.integral_sub hI1 (hI2.const_mul _), MeasureTheory.integral_const_mul,
      ← Filtration2.firstMoment_eq_integral]
    rfl
  have hfint : MeasureTheory.Integrable fun a => f (c.step a) := by
    rw [hfeq]
    exact hIntegrable.sub hBStep
  have hgint : MeasureTheory.Integrable fun a => B.stageFactor.T.heightAt (B.stageFactor.placeImage ((c.step a).eval2 p)) n0.pt.1 := by
    have h' := LocalModels.DataLemmas.integrable_step (r := 0) c (fun 𝔟 => B.stageFactor.T.heightAt (B.stageFactor.placeImage (𝔟.eval2 p)) n0.pt.1)
      (by
        simp only [SaturatedFamily.eval_const2]
        rw [B.stageFactor.lift_bot]
        exact Closed2.heightAt_bot n0.pt.2)
      (by
        simp only [SaturatedFamily.eval_const2]
        rw [B.stageFactor.lift_top2, Closed2.PureLift.heightAt_origin_eq_volume n0.pt.2]
        exact hStageZero)
    simp only [ite_self, sub_zero] at h'
    exact h'
  have hStepLe : ∀ a, w * f (c.step a) ≤ B.stageFactor.T.heightAt (B.stageFactor.placeImage ((c.step a).eval2 p)) n0.pt.1 :=
    fun a => B.val_mul_truncated_pairing_sub_le_height (c.deg a) hsu hP hz
  have hmono : ∫ a, w * f (c.step a) ≤ ∫ a, B.stageFactor.T.heightAt (B.stageFactor.placeImage ((c.step a).eval2 p)) n0.pt.1 :=
    MeasureTheory.integral_mono (hfint.const_mul w) hgint hStepLe
  rw [MeasureTheory.integral_const_mul, hIntegralEq] at hmono
  have hby : B.stageFactor.b y n0 = ∫ a, B.stageFactor.T.heightAt (B.stageFactor.placeImage ((c.step a).eval2 p)) n0.pt.1 := by
    rw [B.stageFactor.busemann_eq_integral y hRangeFinite n0 hStageZero]
    simp_rw [hStepFiber]
  rw [← hby] at hmono
  have hBEq : ∀ n, B.stageFactor.b y n = B.stageFactor.b y.center2 n := fun n => by
    have h' := B.stageFactor.busemann_smul_shift 1 (-y.mean2) y n
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'.symm
  have hScaleEq : ∀ (x : M.F) (t : ℝ≥0), B.stageFactor.nu2 (t • x) = B.stageFactor.nu2 (t • x.center2) := by
    intro x t
    show B.stageFactor.lubMap (t • x).center2 = B.stageFactor.lubMap (t • x.center2).center2
    rw [Filtration2.truncation_smul, Filtration2.truncation_smul, Filtration2.truncation_idempotent hm]
  have hy0 : y.center2.mean2 = 0 := Filtration2.degree_truncation hm y
  have hx0 : (valWeight • z.center2).mean2 = 0 := by rw [Filtration2.degree_smul, Filtration2.degree_truncation hm, mul_zero]
  have hOneLeScale : (1 : ℝ≥0) ≤ valWeight := by rw [hqDef3]; exact_mod_cast hw1
  have hInvLeOne : valWeight⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeScale
  have hMainBound := mul_pairing_le_pairing_smul B.stageFactor hy0 hx0 hInvLeOne
  have hScaleNeZero : valWeight ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hOneLeScale)
  have hInvSmul : valWeight⁻¹ • valWeight • z.center2 = z.center2 := by rw [smul_smul, inv_mul_cancel₀ hScaleNeZero, one_smul]
  rw [hInvSmul] at hMainBound
  have e1 : B.stageFactor.b y n0 = B.stageFactor.b y.center2 (B.stageFactor.nu2 (valWeight • z.center2)) := by
    rw [hBEq, hnNonneg, hScaleEq]
  have e2 : B.stageFactor.b y (B.stageFactor.nu2 z) = B.stageFactor.b y.center2 (B.stageFactor.nu2 z.center2) := by
    rw [hBEq]
    have h' := hScaleEq z 1
    rw [one_smul, one_smul] at h'
    rw [h']
  rw [e2]
  have hCoeInv : ((valWeight⁻¹ : ℝ≥0) : ℝ) = 1 / w := by rw [NNReal.coe_inv, hqr, one_div]
  rw [hCoeInv, ← e1] at hMainBound
  calc _ = 1 / w * (w * (c.truncatedLocalPairing (toF (upperShear2 u)) z R - z.mean2 * y.mean2 -
          ∫ a, B.frobeniusEvaluationDefect (c.step a) s (2 * R))) := by field_simp
    _ ≤ 1 / w * B.stageFactor.b y n0 := by gcongr
    _ ≤ _ := hMainBound

end IntegralModelData
end ZeroEstimates.Field
