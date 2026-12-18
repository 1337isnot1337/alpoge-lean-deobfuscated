/- Reading edition
Bounds prime-place images of finite-basic steps and adapted section evaluations by
scaled filtration lifts. A degree theory gives a local defect bound from below. Controls
local valuation pairings by the valuation times log ℓ and the two centered norms.
-/

module

public import P.Auxiliary.I.IntegralEvaluationAndFiltrationNorms
import P.Auxiliary.B.BoundedStepFiltrationsIntegrals

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace IntegralEvaluation
open ArithmeticModel LocalModels SubmoduleModel.Sub Closed2
variable {A : ArithmeticModel} (ℓ : Nat.Primes)

theorem scale_placeImage_step_le_lift {z : A.M.F} (hz : A.isFiniteBasic z) (q : ℕ) (R j : ℝ) :
    (A.pl ℓ).T.scale2 (j * q) (A.placeImage ℓ (z.step (R - j))) ≤
      (A.pl ℓ).T.scale2 (R * q) ((A.pl ℓ).filtrationLift ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [Filtration2.zero_step]
    · rw [Filtration2.smul_step_of_ne_zero (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.placeImage ℓ S ∈ (A.pl ℓ).T.C Unit := fun S => (A.pure2 ℓ S).1.1
  have lub := ((A.pl ℓ).filtrationLift_isLUB _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, shift_add5 _ _ (mem _),
    scale_le_scale_iff _ ((A.pl ℓ).T.scale_mem _ _ (mem _)) ((A.pl ℓ).T.lattice_le_closed _ ((A.pl ℓ).filtrationLift _).pt.2)]
  refine le_trans ((scale_le_scale_iff _ (mem _) (mem _)).2 ((A.placeImage ℓ).mono step)) ?_
  rwa [A.embeddingEq]

theorem placeImage_productSub_map_le {z : A.M.F} (hz : A.isFiniteBasic z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.placeImage ℓ (productSub fun j : Fin e => z.step (R - j))).map (evalRow (u, u') e) ≤
      (A.pl ℓ).T.scale2 (R * padicValInt ℓ u) ((A.pl ℓ).filtrationLift ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine matrixAction_mem_of_terms (i := ()) fun j => mul_smul_mem_of_smul_mem (a :=
      u ^ (j : ℕ)) (scale_placeImage_step_le_lift ℓ hz _ R j ?_) _
  rw [lift_sigmaTensor] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.placeImage ℓ (z.step (R - j))).1 :=
    mem_comap_coordinateMatrix.1 (mem_finset_inf.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.place_map_smul_eq_scale ℓ _ (A.pure2 ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact smul_mem_map_smul_one coord _

variable {k : ℕ} (E : IntegralSupportData A k) {p : ℤ × ℤ}

theorem placeImage_sectionSpace_map_le (hp : E.IsAdapted (intPairToRat p)) (v : Fin k) (e : ℕ) :
    (A.placeImage ℓ (E.sectionSpace e)).map (evalRow p e) ≤ (A.pl ℓ).T.scale2 (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).filtrationLift ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have le : E.sectionSpace e ≤ integerMatrixImage (symPowMatrix (E.integralMatrices v) e) (productSub fun j :
      Fin e => (E.z v).step (E.R v - j)) := by
    rw [integerMatrixImage, cast_symPowMatrix_rat, ← E.cast]
    exact iInf_le _ v
  refine (map_mono2 _ ((A.placeImage ℓ).mono le)).trans ?_
  rw [lift_map_of_left_inverse ℓ (symPowMatrix_adjugate_mul (E.one v) e), map_map2, evalRow_mul_symPowMatrix]
  exact placeImage_productSub_map_le ℓ (E.fin v) (u_ne_zero_of_adapted E hp v) _ _ e

theorem local_defect_lower_bound (d : DegreeTheory A) {ι : Type} [Fintype ι] {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.Generated S)
    {n : A.X ℓ} {ϑ : ℝ} (h : (A.placeImage ℓ S).map t ≤ (A.pl ℓ).T.scale2 ϑ n.pt.1) :
    ϑ * FiniteRankModel.relativeDimension (integerMatrixImage t S) - A.localHeight ℓ (integerMatrixImage t S) n ≤
        A.localDefect ℓ t S := by
  obtain ⟨pure, rk⟩ := A.pure2 ℓ (integerMatrixImage t S)
  have low := le_heightAt (φ := 0) pure (shift_mem_lattice ϑ n.pt.2) (h.trans_eq (SubmoduleModel.Sub.pow_unit _).symm)
    (by rw [neg_zero, shift_zero pure.1]; exact A.map_placeImage_le ℓ t S) (extendedLocalDefect_ne_top ℓ (d.summable t S hS))
  have shift := heightAt_shift pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, stepIndex, (A.pl ℓ).T.rel_eq_zero_of_le (A.map_placeImage_le ℓ t S), ENNReal.toReal_zero] at low
  rw [localHeight, localDefect]
  linarith

theorem local_defect_lower_bound2 (d : DegreeTheory A) (hp : E.IsAdapted (intPairToRat p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).firstMoment) * padicValInt ℓ (E.u v p) * FiniteRankModel.relativeDimension (integerMatrixImage (evalRow p e)
        (E.sectionSpace e)) -
      A.localHeight ℓ (integerMatrixImage (evalRow p e) (E.sectionSpace e)) ((A.pl ℓ).centeredLift
          ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.localDefect ℓ (evalRow p e) (E.sectionSpace e) := by
  refine local_defect_lower_bound ℓ d (generated_sections_of_finite_basic _ E.fin e)
      ((placeImage_sectionSpace_map_le ℓ E hp v e).trans_eq ?_)
  rw [FiltrationPlace.centeredLift_point, ← shift_add5 _ _ ((A.pl ℓ).T.lattice_le_closed _ ((A.pl ℓ).filtrationLift _).pt.2), Filtration2.firstMoment_smul, NNReal.coe_natCast]
  congr 1
  ring

theorem abs_localValuationPairing_le (u : ℤ) (y z : A.M.F) :
    |A.localValuationPairing ℓ u y z| ≤ padicValInt ℓ u * Real.log ℓ * (norm2 z.centerByFirstMoment * norm2 y.centerByFirstMoment) := by
  have h := (A.pl ℓ).abs_busemann_le y ((A.pl ℓ).centeredLift ((padicValInt ℓ u : ℝ≥0) • z))
  rw [FiltrationPlace.dist_centeredLift_origin, Filtration2.centerByFirstMoment_smul, normOf_smul, NNReal.coe_natCast] at h
  rw [localValuationPairing, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg _)).trans_eq (by ring)

end IntegralEvaluation
end AuxiliaryTheory
