/- Reading edition
Shows level maps on three integer nodes are injective modulo primes p ≥ 7 and uses this to
express each prime fibre interpolation as a scaled interpolated layer over three
projective points.
-/

module

public import P.Zeta.I.InterpolatedLayerProfiles
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.W.WeightTableLayerDefinitions
import P.Zeta.R.RegimeBasicBounds
import P.Zeta.S.ShiftedLayerStability
import P.Zeta.S.ShellPointTriangularInvariance
import P.Zeta.D.DecreasingStageWeightProfiles
import P.Zeta.L.LogGridStepProfiles
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.PrimeFibreInterpolation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams ZetaTheory.SieveParams.averagedWeightProfile ZetaTheory.LayerDecomposition

private theorem exists_node_reduction_eq2 (p : ℕ) [NeZero p] (u : OnePoint (ZMod p)) : ∃ s : IntegralProjectivePoint, s.weightLevelSet p = u := by
  induction u using OnePoint.rec with
  | infty => exact ⟨none, rfl⟩
  | coe x => exact ⟨some ((x.val : ℕ) : ℤ), by simp [IntegralProjectivePoint.weightLevelSet]⟩

private theorem reduction_ne_of_abs_sub_lt_seven2 {p : ℕ} (hp : 7 ≤ p) {x y : ℤ} (h0 : y - x ≠ 0) (h7 : |y - x| < 7) :
    IntegralProjectivePoint.weightLevelSet p (some x) ≠ IntegralProjectivePoint.weightLevelSet p (some y) := by
  intro h
  have h' : ((x : ZMod p) : OnePoint (ZMod p)) = ((y : ZMod p) : OnePoint (ZMod p)) := h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).1 (OnePoint.coe_injective h')
  have hle := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
  have : (7 : ℤ) ≤ p := by exact_mod_cast hp
  linarith

private theorem injective_reduction_three_points2 {p : ℕ} (hp : 7 ≤ p) :
    Function.Injective fun v : Fin 3 => IntegralProjectivePoint.weightLevelSet p (some (threePoints v)) := by
  intro a b hab
  have hAbsDiffLtSeven : ∀ a b : Fin 3, |threePoints b - threePoints a| < 7 := by decide
  have hinj : ∀ a b : Fin 3, threePoints b - threePoints a = 0 → a = b := by decide
  by_contra hNonzero
  exact reduction_ne_of_abs_sub_lt_seven2 hp (fun h => hNonzero (hinj a b h)) (hAbsDiffLtSeven a b) hab

private theorem graded_flag_eval_node {w : ZeroEstimates.Setup2} {m n : ℕ} (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (a : Unit → ProfileFamily m)
    (E : SampleDomain → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) (v : IntegralProjectivePoint) :
    GradedFlag.nodeFrameSum (w := w) P n a E v = nodeShellPoint (w.sys P hP) n (a ()) (fun o l => E o ((), l)) v := by
  unfold GradedFlag.nodeFrameSum
  rw [dif_pos hP, Finset.univ_unique]
  exact finsetBoxSum_singleton _ _

private theorem graded_flag_segment_profile_eq2 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hr : 1 ≤ r) (i : ℕ) :
    GradedFlag.weightedRowProfile (2 * r : ℝ≥0) (fun b : Unit × Fin (segmentDegree β r + 1) => segmentStepProfile h η β r k₀ i (b.2 : ℕ)) () =
      GridApproximation.linearStageWeights (segmentDegree β r) ((modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i)).toBoundedStep h η)
        ((extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i)).toBoundedStep h η) := by
  funext l j μ
  have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  have hpos : (((segmentDegree β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  simp only [GradedFlag.weightedRowProfile, segmentStepProfile, interpolatedProfile, WeightSystem.toBoundedStep, GridApproximation.linearStageWeights, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · field_simp
  · simp

private theorem is_decreasing_profile_mono7 {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : ZeroEstimates.IsDecreasingProfile m b) (hmn : m ≤ n) :
    ZeroEstimates.IsDecreasingProfile n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun k hk => hb.2.2.2 k (le_trans hmn hk)⟩

theorem primeFibreInterp_eq_interpolatedLayer : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ, ∃ (h7 : 7 ≤ (P : ℕ)) (L : LayerData (P : ℕ) sc.n) (B : Set ℝ)
      (N : Finset (OnePoint (ZMod (P : ℕ)))) (ℓ : OnePoint (ZMod (P : ℕ)) → IntegralProjectivePoint) (s : IntegralProjectivePoint),
      1 ≤ sc.n ∧ segmentDegree β r < (P : ℕ) ∧ N.card = 3 ∧ (∀ v, (ℓ v).weightLevelSet (P : ℕ) = v) ∧ isIndicatorOn L B ∧
      ∀ E : SampleDomain → Unit × Fin (segmentDegree β r + 1) → ZMod ((P : ℕ) ^ sc.n), Uniform2 E →
        primeFibreInterp h η β r k₀ w sc.n i P E = (((3 : ℕ) : ℝ≥0) * segmentScale h β r)⁻¹ •
          interpolatedLayer (w.sys P h7) L (segmentDegree β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) s := by
  classical
  obtain ⟨c, hc⟩ := RegimeBounds.exists_exponent_prime_uniform_bounds
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ inst1 inst2 k₀ Θ z lo U radius3 US zc hN hSize P hP i
  obtain ⟨hLoSqBound, hLoCubeLe, hConeMeasurable, hRAux, -⟩ := hc hN hSize P hP
  have hSevenLeP : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  haveI : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hrn : r ≤ sc.n := hSize.r_le
  obtain ⟨L, hAAux, -, hLocalAux, hLUpper, hLc, hSetAux, -⟩ :=
    exists_layer_for_excess hN (p := (P : ℕ)) (n := sc.n) hLoSqBound hLoCubeLe hrn le_rfl hConeMeasurable i
  have hOneLeRho : 1 ≤ shiftedLevelCount β r := by unfold shiftedLevelCount; have := hN.one_le_r; omega
  have hρ : (0 : ℝ) < (shiftedLevelCount β r : ℝ) := by exact_mod_cast hOneLeRho
  have hScalePos : 0 < scaledHeight2 h := by unfold scaledHeight2; have := hN.h_pos; positivity
  have hLaEq : L.a = segmentScale h β r * ((shiftedLevelCount β r : ℕ) : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, segmentScale,
      Real.coe_toNNReal _ (mul_nonneg hScalePos.le hρ.le), hAAux]
    field_simp
  let N : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v : Fin 3 => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints v))
  let ℓ : OnePoint (ZMod (P : ℕ)) → IntegralProjectivePoint := fun u =>
    if hu : ∃ v : Fin 3, IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints v)) = u then some (threePoints hu.choose)
    else (exists_node_reduction_eq2 (P : ℕ) u).choose
  have hℓ : ∀ u, (ℓ u).weightLevelSet (P : ℕ) = u := by
    intro u
    simp only [ℓ]
    split_ifs with hu
    · exact hu.choose_spec
    · exact (exists_node_reduction_eq2 (P : ℕ) u).choose_spec
  have hNcard : N.card = 3 := by
    simp only [N]
    rw [Finset.card_image_of_injective _ (injective_reduction_three_points2 hSevenLeP)]
    simp
  have hWeightAction : IsDecreasingTable sc.n (GridApproximation.linearStageWeights (segmentDegree β r) L.b L.c) := fun l =>
    is_decreasing_profile_mono7 (GridApproximation.RenamingEquivariance.linear_stage_weights_decreasing L.bBounded L.cBounded l) (by rw [hLocalAux]; exact hrn)
  refine ⟨hSevenLeP, L, shellInterval h η k₀, N, ℓ, some 0, sc.one_le_n, hRAux, hNcard, hℓ, hSetAux, fun E hE => ?_⟩
  have hNondegComp : Uniform2 fun o l => E o ((), l) :=
    hE.comp (AuxiliaryTheory.PrimeCoordinates.uniform_fibers_equiv (Equiv.arrowCongr (Equiv.punitProd (Fin (segmentDegree β r + 1))) (Equiv.refl _)))
  have hNodeZero : GradedFlag.projectivePoint2 (P : ℕ) (0, 1) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some 0) := by
    simp [GradedFlag.projectivePoint2, IntegralProjectivePoint.weightLevelSet]
  unfold primeFibreInterp LayerDecomposition.interpolatedLayer
  rw [hNodeZero]
  refine congrArg (fun x => (((3 : ℕ) : ℝ≥0) * segmentScale h β r)⁻¹ • x) ?_
  refine Admissibility.projective_op_congr _ (fun u hu => ?_) _
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
  have hex : ∃ v' : Fin 3, IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints v')) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints v)) :=
    ⟨v, rfl⟩
  have hLabelEq : ℓ (IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints v))) = some (threePoints hex.choose) := dif_pos hex
  simp only [GradedFlag.nodeInterpValues, MetricCone.box_zero]
  rw [dif_pos hex, hLabelEq, windowTerm_smul (w.sys P hSevenLeP) hWeightAction L.a hNondegComp, graded_flag_eval_node P hSevenLeP, graded_flag_segment_profile_eq2 hN.one_le_r,
    ← hLUpper, ← hLc, hLaEq]

end ZetaTheory.SieveParams.PrimeFibreInterpolation
