/- Reading edition
Proves helper facts about three distinguished nodes having distinct levels modulo primes p
≥ 7, equivariance under renaming, and an existence statement comparing prime-fibre
interpolation with a scaled node frame sum.
-/

module

public import P.Zeta.I.InterpolatedLayerProfiles
public import P.Zeta.H.HarmonicBalanceParameterBundle
import P.Zeta.R.RegimeBasicBounds
import P.Zeta.P.ProfileComparisonBounds
import P.Zeta.S.ShiftedLayerStability
import P.Zeta.S.ShellPointTriangularInvariance
import P.Zeta.T.TriangularChangeOfDigitCoordinates
import P.Zeta.D.DecreasingStageWeightProfiles
import P.Zeta.L.LogGridStepProfiles
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.PrimeCoordinates.P.ProjectiveInterpolationClosedCones
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.averagedWeightProfile

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

private theorem is_decreasing_profile_mono4 {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : ZeroEstimates.IsDecreasingProfile m b) (hmn : m ≤ n) :
    ZeroEstimates.IsDecreasingProfile n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun k hk => hb.2.2.2 k (le_trans hmn hk)⟩

private def unitIndexEquiv (q m : ℕ) : (Unit × Fin (m + 1) → ZMod q) ≃ (Fin (m + 1) → ZMod q) where
  toFun x l := x ((), l)
  invFun y u := y u.2
  left_inv _ := rfl
  right_inv _ := rfl

private theorem exists_node_of_onePoint (p : ℕ) [NeZero p] (u : OnePoint (ZMod p)) : ∃ s : IntegralProjectivePoint, s.weightLevelSet p = u := by
  induction u using OnePoint.rec with
  | infty => exact ⟨none, rfl⟩
  | coe x => exact ⟨some ((x.val : ℕ) : ℤ), by simp [IntegralProjectivePoint.weightLevelSet]⟩

private theorem weightLevel_ne_of_small_diff {p : ℕ} (hp : 7 ≤ p) {x y : ℤ} (h0 : y - x ≠ 0) (h7 : |y - x| < 7) :
    IntegralProjectivePoint.weightLevelSet p (some x) ≠ IntegralProjectivePoint.weightLevelSet p (some y) := by
  intro h
  have h' : ((x : ZMod p) : OnePoint (ZMod p)) = ((y : ZMod p) : OnePoint (ZMod p)) := h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).1 (OnePoint.coe_injective h')
  have hle := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
  have : (7 : ℤ) ≤ p := by exact_mod_cast hp
  linarith

private theorem threePoints_levels_injective {p : ℕ} (hp : 7 ≤ p) :
    Function.Injective fun v : Fin 3 => IntegralProjectivePoint.weightLevelSet p (some (threePoints v)) := by
  intro a b hab
  have hAbsDiffLtSeven : ∀ a b : Fin 3, |threePoints b - threePoints a| < 7 := by decide
  have hinj : ∀ a b : Fin 3, threePoints b - threePoints a = 0 → a = b := by decide
  by_contra hNonzero
  exact weightLevel_ne_of_small_diff hp (fun h => hNonzero (hinj a b h)) (hAbsDiffLtSeven a b) hab

private theorem nodeFrameSum_eq {w : ZeroEstimates.Setup2} {m n : ℕ} (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (a : Unit → ProfileFamily m)
    (E : SampleDomain → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) (v : IntegralProjectivePoint) :
    GradedFlag.nodeFrameSum (w := w) P n a E v = nodeShellPoint (w.sys P hP) n (a ()) (fun o l => E o ((), l)) v := by
  unfold GradedFlag.nodeFrameSum
  rw [dif_pos hP, Finset.univ_unique]
  exact finsetBoxSum_singleton _ _

private theorem weightedRowProfile_eq_linearStage {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hr : 1 ≤ r) (i : ℕ) :
    GradedFlag.weightedRowProfile (2 * r : ℝ≥0) (fun b : Unit × Fin (segmentDegree β r + 1) => segmentStepProfile h η β r k₀ i (b.2 : ℕ)) () =
      GridApproximation.linearStageWeights (segmentDegree β r) ((modifiedWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i)).toBoundedStep h η)
        ((extendedScaledWeights h η β r k₀ (DefectVanishesOn.extendedProfile3 r η k₀ i)).toBoundedStep h η) := by
  funext l j μ
  have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  have hpos : (((segmentDegree β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 := (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  simp only [GradedFlag.weightedRowProfile, segmentStepProfile, interpolatedProfile, WeightSystem.toBoundedStep, GridApproximation.linearStageWeights, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · field_simp
  · simp

private theorem smul_node_eq_rename {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}
    (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) {n m : ℕ} {a : ProfileFamily m} (ha : IsDecreasingTable n a) (g : RenamingGroup) {E : SampleDomain → Fin (m + 1) → ZMod (p ^ n)}
    (hE : Uniform2 E) (u : IntegralProjectivePoint) : g • nodeShellPoint S n a E u = nodeShellPoint S n a (rename2 g E) u := by
  cases u with
  | none => exact (ZeroEstimates.Cone.cone_sum_equivariant_polar S (fun i => ha _)).eqv g E hE
  | some v => exact (ZeroEstimates.Cone.cone_sum_equivariant_polar S ha).eqv g _ (Rational2.nondegenerate_binomialMatrix_map hE _)

theorem primeFibre_approx_frameSum : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ,
      ApproxLe (PrimePowerApproximation.lowDigitSum sc 1) (primeFibreInterp h η β r k₀ w sc.n i P)
              (fun E => (((3 : ℕ) : ℝ≥0) * segmentScale h β r)⁻¹ •
                GradedFlag.nodeFrameSum (w := w) P sc.n (fun _ : Unit => shellAdjustedTable h η β r k₀ i) E (some 0)) ∧
        ApproxLe (PrimePowerApproximation.lowDigitSum sc 1) (primeFibreInterp h η β r k₀ w sc.n i P)
          (fun E => GradedFlag.nodeFrameSum (w := w) P sc.n (fun _ : Unit => fun _ => indicatorStep h η r k₀) E (some 0)) ∧
        Eqv (primeFibreInterp h η β r k₀ w sc.n i P) ∧
        (∀ E, Uniform2 E → Invariant2 E (primeFibreInterp h η β r k₀ w sc.n i P E)) := by
  classical
  obtain ⟨c, hc⟩ := RegimeBounds.exists_exponent_prime_uniform_bounds
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ inst1 inst2 k₀ Θ z lo U radius3 US zc hN hSize P hP i
  obtain ⟨hLoSqBound, hLoCubeLe, hConeMeasurable, hrAux, hSumLe⟩ := hc hN hSize P hP
  have hSevenLeP : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  haveI : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hrn : r ≤ sc.n := hSize.r_le
  obtain ⟨L, haAux, -, hLocalAux, hLUpper, hLc, hSetAux, htBound, hMUpper, hPowerBound, hc₀, hMLower⟩ :=
    exists_layer_for_excess hN (p := (P : ℕ)) (n := sc.n) hLoSqBound hLoCubeLe hrn le_rfl hConeMeasurable i
  have hOneLeRho : 1 ≤ shiftedLevelCount β r := by unfold shiftedLevelCount; have := hN.one_le_r; omega
  have hρ : (0 : ℝ) < (shiftedLevelCount β r : ℝ) := by exact_mod_cast hOneLeRho
  have hScalePos : 0 < scaledHeight2 h := by unfold scaledHeight2; have := hN.h_pos; positivity
  have hLaEq : L.a = segmentScale h β r * ((shiftedLevelCount β r : ℕ) : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, segmentScale,
      Real.coe_toNNReal _ (mul_nonneg hScalePos.le hρ.le), haAux]
    field_simp
  have hThreeMulNe : ((3 : ℕ) : ℝ≥0) * segmentScale h β r ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    unfold segmentScale
    exact (Real.toNNReal_pos.2 (mul_pos hScalePos hρ)).ne'
  let N : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v : Fin 3 => IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints v))
  let ℓ : OnePoint (ZMod (P : ℕ)) → IntegralProjectivePoint := fun u =>
    if hu : ∃ v : Fin 3, IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints v)) = u then some (threePoints hu.choose)
    else (exists_node_of_onePoint (P : ℕ) u).choose
  have hℓ : ∀ u, (ℓ u).weightLevelSet (P : ℕ) = u := by
    intro u
    simp only [ℓ]
    split_ifs with hu
    · exact hu.choose_spec
    · exact (exists_node_of_onePoint (P : ℕ) u).choose_spec
  have hNcard : N.card = 3 := by
    simp only [N]
    rw [Finset.card_image_of_injective _ (threePoints_levels_injective hSevenLeP)]
    simp
  have hWeightAction : IsDecreasingTable sc.n (GridApproximation.linearStageWeights (segmentDegree β r) L.b L.c) := fun l =>
    is_decreasing_profile_mono4 (GridApproximation.RenamingEquivariance.linear_stage_weights_decreasing L.bBounded L.cBounded l) (by rw [hLocalAux]; exact hrn)
  have hCone3 : IsDecreasingTable sc.n ((L.a : ℝ≥0) • GridApproximation.linearStageWeights (segmentDegree β r) L.b L.c) := fun l =>
    GridApproximation.RenamingEquivariance.is_decreasing_profile_smul (hWeightAction l) L.a
  have hNondegAll2 : ∀ E : SampleDomain → Unit × Fin (segmentDegree β r + 1) → ZMod ((P : ℕ) ^ sc.n), Uniform2 E →
      Uniform2 fun o l => E o ((), l) :=
    fun E hE => hE.comp (AuxiliaryTheory.PrimeCoordinates.uniform_fibers_equiv (unitIndexEquiv ((P : ℕ) ^ sc.n) (segmentDegree β r)))
  have hNondegAll : ∀ E : SampleDomain → Unit × Fin (segmentDegree β r + 1) → ZMod ((P : ℕ) ^ sc.n), Uniform2 E →
      primeFibreInterp h η β r k₀ w sc.n i P E = (((3 : ℕ) : ℝ≥0) * segmentScale h β r)⁻¹ •
        LayerDecomposition.interpolatedLayer (w.sys P hSevenLeP) L (segmentDegree β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) (some 0) := by
    intro E hE
    have hNondegE := hNondegAll2 E hE
    have hNodeZero : GradedFlag.projectivePoint2 (P : ℕ) (0, 1) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some 0) := by
      simp [GradedFlag.projectivePoint2, IntegralProjectivePoint.weightLevelSet]
    unfold primeFibreInterp LayerDecomposition.interpolatedLayer
    rw [hNodeZero]
    refine congrArg (HSMul.hSMul ((((3 : ℕ) : ℝ≥0) * segmentScale h β r)⁻¹)) ?_
    refine Admissibility.projective_op_congr _ (fun u hu => ?_) _
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
    have hex : ∃ v' : Fin 3, IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints v')) = IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints v)) :=
      ⟨v, rfl⟩
    have hLabelEq : ℓ (IntegralProjectivePoint.weightLevelSet (P : ℕ) (some (threePoints v))) = some (threePoints hex.choose) := dif_pos hex
    simp only [GradedFlag.nodeInterpValues, MetricCone.box_zero]
    rw [dif_pos hex, hLabelEq, windowTerm_smul (w.sys P hSevenLeP) hWeightAction L.a hNondegE, nodeFrameSum_eq P hSevenLeP, weightedRowProfile_eq_linearStage hN.one_le_r,
      ← hLUpper, ← hLc, hLaEq]
  have key : ∀ SquareMatrix : ProfileFamily (segmentDegree β r), IsDecreasingTable sc.n SquareMatrix →
      (∀ l j μ, μ ∈ LayerDecomposition.highRange L.a → LayerDecomposition.highWeightTable (segmentDegree β r) L.a L.b L.c l j μ ≤ SquareMatrix l j μ) →
      (∀ l j μ, μ ∉ LayerDecomposition.highRange L.a → SquareMatrix l j μ = SquareMatrix 0 j μ) →
      (∀ j μ, μ ∉ LayerDecomposition.highRange L.a → j < L.weightDepth → L.c 0 μ ≠ 0 →
        3 * (L.a : ℝ) * ((2 * r : ℝ) + segmentDegree β r / 2) + μ * segmentDegree β r / 2 ≤ SquareMatrix 0 j μ) →
      ∀ E E' : SampleDomain → Unit × Fin (segmentDegree β r + 1) → ZMod ((P : ℕ) ^ sc.n), Uniform2 (pair2 E E') →
        dist (primeFibreInterp h η β r k₀ w sc.n i P (fun ω => E ω + E' ω) ⊞₂
            (((3 : ℕ) : ℝ≥0) * segmentScale h β r)⁻¹ • nodeShellPoint (w.sys P hSevenLeP) sc.n SquareMatrix (fun o l => E' o ((), l)) (some 0))
          (primeFibreInterp h η β r k₀ w sc.n i P E ⊞₂
            (((3 : ℕ) : ℝ≥0) * segmentScale h β r)⁻¹ • nodeShellPoint (w.sys P hSevenLeP) sc.n SquareMatrix (fun o l => E' o ((), l)) (some 0)) ≤
          PrimePowerApproximation.lowDigitSum sc 1 := by
    intro SquareMatrix hCard10 hhi hcst hFiberAux E E' hIndep39
    rw [hNondegAll _ (Locality.nondegenerate_fst_of_pair (DigitPartitionGeometry.nondegenerate_pair_add_left hIndep39)), hNondegAll _ (Locality.nondegenerate_fst_of_pair hIndep39),
      ← MetricCone.smul_box, ← MetricCone.smul_box, MetricCone.dist_smul_smul, dist_comm]
    have hPairNondeg : Uniform2 fun ω => ((fun l => E ω ((), l)), (fun l => E' ω ((), l))) :=
      DigitPartitionGeometry.nondegenerate_pair_comp_balanced hIndep39 (AuxiliaryTheory.PrimeCoordinates.uniform_fibers_equiv (unitIndexEquiv _ _))
        (AuxiliaryTheory.PrimeCoordinates.uniform_fibers_equiv (unitIndexEquiv _ _))
    have hEstimate := LayerDecomposition.shifted_interpolated_dist_le (w.sys P hSevenLeP) w.uniform_zilber_pink_of_reduction sc.one_le_n hSevenLeP hrAux L hNcard ℓ hℓ hPairNondeg hSetAux hCard10 hhi hcst
      hc₀ hFiberAux (some 0)
    calc _ ≤ (((((3 : ℕ) : ℝ≥0) * segmentScale h β r)⁻¹ : ℝ≥0) : ℝ) * (2 * √(LayerDecomposition.logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n)) :=
          mul_le_mul_of_nonneg_left hEstimate (NNReal.coe_nonneg _)
      _ ≤ PrimePowerApproximation.lowDigitSum sc 1 := hSumLe
  have hEqv : Eqv (primeFibreInterp h η β r k₀ w sc.n i P) := by
    intro g E hE
    rw [hNondegAll E hE, hNondegAll _ (hE.rename2 g), smul_comm g]
    refine congrArg (HSMul.hSMul ((((3 : ℕ) : ℝ≥0) * segmentScale h β r)⁻¹)) ?_
    unfold LayerDecomposition.interpolatedLayer
    rw [smul_projective_op]
    refine Admissibility.projective_op_congr _ (fun u _ => ?_) _
    simp only [MetricCone.box_zero]
    exact smul_node_eq_rename (w.sys P hSevenLeP) hCone3 g (hNondegAll2 E hE) (ℓ u)
  have hFieldMem : ZeroEstimates.IsDecreasingProfile sc.n (indicatorStep h η r k₀) := by
    unfold indicatorStep
    refine is_decreasing_profile_mono4 (WeightSystem.toBoundedStep_isBounded (k₀ := k₀) (k₁ := logTwoIndex η) ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩ h η) hrn
    · intro a b hab
      dsimp only
      split_ifs with hb ha
      · exact le_rfl
      · exact absurd ⟨lt_of_le_of_lt hab hb.1, hb.2⟩ ha
      · simp
      · exact le_rfl
    · split_ifs <;> simp
    · exact if_neg fun hh => absurd hh.1 (not_lt.2 hj)
    · split_ifs at hjk with hh
      · exact hh.2
      · exact absurd rfl hjk
  have hle : ∀ l j μ, shellAdjustedTable h η β r k₀ i l j μ ≤
      ((((3 : ℕ) : ℝ≥0) * segmentScale h β r) • fun _ : Fin (segmentDegree β r + 1) => indicatorStep h η r k₀) l j μ := by
    intro l j μ
    simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using ProfileComparison.interp_le_three_indicator hN i l j μ
  refine ⟨?_, ?_, hEqv, fun E hE => hEqv.perm_apply_eq_of_fixes_torsion hE⟩
  · intro E E' hIndep39
    simp only [nodeFrameSum_eq P hSevenLeP]
    exact key _ htBound hMUpper hPowerBound hMLower E E' hIndep39
  · intro E E' hIndep39
    have hZ' := hNondegAll2 E' (Locality.nondegenerate_snd_of_pair hIndep39)
    have hFlagEq : GradedFlag.nodeFrameSum (w := w) P sc.n (fun _ : Unit => fun _ => indicatorStep h η r k₀) E' (some 0) =
        (((3 : ℕ) : ℝ≥0) * segmentScale h β r)⁻¹ • nodeShellPoint (w.sys P hSevenLeP) sc.n
          ((((3 : ℕ) : ℝ≥0) * segmentScale h β r) • fun _ : Fin (segmentDegree β r + 1) => indicatorStep h η r k₀)
          (fun o l => E' o ((), l)) (some 0) := by
      rw [nodeFrameSum_eq P hSevenLeP, windowTerm_smul (w.sys P hSevenLeP) (fun _ => hFieldMem) _ hZ', smul_smul, inv_mul_cancel₀ hThreeMulNe,
        one_smul]
    simp only [hFlagEq]
    exact key _ (fun l => GridApproximation.RenamingEquivariance.is_decreasing_profile_smul hFieldMem _)
      (fun l j μ hμ => (hMUpper l j μ hμ).trans (hle l j μ)) (fun _ _ _ _ => rfl)
      (fun j μ hμ hj hc => (hMLower j μ hμ hj hc).trans (NNReal.coe_le_coe.2 (hle 0 j μ))) E E' hIndep39

end ZetaTheory.SieveParams.averagedWeightProfile
