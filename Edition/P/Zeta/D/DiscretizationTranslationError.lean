/- Reading edition
Combines nondegeneracy and squared distance estimates with a Busemann continuity bound to
control replacement by the scaled auxiliary gathered sum after translation.
-/

module

public import P.Zeta.D.DiscretizationPartitionSums
public import P.Zeta.G.GatheredResidualTranslationEstimate
public import P.Zeta.B.BoxSumExpansionEstimates
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.A.AdjacentStepProfileDifferenceBounds
public import P.Zeta.S.SpectatorTupleCardinalityBound
public import P.Auxiliary.B.BoundedLevelsAndHeightEstimates
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.W.WeightedSupportSystemOrthogonality
public import P.ZeroEstimates.R.ReductionDefectsAndApproximation
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.F.FixedPolarOrthogonalDecomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ConstantChoice2

variable {E : ZeroDensityData2 L}

theorem fixed_by_stabilizer_of_determined_by {Γ Δ : Type} {Y : SampleDomain → Γ} {Z : SampleDomain → Δ} (h : determinedBy Y Z) {y : E.w.W.M.F} (hy : Invariant2 Y y) :
    Invariant2 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem le_of_sq_le_of_one_le {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) (hy : 1 ≤ y) : x ≤ y := by
  by_contra hc
  push_neg at hc
  have h1 : 1 < x := lt_of_le_of_lt hy hc
  nlinarith

theorem norm_box_le_add (x y : E.w.W.M.F) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have h := dist_box_eq_of_compatible x y (0 : E.w.W.M.F) 0
  have h0 : (0 : E.w.W.M.F) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem pairing_sub_centered_dist_le (E : ZeroDensityData2 L) (y x x' : E.w.W.M.F) :
    E.S.b y (E.S.nu2 x) - 2 * norm2 y * dist x.center2 x'.center2 ≤ E.S.b y (E.S.nu2 x') := by
  have h0 : E.S.stageFactor.volume3 (E.S.stageFactor.nu2 x) = 0 := (E.S.stageFactor.center_properties x x).2.1
  have hStageZero : E.S.stageFactor.volume3 (E.S.stageFactor.nu2 x') = 0 := (E.S.stageFactor.center_properties x' x').2.1
  have hd : dist (E.S.stageFactor.nu2 x) (E.S.stageFactor.nu2 x') ≤ dist x.center2 x'.center2 := (E.S.stageFactor.center_properties x x').1
  have hl := E.S.stageFactor.abs_pairing_sub_le_norm y h0 hStageZero
  have hy : 0 ≤ norm2 y := dist_nonneg
  have : 2 * norm2 y * dist (E.S.stageFactor.nu2 x) (E.S.stageFactor.nu2 x') ≤ 2 * norm2 y * dist x.center2 x'.center2 :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  have := (abs_le.mp hl).2
  show E.S.stageFactor.b y (E.S.stageFactor.nu2 x) - _ ≤ E.S.stageFactor.b y (E.S.stageFactor.nu2 x')
  linarith

theorem digit_eq_residual_digit_add_lift (F : E.DescentStepData) (j : Fin F.S.r) (ω : SampleDomain) :
    F.X.X' j ω = residualDigit F j ω + Local2.ModularCascade.castMod (F.S.N j) (F.X.U ω j) := by
  unfold residualDigit
  exact (sub_add_cancel _ _).symm

theorem nondegenerate_initial_copy (F : E.DescentStepData) : Uniform2 (F.X.X 0) := by
  have h := F.X.nondegenerate_prefix_suffix 0 (Nat.zero_le _)
  have h1 := Uniform2.toPaired (Uniform2.snd h)
  exact (nondegenerate_family_iff.1 h1).1 ⟨0, by omega⟩

theorem nondegenerate_derived_copy_family (F : E.DescentStepData) : Uniform2 fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  Uniform2.toPaired (F.X.nondegenerate_prefix_suffix F.S.r le_rfl)

theorem nondegenerate_residual_digit_pair (F : E.DescentStepData) : Uniform2 fun ω (j : Fin F.S.r) => (residualDigit F j ω, F.X.U ω j) := by
  have h := F.X.nondegenerate_prefix_suffix F.S.r le_rfl
  let e : ((i : Fin F.S.r) → ResidueVector E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → ResidueVector E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3) ≃
      ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N j) × ResidueVector E.w.D F.S.sizeBound3) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → ResidueVector E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - Local2.ModularCascade.castMod (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + Local2.ModularCascade.castMod (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : Uniform2 (pair2 (fun ω (j : Fin F.S.r) => (residualDigit F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    Locality.nondegenerate_comp_equiv h e
  exact Uniform2.toPaired h2

theorem reduction_dist_sq_le_step_error_sum : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    dist (F.u ⊞₂ differencePartitionSum F) (hU8 F ⊞₂ differencePartitionSum F) ^ 2 ≤
      (E.A : ℝ) ^ 2 * (8 * F.S.r * (10 * E.sc.T ^ 2) * (3 * (E.sc.e * E.sc.T ^ 2))) := by
  classical
  obtain ⟨c₁, h₁⟩ := dist_gather_with_residual_le (L := L)
  refine ⟨c₁ + 10, ?_⟩
  intro E hE F
  have hWithinBounds : E.withinBounds c₁ := hE.mono (by omega)
  obtain ⟨hcR, hZc, -⟩ := hE
  have hr := F.r_eq
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hTLarge8 : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hOneLeZ (by omega : c₁ + 10 ≠ 0)).trans hZc
  have hCardDLeT : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (Auxiliary28.AdjacentStep.card_d_le_z E).trans hZT
  have hBetaPos5 : 0 < E.g.β := E.g.betaPos
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [ZeroDensityData2.A, Real.coe_toNNReal _ (mul_nonneg hBetaPos5.le hZPos.le)]
  have hEAPos : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hc1 : 1 ≤ E.depth6 := le_trans (by omega) hcR
  have hGeTwo : 2 ≤ E.depth6 := le_trans (by omega) hcR
  have hm1 : 1 ≤ F.m' := F.hOneLeM6.trans F.mLeN
  have hShiftChainEach : ∀ j, ShiftChainCondition E.w E.sc E.depth6 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.hMPrimeLeN, E.g, E.width_params_exist, E.hAdmit, Auxiliary28.AdjacentStep.profile_on_grid F j⟩
  have hAdmissibleEach : ∀ i : Fin F.S.r, IsAdmissibleExtension E.w E.sc F.m' (F.S.N i) := fun i => F.adm i (by have := i.isLt; omega)
  have hSigmaNonneg : ∀ i : Fin F.S.r, 0 ≤ F.σ i := by
    intro i
    have h1 := F.hAnti2 (show (i : ℕ) ≤ F.r by have := i.isLt; omega)
    rw [F.shift_zero6 F.r le_rfl] at h1
    exact h1
  have hJointNondeg : Uniform2 fun ω (j : Fin F.S.r) => (residualDigit F j ω, F.X.U ω j) := nondegenerate_residual_digit_pair F
  have hNondegI : ∀ i : Fin F.S.r, Uniform2 fun ω => (residualDigit F i ω, F.X.U ω i) := fun i =>
    (nondegenerate_family_iff.1 hJointNondeg).1 i
  have hFstNondeg : ∀ i : Fin F.S.r, Uniform2 (residualDigit F i) := fun i => Uniform2.toPaired (hNondegI i)
  have hUNondeg : ∀ i : Fin F.S.r, Uniform2 fun ω => F.X.U ω i := fun i => Uniform2.snd (hNondegI i)
  have hUX' : ∀ i : Fin F.S.r, Uniform2 (F.X.X' i) := fun i =>
    (nondegenerate_family_iff.1 (nondegenerate_derived_copy_family F)).1 i
  have hXPrimeDetermined : ∀ i : Fin F.S.r, determinedBy (F.X.X' i) fun ω => (residualDigit F i ω, F.X.U ω i) := by
    intro i ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [digit_eq_residual_digit_add_lift F i ω, digit_eq_residual_digit_add_lift F i ω', h1, h2]
  set a : Fin F.S.r → E.w.W.M.F := fun i => E.ℛ.evalOrZero (F.e i) (F.S.N i) (F.X.X' i) with ha
  set a' : Fin F.S.r → E.w.W.M.F := fun i => E.ℛ.evalOrZero (F.e i) F.S.sizeBound3 (fun ω => F.X.U ω i) with ha'
  set s : Fin F.S.r → ℝ≥0 := fun i => (F.σ i / E.A).toNNReal with hs
  set b : Fin F.S.r → E.w.W.M.F := fun i => s i • partitionValue E.w.W (residualDigit F i) with hb
  set c : Fin F.S.r → E.w.W.M.F := fun i => a' i ⊞₂ b i with hc
  have haN : ∀ i, InFixedPolar (a i) := fun i => E.ℛ.outputNode (F.X.X' i) (hShiftChainEach i) (hAdmissibleEach i) (hUX' i)
  have hFixedPolar : ∀ i, InFixedPolar (a' i) := fun i => E.ℛ.outputNode _ (hShiftChainEach i) F.hUpperAdmissible (hUNondeg i)
  have hBInPolar : ∀ i, InFixedPolar (b i) := fun i => (polar_partitionElement (hFstNondeg i).1 : InFixedPolar (partitionValue E.w.W (residualDigit F i))).smul _
  have hCInPolar : ∀ i, InFixedPolar (c i) := fun i => (E.w.toExt.polar_weighted_box).2.1 _ _ (hFixedPolar i) (hBInPolar i)
  have haF : ∀ i, Invariant2 (fun ω => (residualDigit F i ω, F.X.U ω i)) (a i) := fun i =>
    fixed_by_stabilizer_of_determined_by (hXPrimeDetermined i) (E.ℛ.fix (F.X.X' i) (hShiftChainEach i) (hAdmissibleEach i) (hUX' i))
  have hAFixed : ∀ i, Invariant2 (fun ω => (residualDigit F i ω, F.X.U ω i)) (a' i) := fun i =>
    fixed_by_stabilizer_of_determined_by (fun ω ω' h => congrArg Prod.snd h) (E.ℛ.fix _ (hShiftChainEach i) F.hUpperAdmissible (hUNondeg i))
  have hbF : ∀ i, Invariant2 (fun ω => (residualDigit F i ω, F.X.U ω i)) (b i) := fun i =>
    (stabilizer_fixed_closed_subcone _).1.smul _ _ (fixed_by_stabilizer_of_determined_by (fun ω ω' h => congrArg Prod.fst h) (partitionElement_fixedByStabilizer (hFstNondeg i).1))
  have hcF : ∀ i, Invariant2 (fun ω => (residualDigit F i ω, F.X.U ω i)) (c i) := fun i =>
    (stabilizer_fixed_closed_subcone _).1.box _ (hAFixed i) _ (hbF i)
  have hOneLeTwoTSq : (1 : ℝ) ≤ 2 * E.sc.T ^ 2 := by nlinarith
  have hrd : ∀ i (q : ℕ) [NeZero q] (X : SampleDomain → ResidueVector E.w.D q), IsAdmissibleExtension E.w E.sc F.m' q → Uniform2 X →
      norm2 (E.ℛ.evalOrZero (F.e i) q X) ≤ 2 * E.sc.T ^ 2 := by
    intro i q _ X hq hX
    have h := ZetaTheory.RealizationSystem.norm_gather_sq_le2 E.ℛ hc1 hGeTwo (hShiftChainEach i) hq hX
    refine le_of_sq_le_of_one_le dist_nonneg (h.trans ?_) hOneLeTwoTSq
    nlinarith
  have hna : ∀ i, norm2 (a i) ≤ 10 * E.sc.T ^ 2 := fun i => (hrd i _ _ (hAdmissibleEach i) (hUX' i)).trans (by nlinarith)
  have hNormALe : ∀ i, norm2 (a' i) ≤ 2 * E.sc.T ^ 2 := fun i => hrd i _ _ F.hUpperAdmissible (hUNondeg i)
  have hnb : ∀ i, norm2 (b i) ≤ E.sc.T := by
    intro i
    have hq := (hAdmissibleEach i).2
    have hF := ZeroDensityData2.norm_partition_sq_eq_log_card E (residualDigit F i) (hFstNondeg i)
    have hcard : Real.log (Fintype.card (ResidueVector E.w.D (F.S.N i))) =
        (Fintype.card E.w.D : ℝ) * Real.log (F.S.N i) := by
      have : (Fintype.card (ResidueVector E.w.D (F.S.N i)) : ℝ) = ((F.S.N i : ℕ) : ℝ) ^ Fintype.card E.w.D := by
        simp [ResidueVector, Fintype.card_pi, ZMod.card]
      rw [this, Real.log_pow]
    have hNormPartLeT : norm2 (partitionValue E.w.W (residualDigit F i)) ≤ E.sc.T :=
      le_of_sq_le_of_one_le dist_nonneg (by rw [hF, hcard]; exact hq) hOneLeT5
    have hs1 : (s i : ℝ) ≤ 1 := by
      simp only [hs, Real.coe_toNNReal']
      refine max_le ?_ zero_le_one
      rw [div_le_one hEAPos, hA]
      exact F.sigma_le i
    show norm2 (s i • partitionValue E.w.W (residualDigit F i)) ≤ E.sc.T
    rw [MetricCone.normOf_smul]
    calc (s i : ℝ) * norm2 (partitionValue E.w.W (residualDigit F i)) ≤ 1 * E.sc.T :=
          mul_le_mul hs1 hNormPartLeT dist_nonneg zero_le_one
      _ = E.sc.T := one_mul _
  have hnc : ∀ i, norm2 (c i) ≤ 10 * E.sc.T ^ 2 := by
    intro i
    have h := norm_box_le_add (E := E) (a' i) (b i)
    have := hNormALe i
    have := hnb i
    show norm2 (a' i ⊞₂ b i) ≤ _
    nlinarith
  have hNormBLe : ∀ i, norm2 (b i) ≤ 10 * E.sc.T ^ 2 := fun i => (hnb i).trans (by nlinarith)
  have hd : ∀ i, dist (a i ⊞₂ b i) (c i) ≤ 3 * (E.sc.e * E.sc.T ^ 2) := fun i => h₁ E hWithinBounds F i
  have hd' : ∀ i, dist (a' i ⊞₂ b i) (c i) ≤ 0 := fun i => by simp [hc]
  have h1 := BoxExpansion.dist_box_sum_sq_le E.w (fun i ω => (residualDigit F i ω, F.X.U ω i)) hJointNondeg a b c
    (10 * E.sc.T ^ 2) (3 * (E.sc.e * E.sc.T ^ 2)) haN hBInPolar hCInPolar haF hbF hcF hna hNormBLe hnc hd
  have h2 := BoxExpansion.dist_box_sum_sq_le E.w (fun i ω => (residualDigit F i ω, F.X.U ω i)) hJointNondeg a' b c
    (10 * E.sc.T ^ 2) 0 hFixedPolar hBInPolar hCInPolar hAFixed hbF hcF (fun i => (hNormALe i).trans (by nlinarith)) hNormBLe hnc hd'
  rw [mul_zero] at h2
  have hDistSumZero : dist (coneSum Finset.univ a' ⊞₂ coneSum Finset.univ b) (coneSum Finset.univ c) = 0 := by
    have := sq_nonneg (dist (coneSum Finset.univ a' ⊞₂ coneSum Finset.univ b) (coneSum Finset.univ c))
    have h3 : dist (coneSum Finset.univ a' ⊞₂ coneSum Finset.univ b) (coneSum Finset.univ c) ^ 2 = 0 := le_antisymm h2 this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
  rw [Fintype.card_fin] at h1
  have hSigmaEqAS : ∀ i : Fin F.S.r, (F.σ i).toNNReal = E.A * s i := by
    intro i
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (hSigmaNonneg i), Real.coe_toNNReal _ (div_nonneg (hSigmaNonneg i) hEAPos.le)]
    field_simp
  have hτ : differencePartitionSum F = E.A • coneSum Finset.univ b := by
    rw [ZeroEstimates.smul_box_sum]
    unfold differencePartitionSum
    congr 1
    funext i
    rw [hSigmaEqAS i, ← smul_smul]
  have hu : F.u = E.A • coneSum Finset.univ a := rfl
  have hSmulBoxSumEq : hU8 F = E.A • coneSum Finset.univ a' := rfl
  have hX : F.u ⊞₂ differencePartitionSum F = E.A • (coneSum Finset.univ a ⊞₂ coneSum Finset.univ b) := by
    rw [hu, hτ, smul_box]
  have hX' : hU8 F ⊞₂ differencePartitionSum F = E.A • (coneSum Finset.univ a' ⊞₂ coneSum Finset.univ b) := by
    rw [hSmulBoxSumEq, hτ, smul_box]
  rw [hX, hX', MetricCone.dist_smul_smul2]
  have hDistTri := dist_triangle (coneSum Finset.univ a ⊞₂ coneSum Finset.univ b) (coneSum Finset.univ c)
    (coneSum Finset.univ a' ⊞₂ coneSum Finset.univ b)
  rw [dist_comm (coneSum Finset.univ c), hDistSumZero, add_zero] at hDistTri
  have h0 := dist_nonneg (x := coneSum Finset.univ a ⊞₂ coneSum Finset.univ b) (y := coneSum Finset.univ a' ⊞₂ coneSum Finset.univ b)
  have hsq : dist (coneSum Finset.univ a ⊞₂ coneSum Finset.univ b) (coneSum Finset.univ a' ⊞₂ coneSum Finset.univ b) ^ 2 ≤
      dist (coneSum Finset.univ a ⊞₂ coneSum Finset.univ b) (coneSum Finset.univ c) ^ 2 :=
    pow_le_pow_left₀ h0 hDistTri 2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (hsq.trans h1) (sq_nonneg _)

end ConstantChoice2

open ConstantChoice2 in
theorem pairing_sub_error_le_discretized_pairing (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      E.S.b F.B (E.S.nu2 (F.u ⊞₂ DiscretizationSteps.differencePartitionSum F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu2 (DiscretizationSteps.hU8 F ⊞₂ DiscretizationSteps.differencePartitionSum F)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := ConstantChoice2.reduction_dist_sq_le_step_error_sum (L := L)
  obtain ⟨c₂, h₂⟩ := ZeroDensityData2.norm_gather_sq_le (L := L)
  refine ⟨0, c₁ + c₂ + 2 * k + 10, ?_⟩
  intro E hE F _
  have hd := h₁ E (hE.mono (by omega)) F
  have hB := h₂ E (hE.mono (by omega)) F.m (F.S.N 0) (E.weight3 F.v) (F.X.X 0) F.initialSizeParams (nondegenerate_initial_copy F)
  obtain ⟨hcR, hZc, -⟩ := hE
  set x := F.u ⊞₂ DiscretizationSteps.differencePartitionSum F with hx
  set x' := DiscretizationSteps.hU8 F ⊞₂ DiscretizationSteps.differencePartitionSum F with hx'
  have hb := pairing_sub_centered_dist_le E F.B x x'
  have hDistCenteredLe : dist x.center2 x'.center2 ≤ dist x x' := AuxiliaryTheory.Filtration2.dist_truncation_le (ZeroEstimates.Field.FiltrationBounds3.unit_mass_eq_one E.w.toLocalExpansionData) x x'
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hTLarge8 : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ E.sc.T := by linarith
  have hETPos : (0 : ℝ) < E.sc.T := by linarith
  have hBetaPos5 : 0 < E.g.β := E.g.betaPos
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [ZeroDensityData2.A, Real.coe_toNNReal _ (mul_nonneg hBetaPos5.le hZPos.le)]
  have hZPowLeT : E.Z ^ (2 * k + 4) ≤ E.sc.T := (pow_le_pow_right₀ hOneLeZ (by omega)).trans hZc
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hOneLeZ (by omega)).trans hZPowLeT
  have hr : (F.S.r : ℝ) ≤ E.sc.T := by
    rw [F.r_eq]; exact ((Nat.cast_le.2 F.r_le).trans F.hMPrimeLeZ).trans hZT
  have he0 : 0 < E.sc.e := E.sc.tPowInvPos
  have he : E.sc.e * E.sc.T ^ 8 ≤ 1 := by
    have h1 : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
    have h2 : E.sc.T ^ 8 ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ hOneLeT5 (by omega)
    calc E.sc.e * E.sc.T ^ 8 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ E.depth6 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hNormBNonneg : 0 ≤ norm2 F.B := dist_nonneg
  have hnB : norm2 F.B ≤ E.Z := (pow_le_pow_iff_left₀ hNormBNonneg hZPos.le two_ne_zero).1 hB
  set D := dist x x' with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have hDSqLe : D ^ 2 ≤ (E.g.β * E.Z) ^ 2 * (240 * F.S.r * E.sc.e * E.sc.T ^ 4) := by
    calc D ^ 2 ≤ _ := hd
      _ = _ := by rw [hA]; ring
  have h2 : 2 * norm2 F.B * dist x.center2 x'.center2 ≤ 2 * E.Z * D := by
    have := mul_le_mul hnB hDistCenteredLe dist_nonneg hZPos.le
    nlinarith
  have hM : 960 * E.Z ^ (2 * k + 4) * F.S.r * E.sc.e * E.sc.T ^ 4 ≤ 1 := by
    have hTSqLarge : (960 : ℝ) ≤ E.sc.T ^ 2 := by nlinarith
    calc 960 * E.Z ^ (2 * k + 4) * F.S.r * E.sc.e * E.sc.T ^ 4 ≤
          E.sc.T ^ 2 * E.sc.T * E.sc.T * E.sc.e * E.sc.T ^ 4 := by gcongr
      _ = E.sc.e * E.sc.T ^ 8 := by ring
      _ ≤ 1 := he
  have h3 : 2 * E.Z * D ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    set w := (E.Z ^ k)⁻¹ with hw
    have hw0 : 0 < w := by positivity
    have hZPowWSqEqOne : (E.Z ^ k) ^ 2 * w ^ 2 = 1 := by
      rw [← mul_pow, hw, mul_inv_cancel₀ (by positivity), one_pow]
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
    calc (2 * E.Z * D) ^ 2 = 4 * E.Z ^ 2 * D ^ 2 := by ring
      _ ≤ 4 * E.Z ^ 2 * ((E.g.β * E.Z) ^ 2 * (240 * F.S.r * E.sc.e * E.sc.T ^ 4)) := by gcongr
      _ = E.g.β ^ 2 * (960 * ((E.Z ^ k) ^ 2 * E.Z ^ 4) * F.S.r * E.sc.e * E.sc.T ^ 4) * w ^ 2 := by
        linear_combination (-(960 * E.g.β ^ 2 * E.Z ^ 4 * F.S.r * E.sc.e * E.sc.T ^ 4)) * hZPowWSqEqOne
      _ ≤ E.g.β ^ 2 * 1 * w ^ 2 := by
        gcongr
        rw [show (E.Z ^ k) ^ 2 * E.Z ^ 4 = E.Z ^ (2 * k + 4) by ring]
        exact hM
      _ = (E.g.β * w) ^ 2 := by ring
  linarith

end ZetaTheory.ZeroDensityData2.DiscretizationSteps

end
