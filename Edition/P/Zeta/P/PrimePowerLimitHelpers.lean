/- Reading edition
Proves two reals are equal when their distance is at most K/pᴰ for every D, and that
valuation-preserving automorphisms preserve norms.
-/

module
public import P.Zeta.T.ThreePointLimitScaling
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Zeta.G.GeometricLimitCompleteness
public import P.Auxiliary.G.GenericFibersOfProjectiveFiltrations
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.Auxiliary.F.FiltrationPairingAndOpposites
public import P.CoordinateModels.A.AuxiliaryTwistCancellationForSlopeBlocks

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.ThreePointExtension.DepthStep
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {N : GradingRep M}

theorem eq_of_abs_sub_le_div_prime_pow {a b K : ℝ} (h : ∀ D : ℕ, |a - b| ≤ K / (p : ℝ) ^ D) : a = b := by
  have lim := ZetaTheory.WittFrameConstruction.ControlledLimitLaws.tendsto_const_div_prime_pow p K
  have h0 : |a - b| ≤ 0 := ge_of_tendsto' lim h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

theorem norm_valPreservingAut_smul {L : Type*} [CompleteValuedLattice L] (e : ValPreservingAut L) (x : Filtration2 L) : norm2 (e • x) = norm2 x := by
  have h := ValPreservingAut.inner_smul_smul e x x
  rw [inner_self, inner_self] at h
  exact (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 h

theorem gram_constant_lift_eq_gram_scaled (law_basis_singleton_zero : ∀ a, N.up.extendedGroupLaw {a} = 0) (hUpFirstMomentZero : N.up.mean2 = 0) (hDownFirstMomentZero : N.down2.mean2 = 0)
    {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤) (hbot : ∀ a, A < a → y.step a = ⊥)
    {C : ℝ≥0} (hCPos5 : 0 < C)
    (hControlledApprox : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 → ∀ D : ℕ,
      AuxiliaryTheory.CoordinateModels.ControlledApprox ((projectiveLimit p (AuxiliaryTheory.CoordinateModels.threePoints p) (AuxiliaryTheory.CoordinateModels.threePointFun N.up (C⁻¹ • y) N.down2)).eval2 ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
        (unitAction2 (N.tor p D (ZetaTheory.WittFrameConstruction.inverseFrobeniusUnit2 D s))⁻¹ • C⁻¹ • y) (3 / (p : ℝ) ^ D)) :
    norm2 (projectiveLimit p (AuxiliaryTheory.CoordinateModels.threePoints p) (AuxiliaryTheory.CoordinateModels.threePointFun N.up (C⁻¹ • y) N.down2)) = norm2 (C⁻¹ • y) ∧
      pairing2 (ProjectiveFiltration.constantLift _ N.up) (projectiveLimit p (AuxiliaryTheory.CoordinateModels.threePoints p) (AuxiliaryTheory.CoordinateModels.threePointFun N.up (C⁻¹ • y) N.down2)) = pairing2 N.up (C⁻¹ • y) ∧
      pairing2 (ProjectiveFiltration.constantLift _ N.down2) (projectiveLimit p (AuxiliaryTheory.CoordinateModels.threePoints p) (AuxiliaryTheory.CoordinateModels.threePointFun N.up (C⁻¹ • y) N.down2)) = pairing2 N.down2 (C⁻¹ • y) := by
  classical
  set w : M.F := C⁻¹ • y with hw
  set h := projectiveLimit p (AuxiliaryTheory.CoordinateModels.threePoints p) (AuxiliaryTheory.CoordinateModels.threePointFun N.up w N.down2) with hh
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hPowPos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D := fun D => pow_pos (by linarith) D
  obtain ⟨m, -, hdist⟩ : ∃ m : ℝ, 0 ≤ m ∧ ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 → ∀ D : ℕ,
      dist (h.eval2 ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) (unitAction2 (N.tor p D (ZetaTheory.WittFrameConstruction.inverseFrobeniusUnit2 D s))⁻¹ • w)
        ≤ 3 / (p : ℝ) ^ D * m :=
    ⟨_, Real.sqrt_nonneg _, fun s hs D =>
      ZetaTheory.WittFrameConstruction.ControlledLimitLaws.dist_le_sqrt_of_rel_le (div_nonneg (by norm_num) (hPowPos D).le) (hControlledApprox s hs D)⟩
  have key : ∀ s : (PrimeFieldClosure p)ˣ, (s : PrimeFieldClosure p) ≠ 1 → ∀ z : M.F, N.CancelsOnSteps z →
      pairing2 z (h.eval2 ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) = pairing2 z w := by
    intro s hs z hz
    refine eq_of_abs_sub_le_div_prime_pow (p := p) (K := norm2 z * 3 * m) fun D => ?_
    have h1 := abs_inner_sub_le_norm_mul_dist z (h.eval2 ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
      (unitAction2 (N.tor p D (ZetaTheory.WittFrameConstruction.inverseFrobeniusUnit2 D s))⁻¹ • w)
    have h2 : pairing2 z (unitAction2 (N.tor p D (ZetaTheory.WittFrameConstruction.inverseFrobeniusUnit2 D s))⁻¹ • w) = pairing2 z w := by
      have := ValPreservingAut.inner_smul_smul (unitAction2 (N.tor p D (ZetaTheory.WittFrameConstruction.inverseFrobeniusUnit2 D s))⁻¹) z w
      rwa [PairedCoordinateShears.inv_tor_smul_eq_of_cancels hz] at this
    rw [h2] at h1
    calc |pairing2 z (h.eval2 ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))) - pairing2 z w|
        ≤ norm2 z * dist (h.eval2 ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)))
          (unitAction2 (N.tor p D (ZetaTheory.WittFrameConstruction.inverseFrobeniusUnit2 D s))⁻¹ • w) := h1
      _ ≤ norm2 z * (3 / (p : ℝ) ^ D * m) := mul_le_mul_of_nonneg_left (hdist s hs D) (normOf_nonneg z)
      _ = norm2 z * 3 * m / (p : ℝ) ^ D := by ring
  have hNormEq : norm2 h = norm2 w := by
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (PrimeFieldClosure p))
    have hCardNe2 : k ≠ 0 := fun e => hk (by simp [e])
    have hKCondition : k ≠ 1 := fun e => hk (by simp [e])
    have hs : ((Units.mk0 k hCardNe2 : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) ≠ 1 := by rw [Units.val_mk0]; exact hKCondition
    refine eq_of_abs_sub_le_div_prime_pow (p := p) (K := 3 * m) fun D => ?_
    rw [← ProjectiveFiltration.normFromZero_genericFiber h (((Units.mk0 k hCardNe2 : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)),
      ← norm_valPreservingAut_smul (unitAction2 (N.tor p D (ZetaTheory.WittFrameConstruction.inverseFrobeniusUnit2 D (Units.mk0 k hCardNe2)))⁻¹) w]
    calc _ ≤ dist _ _ := abs_dist_sub_le _ _ 0
      _ ≤ 3 / (p : ℝ) ^ D * m := hdist _ hs D
      _ = 3 * m / (p : ℝ) ^ D := by ring
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  have hip : ∀ z : M.F, N.CancelsOnSteps z → pairing2 (ProjectiveFiltration.constantLift _ z) h = pairing2 z w := by
    intro z hz
    have hfin : ({OnePoint.infty, ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p))} :
        Set (OnePoint (PrimeFieldClosure p))).Finite := Set.toFinite _
    have hT := ProjectiveFiltration.tendsto_gram_genericFiber (ProjectiveFiltration.constantLift _ z) h
    refine (tendsto_nhds_unique hT (tendsto_const_nhds.congr' ?_))
    · filter_upwards [hfin.compl_mem_cofinite] with s hs
      induction s using OnePoint.rec with
      | infty => simp at hs
      | coe k =>
        have hCardNe2 : k ≠ 0 := by rintro rfl; simp at hs
        have hKCondition : k ≠ 1 := by rintro rfl; simp at hs
        have hs1 : ((Units.mk0 k hCardNe2 : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) ≠ 1 := by rw [Units.val_mk0]; exact hKCondition
        have := key (Units.mk0 k hCardNe2) hs1 z hz
        rw [Units.val_mk0] at this
        rw [ProjectiveFiltration.genericFiber_constantLift]
        exact this.symm
  exact ⟨hNormEq, hip N.up (Filtration2.IsOpposite.compatible_left N.of_equiv2), hip N.down2 (Filtration2.IsOpposite.compatible_right N.of_equiv2)⟩

end ZetaTheory.ProjectiveLineShells.ThreePointExtension.DepthStep
