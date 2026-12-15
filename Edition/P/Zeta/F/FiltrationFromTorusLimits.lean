/- Reading edition
Constructs a finite degree filtration matching prescribed torus limits away from zero and
one, with explicit local pairings at zero and infinity and a degree bound.
-/

module
public import P.Zeta.T.ThreePointLimitScaling
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Zeta.T.ThreePointFiltrationExtension
public import P.Zeta.T.TruncationCompatibility
public import P.Zeta.G.GeometricLimitCompleteness
public import P.Auxiliary.S.SupportingFiltrationLimitsAndFrobenius
public import P.Auxiliary.G.GenericFibersOfProjectiveFiltrations
public import P.Auxiliary.F.FiltrationMetricCompletenessPart2
public import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
public import P.Auxiliary.F.FiltrationSupportAndDensity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone AuxiliaryTheory.LocalModels

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {N : GradingRep M}

private theorem dist_smul_val_preserving_aut {L : Type} [CompleteValuedLattice L] (e : ValPreservingAut L) (a b : Filtration2 L) :
    dist (e • a) (e • b) = dist a b := by
  have hsq : ∀ u v : Filtration2 L, dist u v ^ 2 = pairing2 u u + pairing2 v v - 2 * pairing2 u v := by
    intro u v
    simp only [pairing2, dist_self]
    ring
  have h2 : dist (e • a) (e • b) ^ 2 = dist a b ^ 2 := by
    rw [hsq, hsq, ValPreservingAut.inner_smul_smul, ValPreservingAut.inner_smul_smul, ValPreservingAut.inner_smul_smul]
  have := congrArg Real.sqrt h2
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at this

theorem exists_finite_filtration_extension (law_basis_singleton_zero : ∀ a, N.up.extendedGroupLaw {a} = 0) (hUpFirstMomentZero : N.up.mean2 = 0) (hDownFirstMomentZero : N.down2.mean2 = 0)
    {y : M.F} (hy : y.mean2 = 0) (hfp : PrimeEventualFamily N p fun _ (_ : Unit) => y) (x : PrimeFieldClosure p → M.F)
    (hx : ∀ s : (PrimeFieldClosure p)ˣ, ZetaTheory.WittFrameConstruction.IsControlledLimit p (fun D => unitAction2 (N.tor p D (ZetaTheory.WittFrameConstruction.inverseFrobeniusUnit2 D s))⁻¹ • y) (x s)) :
    ∃ ξ : FrobeniusProjectiveFiltration p M, ξ.HasFiniteDegree2 ∧
      (∀ s : PrimeFieldClosure p, s ≠ 0 → s ≠ 1 → ξ.eval2 (s : OnePoint (PrimeFieldClosure p)) = x s) ∧
      ProjectiveFiltration.localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) N.up ξ = -pairing2 N.down2 y ∧
      ProjectiveFiltration.localPairing OnePoint.infty N.down2 ξ = -pairing2 N.up y ∧
      ξ.degree4 ≤ -pairing2 N.up y - pairing2 N.down2 y := by
  classical
  haveI : CompleteSpace (FrobeniusProjectiveFiltration p M) := Filtration2.importedComplete
  obtain ⟨c, hc⟩ := hfp
  obtain ⟨D₀, hBeyondThreshold⟩ := eventually_atTop.1 hc
  have hA : ∀ n : ℕ, (0 : ℝ) ≤ ((n : ℝ≥0) : ℝ) := fun n => (n : ℝ≥0).2
  have hTruncateStepTop : ∀ n : ℕ, ∀ a, a < -((n : ℝ≥0) : ℝ) → (y.truncate2 n).step a = ⊤ := by
    intro n a ha
    rw [Filtration2.step_truncate, if_pos ha.le]
  have hTruncateStepBot : ∀ n : ℕ, ∀ a, ((n : ℝ≥0) : ℝ) < a → (y.truncate2 n).step a = ⊥ := by
    intro n a ha
    rw [Filtration2.step_truncate, if_neg (by linarith [hA n]), if_neg (not_le.2 ha)]
  have hTruncateSpec : ∀ n : ℕ, ∀ D, D₀ ≤ D → N.PrimeFiltrationFamily p D (max c 0) (y.truncate2 n) :=
    fun n D hD => ThreePointExtension.primeFiltration_truncate (hBeyondThreshold D hD ()) _
  choose ξ hfin exists_bound2 hZeroCase2 fiber_eq third_joint_of_generation_and_bounds using fun n : ℕ =>
    ThreePointExtension.exists_finiteDegree_projectiveFiltration law_basis_singleton_zero hUpFirstMomentZero hDownFirstMomentZero (hTruncateStepTop n) (hTruncateStepBot n) (hTruncateSpec n)
  have hNontrivialUnitSpec : ∀ (n : ℕ) (s : (PrimeFieldClosure p)ˣ), (s : PrimeFieldClosure p) ≠ 1 →
      (ξ n).eval2 ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = (x s).truncate2 n := by
    intro n s hs
    obtain ⟨K, hK⟩ := exists_bound2 n
    obtain ⟨c', hc'⟩ := hx s
    refine ZetaTheory.WittFrameConstruction.ControlledLimitLaws.eq_of_eventually_controlled_approx_div_pow p (c := |K| + |c'|) ?_
    filter_upwards [hc'] with D hD
    have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have h1 := (hK s hs D).mono (div_le_div_of_nonneg_right (le_abs_self K) hpos.le)
    rw [ThreePointExtension.unitAction_truncate_comm] at h1
    have h2 := ThreePointExtension.controlledApprox_truncate (div_nonneg (abs_nonneg c') hpos.le)
      (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le)) (n : ℝ≥0)
    rw [add_div]
    exact h1.trans h2
  have hTruncateDistLe : ∀ (n : ℕ) (s : (PrimeFieldClosure p)ˣ), dist ((x s).truncate2 n) (x s) ≤ dist y (y.truncate2 n) := by
    intro n s
    obtain ⟨c', hc'⟩ := hx s
    have lim : Tendsto (fun D : ℕ => dist y (y.truncate2 n) +
        2 * (|c'| / (p : ℝ) ^ D * √(AuxiliaryTheory.mass2 (M.Sub Unit)))) atTop (𝓝 (dist y (y.truncate2 n))) := by
      have := (((ZetaTheory.WittFrameConstruction.ControlledLimitLaws.tendsto_const_div_prime_pow p |c'|).mul_const
        (√(AuxiliaryTheory.mass2 (M.Sub Unit)))).const_mul 2).const_add (dist y (y.truncate2 n))
      simpa using this
    refine ge_of_tendsto lim ?_
    filter_upwards [hc'] with D hD
    have hpos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    set g := unitAction2 (N.tor p D (ZetaTheory.WittFrameConstruction.inverseFrobeniusUnit2 D s))⁻¹ with hg
    have hd : dist (g • y) (x s) ≤ |c'| / (p : ℝ) ^ D * √(AuxiliaryTheory.mass2 (M.Sub Unit)) :=
      ZetaTheory.WittFrameConstruction.ControlledLimitLaws.dist_le_sqrt_of_rel_le (div_nonneg (abs_nonneg c') hpos.le)
        (hD.mono (div_le_div_of_nonneg_right (le_abs_self c') hpos.le))
    have e1 : dist ((x s).truncate2 n) ((g • y).truncate2 n) ≤ dist (x s) (g • y) := by
      simpa using (Filtration2.lipschitz_truncate (n : ℝ≥0)).dist_le_mul (x s) (g • y)
    have e2 : (g • y).truncate2 n = g • (y.truncate2 n) := (ThreePointExtension.unitAction_truncate_comm _ _ _).symm
    have hSmulTruncateDist : dist ((g • y).truncate2 n) (g • y) = dist y (y.truncate2 n) := by
      rw [e2, dist_smul_val_preserving_aut, dist_comm]
    have t := dist_triangle4 ((x s).truncate2 n) ((g • y).truncate2 n) (g • y) (x s)
    have hDistComm := dist_comm (x s) (g • y)
    linarith
  set e : ℕ → ℝ := fun n => dist y (y.truncate2 n) with he
  have he0 : Tendsto e atTop (𝓝 0) := Filtration2.tendsto_dist_truncate y
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) :=
    Infinite.of_injective (fun a : PrimeFieldClosure p => (a : OnePoint (PrimeFieldClosure p))) OnePoint.coe_injective
  have hEventuallyNontrivialUnit : ∀ᶠ s : OnePoint (PrimeFieldClosure p) in cofinite,
      ∃ u : (PrimeFieldClosure p)ˣ, (u : PrimeFieldClosure p) ≠ 1 ∧ s = ((u : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    have hfin : ({((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), OnePoint.infty} :
        Set (OnePoint (PrimeFieldClosure p))).Finite := Set.toFinite _
    rw [Filter.eventually_cofinite]
    refine hfin.subset ?_
    intro s hs
    simp only [Set.mem_setOf_eq] at hs
    induction s using OnePoint.rec with
    | infty => simp
    | coe a =>
      by_contra hNonzero
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hNonzero
      obtain ⟨h0, h1, -⟩ := hNonzero
      have hANeZero : a ≠ 0 := fun h => h0 (by rw [h])
      have hANeOne : a ≠ 1 := fun h => h1 (by rw [h])
      exact hs ⟨Units.mk0 a hANeZero, hANeOne, rfl⟩
  have hdist : ∀ n m, dist (ξ n) (ξ m) ≤ e n + e m := by
    intro n m
    have key : ∀ a b : M.F, norm2 a ^ 2 + norm2 b ^ 2 - 2 * pairing2 a b = dist a b ^ 2 := by
      intro a b
      simp only [pairing2]
      ring
    have lim : Tendsto (fun s => norm2 (ξ n) ^ 2 + norm2 (ξ m) ^ 2 - 2 * pairing2 ((ξ n).eval2 s) ((ξ m).eval2 s))
        cofinite (𝓝 (dist (ξ n) (ξ m) ^ 2)) := by
      have := ((ProjectiveFiltration.tendsto_gram_genericFiber (ξ n) (ξ m)).const_mul 2).const_sub (norm2 (ξ n) ^ 2 + norm2 (ξ m) ^ 2)
      convert this using 2
      simp only [pairing2]
      ring
    have hb : ∀ᶠ s in cofinite,
        norm2 (ξ n) ^ 2 + norm2 (ξ m) ^ 2 - 2 * pairing2 ((ξ n).eval2 s) ((ξ m).eval2 s) ≤ (e n + e m) ^ 2 := by
      filter_upwards [hEventuallyNontrivialUnit] with s hs
      obtain ⟨u, hu, rfl⟩ := hs
      rw [← ProjectiveFiltration.normFromZero_genericFiber (ξ n) ((u : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)),
        ← ProjectiveFiltration.normFromZero_genericFiber (ξ m) ((u : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)), hNontrivialUnitSpec n u hu, hNontrivialUnitSpec m u hu, key]
      have t := dist_triangle ((x u).truncate2 n) (x u) ((x u).truncate2 m)
      have h1 := hTruncateDistLe n u
      have h2 := hTruncateDistLe m u
      have h3 := dist_comm (x (u : PrimeFieldClosure p)) ((x u).truncate2 m)
      have h4 : dist ((x u).truncate2 n) ((x u).truncate2 m) ≤ e n + e m := by
        simp only [he]
        linarith
      gcongr
    have := le_of_tendsto lim hb
    have hEnNonneg : 0 ≤ e n := dist_nonneg
    have hem : 0 ≤ e m := dist_nonneg
    nlinarith [dist_nonneg (x := ξ n) (y := ξ m)]
  have hXiCauchy : CauchySeq ξ := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨errorThreshold, hErrorLtHalf⟩ := eventually_atTop.1 (he0.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨errorThreshold, fun m hm n hn => ?_⟩
    have := hdist m n
    linarith [hErrorLtHalf m hm, hErrorLtHalf n hn]
  obtain ⟨xiLimit, hlim⟩ := cauchySeq_tendsto_of_complete hXiCauchy
  have hTruncateTendsto : Tendsto (fun n : ℕ => y.truncate2 n) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_comm] using Filtration2.tendsto_dist_truncate y)
  have hGenericFiberEq2 : ∀ s : PrimeFieldClosure p, s ≠ 0 → s ≠ 1 → xiLimit.eval2 (s : OnePoint (PrimeFieldClosure p)) = x s := by
    intro s h0 h1
    have hA' : Tendsto (fun n => (ξ n).eval2 (s : OnePoint (PrimeFieldClosure p))) atTop (𝓝 (xiLimit.eval2 s)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => ProjectiveFiltration.dist_genericFiber_le (ξ n) xiLimit _)
        (tendsto_iff_dist_tendsto_zero.1 hlim)
    have hB : Tendsto (fun n => (ξ n).eval2 (s : OnePoint (PrimeFieldClosure p))) atTop (𝓝 (x s)) := by
      have hXiFiberEq : ∀ n, (ξ n).eval2 (s : OnePoint (PrimeFieldClosure p)) = (x s).truncate2 n :=
        fun n => hNontrivialUnitSpec n (Units.mk0 s h0) h1
      simp_rw [hXiFiberEq]
      exact tendsto_iff_dist_tendsto_zero.2 (by simpa [dist_comm] using Filtration2.tendsto_dist_truncate (x s))
    exact tendsto_nhds_unique hA' hB
  have hc0 : ProjectiveFiltration.localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) N.up xiLimit = -pairing2 N.down2 y := by
    have h1 := FrobeniusTheory.tendsto_localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) (tendsto_const_nhds (x := N.up)) hlim
    have h2 : Tendsto (fun n => ProjectiveFiltration.localPairing ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) N.up (ξ n)) atTop
        (𝓝 (-pairing2 N.down2 y)) := by
      simp_rw [hZeroCase2]
      exact (FrobeniusTheory.tendsto_scaled_inner tendsto_const_nhds hTruncateTendsto).neg
    exact tendsto_nhds_unique h1 h2
  have hInftyEqNegGram : ProjectiveFiltration.localPairing OnePoint.infty N.down2 xiLimit = -pairing2 N.up y := by
    have h1 := FrobeniusTheory.tendsto_localPairing OnePoint.infty (tendsto_const_nhds (x := N.down2)) hlim
    have h2 : Tendsto (fun n => ProjectiveFiltration.localPairing OnePoint.infty N.down2 (ξ n)) atTop (𝓝 (-pairing2 N.up y)) := by
      simp_rw [fiber_eq]
      exact (FrobeniusTheory.tendsto_scaled_inner tendsto_const_nhds hTruncateTendsto).neg
    exact tendsto_nhds_unique h1 h2
  have hb : Tendsto (fun n : ℕ => -pairing2 N.up (y.truncate2 n) - pairing2 N.down2 (y.truncate2 n)) atTop
      (𝓝 (-pairing2 N.up y - pairing2 N.down2 y)) :=
    (FrobeniusTheory.tendsto_scaled_inner tendsto_const_nhds hTruncateTendsto).neg.sub
      (FrobeniusTheory.tendsto_scaled_inner tendsto_const_nhds hTruncateTendsto)
  have hB : 0 ≤ -pairing2 N.up y - pairing2 N.down2 y :=
    ge_of_tendsto' hb fun n => le_trans ENNReal.toReal_nonneg (third_joint_of_generation_and_bounds n)
  have hXiGramBound : ∀ n, (ξ n).extendedDegree ≤ ENNReal.ofReal (-pairing2 N.up (y.truncate2 n) - pairing2 N.down2 (y.truncate2 n)) := by
    intro n
    rw [← ENNReal.ofReal_toReal (hfin n)]
    exact ENNReal.ofReal_le_ofReal (third_joint_of_generation_and_bounds n)
  have hle : xiLimit.extendedDegree ≤ ENNReal.ofReal (-pairing2 N.up y - pairing2 N.down2 y) := by
    refine (ProjectiveFiltration.extendedDegree_le_liminf xiLimit ξ hlim).trans ?_
    rw [← (ENNReal.tendsto_ofReal hb).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hXiGramBound)
  have hLimitFinite : xiLimit.HasFiniteDegree2 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hDegreeLeNegGram : xiLimit.degree4 ≤ -pairing2 N.up y - pairing2 N.down2 y := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal hB] at this
  exact ⟨xiLimit, hLimitFinite, hGenericFiberEq2, hc0, hInftyEqNegGram, hDegreeLeNegGram⟩

end ZetaTheory.ProjectiveLineShells
