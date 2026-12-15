/- Reading edition
Defines the upper ray retraction from a closed lattice point and proves rebasing formulas
for heights and Busemann values, continuity, closedness of the image and preservation of
volume.
-/

module
public import P.Zeta.R.RebasedAndComposedFrobeniusLifts
public import P.PrimeCoordinates.E.EvaluationTransferPenalizedEnergy
public import P.Zeta.F.FiltrationStepMeasurability
public import P.Zeta.U.UniformBoundForShiftedFiltrationImages
public import P.Zeta.C.ClosednessOfUniformLatticeBounds
public import P.Auxiliary.F.FiltrationDiscretizationEstimates
public import P.PrimeCoordinates.B.BoundedFiltrationsDiscretizationAndIntegrals

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓)

open Classical in
def upperRay (n : B.T.toMeasuredLattice.X) (z : M.F) : B.T.toMeasuredLattice.X :=
  if h : IsBoundedLattice B.T n.pt.1 then translateWitt h ((B.absorb_shift n.pt.1 h).stageFactor.nu2 z) else n

variable {B} {n : B.T.toMeasuredLattice.X}

theorem upperRay_of_closed (h : IsBoundedLattice B.T n.pt.1) (z : M.F) :
    upperRay B n z = translateWitt h ((B.absorb_shift n.pt.1 h).stageFactor.nu2 z) := by
  unfold upperRay
  rw [dif_pos h]

theorem volume_symm_eq_zero (h : IsBoundedLattice B.T n.pt.1) (hn : B.stageFactor.volume3 n = 0) {m : B.T.toMeasuredLattice.X}
    (hm : B.stageFactor.volume3 m = 0) : (B.absorb_shift n.pt.1 h).stageFactor.volume3 ((translateWitt h).symm m) = 0 := by
  have h1 := Closed2.rebase_volume h ((translateWitt h).symm m).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toMeasuredLattice.volume3 ((translateWitt h).symm m).pt.1 = B.T.toMeasuredLattice.volume3 m.pt.1 :=
    congrArg B.T.toMeasuredLattice.volume3 (rebaseIsometry_symm_apply_pt h m)
  have h3 : B.T.toMeasuredLattice.volume3 m.pt.1 = 0 := hm
  have h4 : B.T.toMeasuredLattice.volume3 n.pt.1 = 0 := hn
  show (B.T.absorb_shift n.pt.1 h).toMeasuredLattice.volume3 ((translateWitt h).symm m).pt.1 = 0
  linarith

theorem heightAt_rebase (h : IsBoundedLattice B.T n.pt.1) (S : M.Sub Unit) (m : B.T.toMeasuredLattice.X) :
    (B.absorb_shift n.pt.1 h).stageFactor.T.heightAt ((B.absorb_shift n.pt.1 h).stageFactor.placeImage S) ((translateWitt h).symm m).pt.1 =
      B.stageFactor.T.heightAt (B.stageFactor.placeImage S) m.pt.1 - B.stageFactor.T.heightAt (B.stageFactor.placeImage S) n.pt.1 := by
  have e := heightAt_rebaseSub h (B.pure2 S).1 m.pt.2
  have e2 : ((translateWitt h).symm m).pt.1 = m.pt.1 := rebaseIsometry_symm_apply_pt h m
  rw [e2]
  exact e

theorem continuous_b_of_volume_zero (v : IndexSet (M.Sub Unit)) {k : v.T.toMeasuredLattice.X} (hk : v.volume3 k = 0) :
    Continuous fun y : M.F => v.b y k := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨2 * dist k ImportedChain.o, by positivity⟩)
    fun y y' => ?_).continuous
  have l := (v.center_properties y y').2.2.2.2 k ImportedChain.o hk v.height_origin
  rw [v.busemann_origin, v.busemann_origin, sub_self, sub_zero] at l
  have hDistBound21 := Filtration2.dist_truncation_le2 v.mass_eq_one y y'
  rw [Real.dist_eq]
  show |v.b y k - v.b y' k| ≤ 2 * dist k ImportedChain.o * dist y y'
  calc |v.b y k - v.b y' k| ≤ dist y.center2 y'.center2 * dist k ImportedChain.o := l
    _ ≤ (2 * dist y y') * dist k ImportedChain.o := mul_le_mul_of_nonneg_right hDistBound21 dist_nonneg
    _ = 2 * dist k ImportedChain.o * dist y y' := by ring

theorem b_rebase_eq_sub (h : IsBoundedLattice B.T n.pt.1) (hn : B.stageFactor.volume3 n = 0) (y : M.F) {m : B.T.toMeasuredLattice.X}
    (hm : B.stageFactor.volume3 m = 0) :
    (B.absorb_shift n.pt.1 h).stageFactor.b y ((translateWitt h).symm m) = B.stageFactor.b y m - B.stageFactor.b y n := by
  have hm' := volume_symm_eq_zero h hn hm
  have hfin : ∀ y : M.F, (Set.range y.step).Finite →
      (B.absorb_shift n.pt.1 h).stageFactor.b y ((translateWitt h).symm m) = B.stageFactor.b y m - B.stageFactor.b y n := by
    intro y hy
    rw [IndexSet.busemann_eq_integral _ y hy _ hm', IndexSet.busemann_eq_integral _ y hy _ hm,
      IndexSet.busemann_eq_integral _ y hy _ hn, ← MeasureTheory.integral_sub
        (StepMeasurability.integrable_heightAt_frobeniusLift_step _ hy hm) (StepMeasurability.integrable_heightAt_frobeniusLift_step _ hy hn)]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun β =>
      heightAt_rebase h (y.step β) m)
  have key := Continuous.ext_on Filtration2.dense_finite_step_range (continuous_b_of_volume_zero _ hm')
    ((continuous_b_of_volume_zero _ hm).sub (continuous_b_of_volume_zero _ hn)) fun y hy => hfin y hy
  exact congrFun key y

theorem tendsto_upperRay_discretize (h : IsBoundedLattice B.T n.pt.1) (z : M.F) (hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k : ℕ => translateWitt h ((B.absorb_shift n.pt.1 h).stageFactor.nu2 (z.discretize (1 / ((k : ℝ) + 1)) 0 (hδ k))))
      atTop (𝓝 (translateWitt h ((B.absorb_shift n.pt.1 h).stageFactor.nu2 z))) := by
  have hValUnit : mass2 (M.Sub Unit) = 1 := B.stageFactor.mass_eq_one
  have hc : Tendsto (fun k : ℕ => (B.absorb_shift n.pt.1 h).stageFactor.nu2 (z.discretize (1 / ((k : ℝ) + 1)) 0 (hδ k)))
      atTop (𝓝 ((B.absorb_shift n.pt.1 h).stageFactor.nu2 z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) (fun k => dist_nonneg)
      (fun k => ?_) ?_
    · have l1 := ((B.absorb_shift n.pt.1 h).stageFactor.center_properties (z.discretize (1 / ((k : ℝ) + 1)) 0 (hδ k)) z).1
      have hDistBound21 := Filtration2.dist_truncation_le2 B.stageFactor.mass_eq_one (z.discretize (1 / ((k : ℝ) + 1)) 0 (hδ k)) z
      have hDistBound := Filtration2.dist_discretize_le (θ := 0) (hδ k) z
      rw [hValUnit, Real.sqrt_one, mul_one, dist_comm] at hDistBound
      linarith
    · have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      rwa [mul_zero] at this
  exact ((translateWitt h).continuous.tendsto _).comp hc

theorem upperRay_closed (h : IsBoundedLattice B.T n.pt.1) {z : M.F} {a : ℝ} (hz : IsBoundedBy z a) :
    IsBoundedLattice B.T (upperRay B n z).pt.1 := by
  rw [upperRay_of_closed h]
  obtain ⟨φ, hφ⟩ := ShiftedImageBounds.exists_uniform_shifted_image_bound B h (a + 1)
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hδ1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hb := LatticeBoundLimits.bounded_of_tendsto (tendsto_upperRay_discretize h z hδ) fun k =>
    (congrArg (fun p => B.T.Bounded2 p φ) (rebaseIsometry_apply_pt h _)).mpr
      (hφ _ (IsBoundedBy.finite_range_discretize hz (hδ k))
        (IsBoundedBy.of_radius_le (IsBoundedBy.discretize hz (hδ k)) (by linarith [hδ1 k])))
  exact ⟨(translateWitt h ((B.absorb_shift n.pt.1 h).stageFactor.nu2 z)).pt.2, φ, hb⟩

theorem volume_upperRay (h : IsBoundedLattice B.T n.pt.1) (z : M.F) : B.stageFactor.volume3 (upperRay B n z) = B.stageFactor.volume3 n := by
  rw [upperRay_of_closed h]
  have h0 : (B.T.absorb_shift n.pt.1 h).toMeasuredLattice.volume3 ((B.absorb_shift n.pt.1 h).stageFactor.nu2 z).pt.1 = 0 :=
    ((B.absorb_shift n.pt.1 h).stageFactor.center_properties z z).2.1
  have h1 := Closed2.rebase_volume h ((B.absorb_shift n.pt.1 h).stageFactor.nu2 z).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toMeasuredLattice.volume3 (translateWitt h ((B.absorb_shift n.pt.1 h).stageFactor.nu2 z)).pt.1 =
      B.T.toMeasuredLattice.volume3 ((B.absorb_shift n.pt.1 h).stageFactor.nu2 z).pt.1 :=
    congrArg B.T.toMeasuredLattice.volume3 (rebaseIsometry_apply_pt h _)
  show B.T.toMeasuredLattice.volume3 (translateWitt h ((B.absorb_shift n.pt.1 h).stageFactor.nu2 z)).pt.1 = B.T.toMeasuredLattice.volume3 n.pt.1
  linarith

end ZetaTheory.ScalarExtensionEquiv
