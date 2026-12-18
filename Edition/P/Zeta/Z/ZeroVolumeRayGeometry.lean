/- Reading edition
Builds a Busemann ray system on zero volume points from bounded base points. It proves
distance estimates, Busemann pairing bounds, homogeneity, and concavity along rays.
Names to read with care: `baseSubmodule` is the set of bounded zero volume points, not
a submodule, `mapZero2` and `volume3` carry meaningless suffixes, `translateWitt` is
the rebasing isometry with no Witt construction, and the `ScalarExtensionEquiv`
namespace states no scalar extension equivalence.
-/

module

public import P.Zeta.L.LubPointRetractionContraction
public import P.Zeta.B.BusemannSystemStructure

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓)

def zeroVolumePoints : Set B.T.toMeasuredLattice.X := {m | B.stageFactor.volume3 m = 0}

def boundedZeroVolumePoints : Set B.T.toMeasuredLattice.X := {n | B.stageFactor.volume3 n = 0 ∧ IsBoundedLattice B.T n.pt.1}

variable {B}

namespace ZeroVolumeRays

theorem volume_symm_eq_zero {n : B.T.toMeasuredLattice.X} (h : IsBoundedLattice B.T n.pt.1) (hn : B.stageFactor.volume3 n = 0)
    {m : B.T.toMeasuredLattice.X} (hm : B.stageFactor.volume3 m = 0) :
    (B.absorb_shift n.pt.1 h).stageFactor.volume3 ((translateWitt h).symm m) = 0 := by
  have h1 := Closed2.rebase_volume h ((translateWitt h).symm m).pt.2
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  have h2 : B.T.toMeasuredLattice.volume3 ((translateWitt h).symm m).pt.1 = B.T.toMeasuredLattice.volume3 m.pt.1 :=
    congrArg B.T.toMeasuredLattice.volume3 (rebaseIsometry_symm_apply_pt h m)
  have h3 : B.T.toMeasuredLattice.volume3 m.pt.1 = 0 := hm
  have h4 : B.T.toMeasuredLattice.volume3 n.pt.1 = 0 := hn
  show (B.T.absorb_shift n.pt.1 h).toMeasuredLattice.volume3 ((translateWitt h).symm m).pt.1 = 0
  linarith

theorem translate_origin {n : B.T.toMeasuredLattice.X} (h : IsBoundedLattice B.T n.pt.1) : translateWitt h ImportedChain.o = n :=
  ImportedChain.ext (Subtype.ext (rebaseIsometry_base_pt h))

theorem centered_eq_of_firstMoment_zero {z : M.F} (hz : HasZeroFirstMoment z) : z.center2 = z := by
  unfold Filtration2.center2
  rw [show z.mean2 = 0 from hz, neg_zero, Filtration2.translate_zero]

theorem interp_eq_of_dist_eq {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X] {x y p : X} {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : dist p x = t * dist x y) (hy : dist p y = (1 - t) * dist x y) :
    CompleteCATZeroSpace.interp x y t = p := by
  have hc := CompleteCATZeroSpace.dist_sq_interp_le x y p ht
  rw [hx, hy] at hc
  have e : (1 - t) * (t * dist x y) ^ 2 + t * ((1 - t) * dist x y) ^ 2 - t * (1 - t) * dist x y ^ 2 = 0 := by
    ring
  rw [e] at hc
  have h0 : dist p (CompleteCATZeroSpace.interp x y t) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm hc (sq_nonneg _))
  exact (dist_eq_zero.1 h0).symm

theorem dist_translateWitt_base {n : B.T.toMeasuredLattice.X} (h : IsBoundedLattice B.T n.pt.1) (x : (B.T.absorb_shift n.pt.1 h).toMeasuredLattice.X) :
    dist (translateWitt h x) n = dist x ImportedChain.o := by
  have l := (translateWitt h).dist_eq x ImportedChain.o
  rwa [translate_origin h] at l

end ZeroVolumeRays

theorem upper_ray_zero {n : B.T.toMeasuredLattice.X} (hn : n ∈ boundedZeroVolumePoints B) : upperRay B n 0 = n := by
  rw [upperRay_of_closed hn.2, IndexSet.center_zero]
  exact ZeroVolumeRays.translate_origin hn.2

theorem upperRay_dist_le {n : B.T.toMeasuredLattice.X} (hn : n ∈ boundedZeroVolumePoints B) {z z' : M.F} (hz : HasZeroFirstMoment z)
    (hz' : HasZeroFirstMoment z') : dist (upperRay B n z) (upperRay B n z') ≤ dist z z' := by
  rw [upperRay_of_closed hn.2, upperRay_of_closed hn.2]
  refine ((translateWitt hn.2).dist_eq _ _).le.trans ?_
  have l := ((B.absorb_shift n.pt.1 hn.2).stageFactor.center_properties z z').1
  rw [ZeroVolumeRays.centered_eq_of_firstMoment_zero hz, ZeroVolumeRays.centered_eq_of_firstMoment_zero hz'] at l
  exact l

theorem dist_upperRay_base {n : B.T.toMeasuredLattice.X} (hn : n ∈ boundedZeroVolumePoints B) {z : M.F} (hz : HasZeroFirstMoment z) :
    dist (upperRay B n z) n = norm2 z := by
  rw [upperRay_of_closed hn.2]
  exact (ZeroVolumeRays.dist_translateWitt_base hn.2 _).trans
    (((B.absorb_shift n.pt.1 hn.2).stageFactor.dist_center_origin z).trans (by rw [ZeroVolumeRays.centered_eq_of_firstMoment_zero hz]))

theorem b_add_gram_le_b_upper_ray {n : B.T.toMeasuredLattice.X} (hn : n ∈ boundedZeroVolumePoints B) {y z : M.F} (hy : HasZeroFirstMoment y)
    (hz : HasZeroFirstMoment z) : B.stageFactor.b y n + pairing2 y z ≤ B.stageFactor.b y (upperRay B n z) := by
  have hm : B.stageFactor.volume3 (upperRay B n z) = 0 := (volume_upperRay hn.2 z).trans hn.1
  have e1 := b_rebase_eq_sub hn.2 hn.1 y hm
  have hUpperRayEq : (translateWitt hn.2).symm (upperRay B n z) = (B.absorb_shift n.pt.1 hn.2).stageFactor.nu2 z := by
    rw [upperRay_of_closed hn.2]
    exact (translateWitt hn.2).symm_apply_apply _
  rw [hUpperRayEq] at e1
  have e2 := ((B.absorb_shift n.pt.1 hn.2).stageFactor.inner_le_busemann y z).1
  rw [ZeroVolumeRays.centered_eq_of_firstMoment_zero hy, ZeroVolumeRays.centered_eq_of_firstMoment_zero hz] at e2
  linarith

theorem dist_sq_upperRay_le {n : B.T.toMeasuredLattice.X} (hn : n ∈ boundedZeroVolumePoints B) {m : B.T.toMeasuredLattice.X}
    (hm : m ∈ zeroVolumePoints B) {y : M.F} (hy : HasZeroFirstMoment y) :
    dist m (upperRay B n y) ^ 2 ≤ dist m n ^ 2 + norm2 y ^ 2 - 2 * (B.stageFactor.b y m - B.stageFactor.b y n) := by
  have hm0 : B.stageFactor.volume3 m = 0 := hm
  have hm' := ZeroVolumeRays.volume_symm_eq_zero hn.2 hn.1 hm0
  have e1 := b_rebase_eq_sub hn.2 hn.1 y hm0
  have e2 := ((B.absorb_shift n.pt.1 hn.2).stageFactor.inner_le_busemann y y).2 _ hm'
  rw [ZeroVolumeRays.centered_eq_of_firstMoment_zero hy, e1] at e2
  have d1 : dist m (upperRay B n y) = dist ((translateWitt hn.2).symm m) ((B.absorb_shift n.pt.1 hn.2).stageFactor.nu2 y) := by
    rw [upperRay_of_closed hn.2]
    calc dist m (translateWitt hn.2 ((B.absorb_shift n.pt.1 hn.2).stageFactor.nu2 y))
        = dist (translateWitt hn.2 ((translateWitt hn.2).symm m)) (translateWitt hn.2 ((B.absorb_shift n.pt.1 hn.2).stageFactor.nu2 y)) := by
          rw [(translateWitt hn.2).apply_symm_apply]
      _ = _ := (translateWitt hn.2).dist_eq _ _
  have d2 : dist m n = dist ((translateWitt hn.2).symm m) ImportedChain.o := by
    have l := ZeroVolumeRays.dist_translateWitt_base hn.2 ((translateWitt hn.2).symm m)
    rwa [(translateWitt hn.2).apply_symm_apply] at l
  rw [d1, d2]
  exact e2

theorem busemann_sub_sub_abs_le {m m' : B.T.toMeasuredLattice.X} (hm : m ∈ zeroVolumePoints B) (hm' : m' ∈ zeroVolumePoints B)
    {y y' : M.F} (hy : HasZeroFirstMoment y) (hy' : HasZeroFirstMoment y') :
    |(B.stageFactor.b y m - B.stageFactor.b y' m) - (B.stageFactor.b y m' - B.stageFactor.b y' m')| ≤ dist y y' * dist m m' := by
  have l := (B.stageFactor.center_properties y y').2.2.2.2 m m' hm hm'
  rwa [ZeroVolumeRays.centered_eq_of_firstMoment_zero hy, ZeroVolumeRays.centered_eq_of_firstMoment_zero hy'] at l

theorem busemann_zero {m : B.T.toMeasuredLattice.X} (hm : m ∈ zeroVolumePoints B) : B.stageFactor.b 0 m = 0 := by
  have l := B.stageFactor.busemann_smul_shift 0 0 0 m
  rw [Filtration2.translate_zero, MetricCone.zero_smul', NNReal.coe_zero, zero_mul] at l
  exact l

theorem busemann_smul {m : B.T.toMeasuredLattice.X} (hm : m ∈ zeroVolumePoints B) (ξ : ℝ≥0) {y : M.F}
    (hy : HasZeroFirstMoment y) : B.stageFactor.b (ξ • y) m = ξ * B.stageFactor.b y m := by
  have l := B.stageFactor.busemann_smul_shift ξ 0 y m
  rwa [Filtration2.translate_zero] at l

theorem concaveOn_busemann_upperRay {n : B.T.toMeasuredLattice.X} (hn : n ∈ boundedZeroVolumePoints B) {y z : M.F} (hy : HasZeroFirstMoment y)
    (hz : HasZeroFirstMoment z) :
    ConcaveOn ℝ (Set.Ici 0) fun s : ℝ => B.stageFactor.b y (upperRay B n (s.toNNReal • z)) := by
  have hUpperRayNorm : CompleteCATZeroSpace.isConstSpeedGeodesic (fun ξ : ℝ≥0 => upperRay B n (ξ • z)) (norm2 z.center2) := by
    intro s t
    show dist (upperRay B n (s • z)) (upperRay B n (t • z)) = _
    rw [upperRay_of_closed hn.2, upperRay_of_closed hn.2]
    exact ((translateWitt hn.2).dist_eq _ _).trans (((B.absorb_shift n.pt.1 hn.2).stageFactor.center_properties z z).2.2.1 s t)
  refine ⟨convex_Ici 0, fun s hs s' hs' a b ha hb hab => ?_⟩
  have hs0 : (0 : ℝ) ≤ s := hs
  have hSPrimeNonneg : (0 : ℝ) ≤ s' := hs'
  have ha' : a = 1 - b := by linarith
  subst ha'
  have hu : (0 : ℝ) ≤ (1 - b) * s + b * s' := by positivity
  have hb1 : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hUpperRayConvex : upperRay B n (((1 - b) • s + b • s').toNNReal • z) =
      CompleteCATZeroSpace.interp (upperRay B n (s.toNNReal • z)) (upperRay B n (s'.toNNReal • z)) b := by
    symm
    apply ZeroVolumeRays.interp_eq_of_dist_eq hb1
    · have r1 := hUpperRayNorm (((1 - b) • s + b • s').toNNReal) s.toNNReal
      have r2 := hUpperRayNorm s.toNNReal s'.toNNReal
      simp only [smul_eq_mul] at r1 ⊢
      rw [r1, r2, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ hSPrimeNonneg,
        show (1 - b) * s + b * s' - s = b * (s' - s) by ring, abs_mul, abs_of_nonneg hb,
        abs_sub_comm s' s]
      ring
    · have r1 := hUpperRayNorm (((1 - b) • s + b • s').toNNReal) s'.toNNReal
      have r2 := hUpperRayNorm s.toNNReal s'.toNNReal
      simp only [smul_eq_mul] at r1 ⊢
      rw [r1, r2, Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ hSPrimeNonneg,
        show (1 - b) * s + b * s' - s' = (1 - b) * (s - s') by ring, abs_mul,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - b)]
      ring
  show (1 - b) • B.stageFactor.b y (upperRay B n (s.toNNReal • z)) + b • B.stageFactor.b y (upperRay B n (s'.toNNReal • z)) ≤
    B.stageFactor.b y (upperRay B n (((1 - b) • s + b • s').toNNReal • z))
  rw [hUpperRayConvex, smul_eq_mul, smul_eq_mul]
  exact B.stageFactor.busemann_regular y _ _ b hb1

variable (B)

def IntegralModelData.rayGeometry : BusemannSystem (M.Sub Unit) B.T.toMeasuredLattice.X where
  Z := zeroVolumePoints B
  baseSubmodule := boundedZeroVolumePoints B
  R := upperRay B
  b := B.stageFactor.b
  hIndexSubset := fun _ hn => hn.1
  hRMemZ := fun n hn z _ => by
    show B.stageFactor.volume3 (upperRay B n z) = 0
    rw [volume_upperRay hn.2]
    exact hn.1
  hRMemIndex := fun n hn z _ a ha => ⟨by
    show B.stageFactor.volume3 (upperRay B n z) = 0
    rw [volume_upperRay hn.2]
    exact hn.1, upperRay_closed hn.2 ha⟩
  mapZero2 := fun _ hn => upper_ray_zero hn
  hNonexpansiveRight := fun _ hn _ _ hz hz' => upperRay_dist_le hn hz hz'
  hNonexpansiveLeft := fun _ hn _ hn' z _ => dist_upperRay_le hn.2 hn'.2 hn.1 hn'.1 z
  hDistREqNorm := fun _ hn _ hz => dist_upperRay_base hn hz
  hGramAddLe := fun _ hn _ _ hy hz => b_add_gram_le_b_upper_ray hn hy hz
  cmp := fun _ hn _ hm _ hy => dist_sq_upperRay_le hn hm hy
  mixed_difference_bound := fun _ hm _ hm' _ _ hy hy' => busemann_sub_sub_abs_le hm hm' hy hy'
  b_zero := fun _ hm => busemann_zero hm
  busemann_smul_shift := fun _ hm ξ _ hy => busemann_smul hm ξ hy
  concaveOnRay := fun _ hn _ _ hy hz => concaveOn_busemann_upperRay hn hy hz

end ZetaTheory.ScalarExtensionEquiv
