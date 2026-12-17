/- Reading edition
Proves squared-distance bounds for a reduced box addition and for restricted values under
a scaled distance hypothesis, lower bounds on b-values at box sums with defect error
terms, a swap and descaling bound for section mass defects, and a Gram comparison
inequality. The name gram_cone_eq_block_min_gram2 asserts an equality and a block minimum
that its statement does not contain. The statement is an inequality. The names hDataZ,
hX1, and hX2 assert data and an X that their statements do not contain. They are defining
equations for scaledZ, distSqTerm, and defectTerm.
-/

module

public import P.Zeta.I.ImportedHeightTransferSites
public import P.ZeroEstimates.C.CenteredBusemannDefectBounds
import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
import P.Auxiliary.B.BoxMidpointGramIdentities
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.ZeroEstimates.P.PlacePairingSectionDefectInequality
import P.ZeroEstimates.S.ScaledFiltrationPlacePairingBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ImportedHeightTransferSite
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates ZeroEstimates.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}

theorem dist_reduce_boxAdd_sq_le (Z : ReductionData6 B ι R) (y z : M.F) :
    dist (Z.restrictValue (y ⊞₂ z)) (Z.restrictValue y ⊞₂ Z.restrictValue z) ^ 2 ≤
      2 * (pairing2 (Z.restrictValue y).center2 (Z.restrictValue z).center2 - pairing2 y.center2 z.center2) := by
  have hM : AuxiliaryTheory.mass2 (M.Sub Unit) = 1 := FiniteRankModel.lattice_unitDim_eq.trans B.mass_eq_one
  have hR : AuxiliaryTheory.mass2 (R.Sub Unit) = 1 := FiniteRankModel.lattice_unitDim_eq.trans Z.residueMass
  obtain ⟨m1, n1⟩ := Z.degree_reduce y
  obtain ⟨hMeanRestrictEq, hNormRestrictEq⟩ := Z.degree_reduce z
  obtain ⟨-, hBoxTruncation⟩ := Z.degree_reduce (y ⊞₂ z)
  rw [Filtration2.inner_truncation hR, Filtration2.inner_truncation hM, m1, hMeanRestrictEq]
  have hInnerReduceY := Z.inner_le_inner_reduce (y ⊞₂ z) y
  have hInnerReduceZ := Z.inner_le_inner_reduce (y ⊞₂ z) z
  have hReducedInnerBox := inner_box_left_of_compatible (Z.restrictValue (y ⊞₂ z)) (Z.restrictValue y) (Z.restrictValue z)
  have e1 := MetricCone2.gram_box_self_right y z
  have e2 := MetricCone2.gram_box_self_right z y
  rw [box_comm z y] at e2
  have hNormBoxSq := normOf_box_sq y z
  have hReducedNormBoxSq := normOf_box_sq (Z.restrictValue y) (Z.restrictValue z)
  rw [n1, hNormRestrictEq] at hReducedNormBoxSq
  have d := dist_sq_eq_norm_sq_sub_inner (Z.restrictValue (y ⊞₂ z)) (Z.restrictValue y ⊞₂ Z.restrictValue z)
  rw [hBoxTruncation] at d
  have c1 := inner_comm (y ⊞₂ z) y
  have c2 := inner_comm (y ⊞₂ z) z
  have hZY := inner_comm z y
  nlinarith

theorem b_nu_boxAdd_lower_bound (Z : ReductionData6 B ι R) {w y z : M.F} (hw : w.mean2 = 0) (hy : y.mean2 = 0) (hz : z.mean2 = 0) :
    B.stageFactor.b w (B.stageFactor.nu2 y) + pairing2 w z -
        norm2 w * √(2 * (pairing2 (Z.restrictValue y).center2 (Z.restrictValue z).center2 - pairing2 y z + 2 * norm2 z)) ≤
      B.stageFactor.b w (B.stageFactor.nu2 (y ⊞₂ z)) := by
  have hb := ZeroEstimates.pairing_box_lower_bound_of_defect B.stageFactor hw hy hz
  have hu := IntegralModelData.b_smul_le_gram_add_norm Z z y 1
  rw [_root_.one_smul, NNReal.coe_one, one_mul, ZeroEstimates.centered_of_first_moment_zero hz] at hu
  have c1 := inner_comm (Z.restrictValue z).center2 (Z.restrictValue y).center2
  have c2 := inner_comm z y
  have hd : 2 * ZeroEstimates.sectionMassDefect B.stageFactor z y ≤ 2 * (pairing2 (Z.restrictValue y).center2 (Z.restrictValue z).center2 - pairing2 y z + 2 * norm2 z) := by
    unfold ZeroEstimates.sectionMassDefect
    linarith
  have hs := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (normOf_nonneg w)
  linarith

theorem dist_reduce_filtration_sq_le (Z : ReductionData6 B ι R) {y y' : M.F} (hy : y.mean2 = 0) (hy' : y'.mean2 = 0) {t₀ : ℝ≥0}
    (ht : 0 < t₀) {w : ℝ} (hw : dist (B.stageFactor.nu2 (t₀ • y)) (B.stageFactor.nu2 (t₀ • y')) ≤ w) :
    dist (Z.restrictValue y) (Z.restrictValue y') ^ 2 ≤ norm2 y' ^ 2 - norm2 y ^ 2 + 2 * norm2 y * (w + 2) / t₀ := by
  have hScalarCondition : (0 : ℝ) < t₀ := ht
  have hSmulYMomentZero : (t₀ • y).mean2 = 0 := by rw [Filtration2.degree_smul, hy, mul_zero]
  have hSmulYPrimeMomentZero : (t₀ • y').mean2 = 0 := by rw [Filtration2.degree_smul, hy', mul_zero]
  have h1 := (B.stageFactor.inner_le_busemann y (t₀ • y)).1
  rw [ZeroEstimates.centered_of_first_moment_zero hy, ZeroEstimates.centered_of_first_moment_zero hSmulYMomentZero, inner_smul_right2, inner_self] at h1
  have h2 := ZeroEstimates.abs_pairing_sub_le_dist_right B.stageFactor hy (B.stageFactor.center_properties (t₀ • y) (t₀ • y)).2.1
    (B.stageFactor.center_properties (t₀ • y') (t₀ • y')).2.1
  have h2' := (abs_le.mp h2).2
  have h3 := IntegralModelData.b_smul_le_gram_add_norm Z y y' t₀
  obtain ⟨m1, n1⟩ := Z.degree_reduce y
  obtain ⟨hMeanRestrictEq, hNormRestrictEq⟩ := Z.degree_reduce y'
  rw [ZeroEstimates.centered_of_first_moment_zero hy, ZeroEstimates.centered_of_first_moment_zero (m1.trans hy), ZeroEstimates.centered_of_first_moment_zero (hMeanRestrictEq.trans hy')] at h3
  have d := dist_sq_eq_norm_sq_sub_inner (Z.restrictValue y) (Z.restrictValue y')
  rw [n1, hNormRestrictEq] at d
  have hw' := mul_le_mul_of_nonneg_left hw (normOf_nonneg y)
  have key : (t₀ : ℝ) * norm2 y ^ 2 ≤ t₀ * pairing2 (Z.restrictValue y) (Z.restrictValue y') + norm2 y * w + 2 * norm2 y := by linarith
  set X := 2 * norm2 y * (w + 2) / t₀ with hX
  have e : X * t₀ = 2 * norm2 y * (w + 2) := by rw [hX]; field_simp
  have hGramDiffNonneg : 0 ≤ pairing2 (Z.restrictValue y) (Z.restrictValue y') - norm2 y ^ 2 + X / 2 := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc hScalarCondition
    nlinarith
  linarith

theorem b_box_add_lower_bound_of_section_defect {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) {y z : Filtration2 𝔏} (hy : y.mean2 = 0) (hz : z.mean2 = 0)
    (n : v.T.toMeasuredLattice.X) (hn : v.volume3 n = 0) {t : ℝ≥0} (ht : 0 < t) :
    v.b y n + v.b z n - dist n ImportedChain.o ^ 2 / (2 * t) -
        (ZeroEstimates.sectionMassDefect v ((2 * t) • y) ((2 * t) • z) + ZeroEstimates.sectionMassDefect v ((2 * t) • z) ((2 * t) • y)) / (4 * t) -
        norm2 (y ⊞₂ z) *
          √((ZeroEstimates.sectionMassDefect v ((2 * t) • y) ((2 * t) • z) + ZeroEstimates.sectionMassDefect v ((2 * t) • z) ((2 * t) • y)) / 2) ≤
      v.b (y ⊞₂ z) n := by
  set s := y ⊞₂ z with hsDef2
  set Y := (2 * t) • y with hY
  set scaledZ := (2 * t) • z with hDataZ
  set Δ := ZeroEstimates.sectionMassDefect v Y scaledZ + ZeroEstimates.sectionMassDefect v scaledZ Y with hΔ
  have hScalarCondition : (0 : ℝ) < t := ht
  have hYMomentZero : Y.mean2 = 0 := by rw [hY, Filtration2.degree_smul, hy, mul_zero]
  have hScaledZMomentZero : scaledZ.mean2 = 0 := by rw [hDataZ, Filtration2.degree_smul, hz, mul_zero]
  have hSMomentZero : s.mean2 = 0 := by rw [hsDef2, Filtration2.degree_box, hy, hz, add_zero]
  have hSmulSMomentZero : (t • s).mean2 = 0 := by rw [Filtration2.degree_smul, hSMomentZero, mul_zero]
  have hHalfMemIcc : ((1 : ℝ) / 2) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hG : interp Y scaledZ (1 / 2) = t • s := by
    rw [geodesic_eq_smul_box _ _ hHalfMemIcc]
    have h1 : (1 - 1 / 2 : ℝ).toNNReal = 1 / 2 := by ext; norm_num [Real.coe_toNNReal']
    have h2 : (1 / 2 : ℝ).toNNReal = 1 / 2 := by ext; norm_num [Real.coe_toNNReal']
    have h3 : (1 / 2 : ℝ≥0) * (2 * t) = t := by rw [← mul_assoc]; norm_num
    rw [h1, h2, hY, hDataZ, smul_smul, smul_smul, h3, hsDef2, smul_box]
  have hYBusemannBound := (v.inner_le_busemann Y Y).2 n hn
  have hScaledZBusemannBound := (v.inner_le_busemann scaledZ scaledZ).2 n hn
  rw [ZeroEstimates.centered_of_first_moment_zero hYMomentZero] at hYBusemannBound
  rw [ZeroEstimates.centered_of_first_moment_zero hScaledZMomentZero] at hScaledZBusemannBound
  have hBusemannYScale : v.b Y n = 2 * t * v.b y n := by
    have h := v.busemann_smul_shift (2 * t) 0 y n
    rw [Filtration2.translate_zero] at h
    rw [hY, h]
    push_cast
    ring
  have hBusemannZScale : v.b scaledZ n = 2 * t * v.b z n := by
    have h := v.busemann_smul_shift (2 * t) 0 z n
    rw [Filtration2.translate_zero] at h
    rw [hDataZ, h]
    push_cast
    ring
  have hNormYScale : norm2 Y = 2 * t * norm2 y := by rw [hY, normOf_smul]; push_cast; ring
  have hNormZScale : norm2 scaledZ = 2 * t * norm2 z := by rw [hDataZ, normOf_smul]; push_cast; ring
  rw [hBusemannYScale, hNormYScale] at hYBusemannBound
  rw [hBusemannZScale, hNormZScale] at hScaledZBusemannBound
  have hDistEq6 : dist Y scaledZ = 2 * t * dist y z := by rw [hY, hDataZ, MetricCone.dist_smul_smul]; push_cast; ring
  have hScaledPair := ZeroEstimates.restrictedStabilizer v hYMomentZero hScaledZMomentZero
  rw [hDistEq6] at hScaledPair
  have hDistSqInterpN := dist_sq_interp_le (v.nu2 Y) (v.nu2 scaledZ) n hHalfMemIcc
  have hNuDistLeY : dist (v.nu2 (t • s)) (v.nu2 Y) ≤ dist (t • s) Y := by
    have h := (v.center_properties (t • s) Y).1
    rwa [ZeroEstimates.centered_of_first_moment_zero hSmulSMomentZero, ZeroEstimates.centered_of_first_moment_zero hYMomentZero] at h
  have hNuDistLeScaledZ : dist (v.nu2 (t • s)) (v.nu2 scaledZ) ≤ dist (t • s) scaledZ := by
    have h := (v.center_properties (t • s) scaledZ).1
    rwa [ZeroEstimates.centered_of_first_moment_zero hSmulSMomentZero, ZeroEstimates.centered_of_first_moment_zero hScaledZMomentZero] at h
  have c1 : dist Y (t • s) ^ 2 ≤ (1 / 2) ^ 2 * dist Y scaledZ ^ 2 := by
    have h := dist_sq_interp_le Y scaledZ Y hHalfMemIcc
    rw [dist_self, hG] at h
    nlinarith [h]
  have c2 : dist scaledZ (t • s) ^ 2 ≤ (1 / 2) ^ 2 * dist Y scaledZ ^ 2 := by
    have h := dist_sq_interp_le Y scaledZ scaledZ hHalfMemIcc
    rw [dist_self, hG, dist_comm scaledZ Y] at h
    nlinarith [h]
  have hNuDistSqYBound : dist (v.nu2 (t • s)) (v.nu2 Y) ^ 2 ≤ (1 / 2) ^ 2 * dist Y scaledZ ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hNuDistLeY 2
    rw [dist_comm (t • s) Y] at h
    linarith
  have hNuDistSqZBound : dist (v.nu2 (t • s)) (v.nu2 scaledZ) ^ 2 ≤ (1 / 2) ^ 2 * dist Y scaledZ ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hNuDistLeScaledZ 2
    rw [dist_comm (t • s) scaledZ] at h
    linarith
  rw [hDistEq6] at hNuDistSqYBound hNuDistSqZBound
  have hDistSqInterpNu := dist_sq_interp_le (v.nu2 Y) (v.nu2 scaledZ) (v.nu2 (t • s)) hHalfMemIcc
  have hDeltaNonneg : 0 ≤ Δ := add_nonneg (ZeroEstimates.section_mass_defect_nonneg v hYMomentZero hScaledZMomentZero) (ZeroEstimates.section_mass_defect_nonneg v hScaledZMomentZero hYMomentZero)
  have hA : dist (v.nu2 (t • s)) (interp (v.nu2 Y) (v.nu2 scaledZ) (1 / 2)) ^ 2 ≤ Δ / 2 := by
    rw [hΔ]
    linarith [hDistSqInterpNu, hScaledPair, hNuDistSqYBound, hNuDistSqZBound]
  have hd : dist (v.nu2 (t • s)) (interp (v.nu2 Y) (v.nu2 scaledZ) (1 / 2)) ≤ √(Δ / 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hA)
  have hbs := (v.inner_le_busemann s (t • s)).1
  rw [ZeroEstimates.centered_of_first_moment_zero hSMomentZero, ZeroEstimates.centered_of_first_moment_zero hSmulSMomentZero, inner_smul_right2, inner_self] at hbs
  have hCenterSmulS := (v.center_properties (t • s) (t • s)).2.1
  have hlip := (abs_le.mp (ZeroEstimates.abs_pairing_sub_le_dist_right v hSMomentZero hn hCenterSmulS)).1
  have hTriangleInterp := dist_triangle n (interp (v.nu2 Y) (v.nu2 scaledZ) (1 / 2)) (v.nu2 (t • s))
  have hdc := dist_comm (interp (v.nu2 Y) (v.nu2 scaledZ) (1 / 2)) (v.nu2 (t • s))
  have hs0 := normOf_nonneg s
  have hDistNuBound : dist n (v.nu2 (t • s)) ≤ dist n (interp (v.nu2 Y) (v.nu2 scaledZ) (1 / 2)) + √(Δ / 2) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hDistNuBound hs0
  have hNormSSqEq : norm2 s ^ 2 = 2 * norm2 y ^ 2 + 2 * norm2 z ^ 2 - dist y z ^ 2 := by
    have h1 := normOf_box_sq y z
    have h2 := dist_sq_eq_norm_sq_sub_inner y z
    rw [hsDef2]
    linarith
  set A := dist n (interp (v.nu2 Y) (v.nu2 scaledZ) (1 / 2)) with hAEq
  have A2 : A ^ 2 ≤ dist n ImportedChain.o ^ 2 + t ^ 2 * norm2 s ^ 2 - 2 * t * (v.b y n + v.b z n) + Δ / 2 := by
    have hScaledNormSSqEq : (t : ℝ) ^ 2 * norm2 s ^ 2 = 2 * t ^ 2 * norm2 y ^ 2 + 2 * t ^ 2 * norm2 z ^ 2 - t ^ 2 * dist y z ^ 2 := by
      rw [hNormSSqEq]; ring
    rw [hΔ]
    linarith [hDistSqInterpN, hYBusemannBound, hScaledZBusemannBound, hScaledPair, hScaledNormSSqEq]
  have am : 2 * t * (norm2 s * A) ≤ t ^ 2 * norm2 s ^ 2 + A ^ 2 := by
    linarith [sq_nonneg (t * norm2 s - A)]
  set distSqTerm := dist n ImportedChain.o ^ 2 / (2 * (t : ℝ)) with hX1
  set defectTerm := Δ / (4 * (t : ℝ)) with hX2
  have e1 : distSqTerm * (2 * t) = dist n ImportedChain.o ^ 2 := by rw [hX1]; field_simp
  have e2 : defectTerm * (4 * t) = Δ := by rw [hX2]; field_simp
  have hsA : norm2 s * A ≤ t * norm2 s ^ 2 + distSqTerm - (v.b y n + v.b z n) + defectTerm := by
    by_contra hc
    push_neg at hc
    have h := mul_lt_mul_of_pos_left hc hScalarCondition
    linarith
  linarith

theorem sectionMassDefect_swap_le {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) {u z : Filtration2 𝔏} (hu : u.mean2 = 0) (hz : z.mean2 = 0)
    {r : ℝ≥0} (hr : 0 < r) {e : ℝ} (he : ZeroEstimates.sectionMassDefect v u (r • z) ≤ e) :
    ZeroEstimates.sectionMassDefect v z u ≤ e * (1 / r + norm2 z / norm2 u) + r * norm2 z ^ 2 / 2 := by
  have hSmulZMomentZero : (r • z).mean2 = 0 := by rw [Filtration2.degree_smul, hz, mul_zero]
  have hr0 : (0 : ℝ) < r := hr
  have e0 : 0 ≤ e := (ZeroEstimates.section_mass_defect_nonneg v hu hSmulZMomentZero).trans he
  have hvu := (v.center_properties u u).2.1
  have hCenterSmulZ := (v.center_properties (r • z) (r • z)).2.1
  have hB := (v.inner_le_busemann (r • z) (r • z)).2 (v.nu2 u) hvu
  rw [v.dist_center_origin, ZeroEstimates.centered_of_first_moment_zero hu, ZeroEstimates.centered_of_first_moment_zero hSmulZMomentZero, normOf_smul] at hB
  have hbs : v.b (r • z) (v.nu2 u) = r * v.b z (v.nu2 u) := by
    have h := v.busemann_smul_shift r 0 z (v.nu2 u)
    rwa [Filtration2.translate_zero] at h
  rw [hbs] at hB
  have hL := ZeroEstimates.abs_pairing_sub_le_dist_right v hu hCenterSmulZ hvu
  have hL' := (abs_le.mp hL).1
  rw [ZeroEstimates.pairing_self_image_eq_norm_sq v hu] at hL'
  rw [dist_comm (v.nu2 (r • z)) (v.nu2 u)] at hL'
  unfold ZeroEstimates.sectionMassDefect at he ⊢
  rw [inner_smul_right2] at he
  rw [inner_comm z u]
  have key : 2 * r * (v.b z (v.nu2 u) - pairing2 u z) ≤ 2 * e + r ^ 2 * norm2 z ^ 2 := by
    linarith [sq_nonneg (norm2 u - dist (v.nu2 u) (v.nu2 (r • z)))]
  have t1 : v.b z (v.nu2 u) - pairing2 u z ≤ e / r + r * norm2 z ^ 2 / 2 := by
    have q : e / r * r = e := by field_simp
    nlinarith
  have t2 : 0 ≤ e * (norm2 z / norm2 u) := mul_nonneg e0 (div_nonneg (normOf_nonneg z) (normOf_nonneg u))
  have hEMulExpand : e * (1 / r + norm2 z / norm2 u) = e / r + e * (norm2 z / norm2 u) := by ring
  linarith

theorem gram_cone_eq_block_min_gram2 {K : Type} [Field K] {N : FiniteRankModel.{0} K} {ξ α k ζ : N.F} {t' : ℝ≥0} (ht' : 0 < t') {δ : ℝ}
    (hd : dist ξ α ≤ norm2 k) (hk : norm2 k ^ 2 - δ ≤ pairing2 ξ k) (hα : pairing2 α (ζ ⊞₂ t' • k) ≤ t' * δ) :
    pairing2 ξ ζ ≤ pairing2 k ζ + norm2 ζ ^ 2 / (2 * t') + 2 * t' * δ := by
  have ht : (0 : ℝ) < t' := ht'
  have h1 : pairing2 ξ ζ + t' * pairing2 ξ k ≤ pairing2 ξ (ζ ⊞₂ t' • k) := by
    have h := inner_box_left_of_compatible ξ ζ (t' • k)
    rwa [inner_smul_right2] at h
  have h2 : pairing2 ξ (ζ ⊞₂ t' • k) - pairing2 α (ζ ⊞₂ t' • k) ≤ norm2 (ζ ⊞₂ t' • k) * dist ξ α := by
    have h := inner_sub_le_norm_mul_dist (ζ ⊞₂ t' • k) ξ α
    rwa [inner_comm (ζ ⊞₂ t' • k) ξ, inner_comm (ζ ⊞₂ t' • k) α] at h
  have h3 : norm2 (ζ ⊞₂ t' • k) ^ 2 = norm2 ζ ^ 2 + (t' : ℝ) ^ 2 * norm2 k ^ 2 + 2 * t' * pairing2 k ζ := by
    rw [normOf_box_sq, normOf_smul, inner_smul_right2, inner_comm ζ k]
    ring
  have h4 : norm2 (ζ ⊞₂ t' • k) * dist ξ α ≤ norm2 (ζ ⊞₂ t' • k) * norm2 k :=
    mul_le_mul_of_nonneg_left hd (normOf_nonneg _)
  have h5 : 2 * t' * (norm2 (ζ ⊞₂ t' • k) * norm2 k) ≤ norm2 (ζ ⊞₂ t' • k) ^ 2 + (t' : ℝ) ^ 2 * norm2 k ^ 2 := by
    nlinarith [sq_nonneg (norm2 (ζ ⊞₂ t' • k) - t' * norm2 k)]
  have hScaledGramLower : (t' : ℝ) * (norm2 k ^ 2 - δ) ≤ t' * pairing2 ξ k := mul_le_mul_of_nonneg_left hk ht.le
  have hA : pairing2 ξ ζ ≤ 2 * t' * δ + norm2 (ζ ⊞₂ t' • k) * norm2 k - t' * norm2 k ^ 2 := by linarith
  have hB := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * t')
  have hC : 2 * t' * pairing2 ξ ζ ≤ 2 * t' * (pairing2 k ζ + 2 * t' * δ) + norm2 ζ ^ 2 := by nlinarith
  have e : norm2 ζ ^ 2 / (2 * (t' : ℝ)) * (2 * t') = norm2 ζ ^ 2 := by field_simp
  nlinarith

end ZetaTheory.ImportedHeightTransferSite
