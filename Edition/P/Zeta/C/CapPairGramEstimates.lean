/- Reading edition
Defines cost and offset quantities for a cap data pair, relates iterated coordinates to
Frobenius-shifted fibers, and combines elementary power bounds to estimate the gram
pairing of iterated coordinates.
-/

module
public import P.Zeta.P.PairedFrobeniusCoordinates
public import P.Zeta.L.LargeScaleCapPairingBounds
public import P.Zeta.C.CapApproximationAtShiftedPoints
public import P.Zeta.C.CapPairingBoundsAtRootsAndZero
public import P.Zeta.C.CapCoordinateDegreeAndNormBounds
public import P.Zeta.C.CapOrderAndPairingsAtInfinity
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.ZeroEstimates.P.ProjectivePairingSwapEstimate
public import P.ZeroEstimates.L.LocalPairingIncrementBound


@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CapPairGramEstimates

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p}

def dampedFrobeniusLowerScale (Q : CapDataPair w sc g c σ₀ bound12 indexType2 N AlgNumbers C S) : ℝ :=
  Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)

def gapCost (Q : CapDataPair w sc g c σ₀ bound12 indexType2 N AlgNumbers C S) : ℝ :=
  (1 - Real.exp (-g.η)) * (((p.1.P : ℕ) : ℝ) ^ Q.b * g.β)

def normalizedErrorTerm (Q : CapDataPair w sc g c σ₀ bound12 indexType2 N AlgNumbers C S) : ℝ :=
  (norm2 (S.reduce2 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)

def combinedOffset2 (Q : CapDataPair w sc g c σ₀ bound12 indexType2 N AlgNumbers C S) : ℝ :=
  ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.o + Q.D.lo * Q.eps3 + g.β * (norm2 (S.reduce2 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ))

def totalOffset (Q : CapDataPair w sc g c σ₀ bound12 indexType2 N AlgNumbers C S) : ℝ :=
  combinedOffset2 Q + dampedFrobeniusLowerScale Q * norm2 (S.stepFiber Q.D.transfer16.X) * Q.D.hThirdOpposite

def secondErrorScale (Q : CapDataPair w sc g c σ₀ bound12 indexType2 N AlgNumbers C S) : ℝ :=
  Q.E.hThirdOpposite + √(2 * Q.E.inftyOrderBound Q.eps3 / Q.E.cur.k) / Q.E.transfer16.betaScale2

theorem up_zero (P : Nat.Primes) (j : ℕ) :
    (primeFrobeniusData P).up j ((0 : algClosureZMod P) : OnePoint (algClosureZMod P)) = ((0 : algClosureZMod P) : OnePoint (algClosureZMod P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := ZeroEstimates.Field.LowerBound.iterate_up_coe_eq_pow (K := algClosureZMod P) (p := (P : ℕ)) j (0 : algClosureZMod P)
  rw [zero_pow (pow_ne_zero _ P.2.ne_zero)] at h
  exact h

theorem up_infty (P : Nat.Primes) (j : ℕ) : (primeFrobeniusData P).up j OnePoint.infty = OnePoint.infty := rfl

theorem iteratedCoord_genericFiber (Q : CapDataPair w sc g c σ₀ bound12 indexType2 N AlgNumbers C S) (s : OnePoint (algClosureZMod p.1.P)) :
    Q.frobeniusIteratedFiltration.eval2 s = Q.D.projectiveFiltration.eval2 ((primeFrobeniusData p.1.P).up Q.b s) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  exact ZeroEstimates.Field.LowerBound.up_add_eq_up_comp (K := algClosureZMod p.1.P) (p := (p.1.P : ℕ)) Q.b Q.D.projectiveFiltration s

theorem shiftedCoord_genericFiber (Q : CapDataPair w sc g c σ₀ bound12 indexType2 N AlgNumbers C S) (s : OnePoint (algClosureZMod p.1.P)) :
    Q.secondIteratedCoord.eval2 s = Q.E.projectiveFiltration.eval2 ((primeFrobeniusData p.1.P).up Q.b' s) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  exact ZeroEstimates.Field.LowerBound.up_add_eq_up_comp (K := algClosureZMod p.1.P) (p := (p.1.P : ℕ)) Q.b' Q.E.projectiveFiltration s

theorem one_le_beta3 (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S) : 1 ≤ g.β :=
  (one_le_pow₀ (by linarith [sc.hundred_le_T] : (1 : ℝ) ≤ sc.T)).trans D.width_params_exist.1.2.2.2.1

theorem zpow_neg_le_inv {T : ℝ} (hT : 1 ≤ T) {k : ℤ} (hk : 1 ≤ k) : T ^ (-k) ≤ T⁻¹ := by
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ hT (by omega)

theorem sq_mul_zpow_neg_eight_le_inv {T : ℝ} (hT : 1 ≤ T) : T ^ 2 * T ^ (-8 : ℤ) ≤ T⁻¹ := by
  have hTNeZero : T ≠ 0 := (by linarith : (0 : ℝ) < T).ne'
  have h : T ^ 2 * T ^ (-8 : ℤ) = T ^ (-6 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ hTNeZero]
    norm_num
  rw [h]
  exact zpow_neg_le_inv hT (by norm_num)

theorem le_of_sq_le_sq_of_nonneg2 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem gram_iterated_coord_bound (Q : CapDataPair w sc g c σ₀ bound12 indexType2 N AlgNumbers C S)
    (hb : ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo)) :
    gapCost Q * pairing2 Q.frobeniusIteratedFiltration Q.secondIteratedCoord ≤ gapCost Q * pairing2 (S.reduce2 (Q.xs Q.D.c₀)) (S.reduce2 Q.u') +
      (dampedFrobeniusLowerScale Q * Q.eps3 + ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.o) +
      secondErrorScale Q * (dampedFrobeniusLowerScale Q * norm2 (S.stepFiber Q.D.transfer16.X) + gapCost Q * norm2 (S.reduce2 (Q.xs Q.D.c₀))) +
      norm2 Q.secondIteratedCoord * √(gapCost Q ^ 2 * normalizedErrorTerm Q + 2 * gapCost Q * totalOffset Q) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeBeta : 1 ≤ g.β := one_le_beta3 Q.D
  have hEtaPos : 0 < g.η := g.etaPos
  have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have hPb : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b := one_le_pow₀ hP1
  have hOneLePow : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b' := one_le_pow₀ hP1
  have hlo : g.β ≤ Q.D.lo := Q.D.lamLower
  have hLoPos : 0 < Q.D.lo := by linarith
  have hTNegEightNonneg : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  have hONonneg : 0 ≤ Q.D.o := by
    unfold SphereCapData.o
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (zpow_nonneg (by linarith) _)
  obtain ⟨θ, hThetaEq⟩ : ∃ t : ℝ≥0, (t : ℝ) = Real.exp (-g.η) := ⟨⟨_, (Real.exp_pos _).le⟩, rfl⟩
  obtain ⟨scaleFactor3, hLoCoe⟩ : ∃ t : ℝ≥0, (t : ℝ) = Q.D.lo := ⟨⟨_, hLoPos.le⟩, rfl⟩
  obtain ⟨betaNN, hBetaCoe⟩ : ∃ t : ℝ≥0, (t : ℝ) = g.β := ⟨⟨_, by linarith⟩, rfl⟩
  obtain ⟨powNN, hPowCoe⟩ : ∃ t : ℝ≥0, t = (((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0) := ⟨_, rfl⟩
  obtain ⟨primePowerScale, hPowPrimeCoe⟩ : ∃ t : ℝ≥0, t = (((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0) := ⟨_, rfl⟩
  have hPowCast : (powNN : ℝ) = ((p.1.P : ℕ) : ℝ) ^ Q.b := by rw [hPowCoe]; norm_cast
  have hPowPrimeCast : (primePowerScale : ℝ) = ((p.1.P : ℕ) : ℝ) ^ Q.b' := by rw [hPowPrimeCoe]; norm_cast
  have hThetaPos : 0 < θ := by rw [← NNReal.coe_pos, hThetaEq]; exact Real.exp_pos _
  have hThetaLtOne : θ < 1 := by
    rw [← NNReal.coe_lt_coe, hThetaEq, NNReal.coe_one]; have h := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith); rwa [Real.exp_zero] at h
  have hThetaNeZero : (θ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hThetaPos).ne'
  have hPowPos : 0 < powNN := by rw [← NNReal.coe_pos, hPowCast]; linarith
  have hPowPrimePos : 0 < primePowerScale := by rw [← NNReal.coe_pos, hPowPrimeCast]; linarith
  have hScalePos3 : 0 < betaNN := by rw [← NNReal.coe_pos, hBetaCoe]; linarith
  obtain ⟨s, hs⟩ : ∃ t : ℝ≥0, t = θ * (powNN * scaleFactor3) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ t : ℝ≥0, t = (1 - θ) * (powNN * betaNN) := ⟨_, rfl⟩
  have hSEq : (s : ℝ) = dampedFrobeniusLowerScale Q := by
    unfold dampedFrobeniusLowerScale; rw [hs, NNReal.coe_mul, NNReal.coe_mul, hThetaEq, hPowCast, hLoCoe]
  have hEpsEq : (ε : ℝ) = gapCost Q := by
    unfold gapCost
    rw [hε, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub hThetaLtOne.le, NNReal.coe_one, hThetaEq, hPowCast, hBetaCoe]
  have hε0 : 0 < ε := by rw [hε]; exact mul_pos (tsub_pos_of_lt hThetaLtOne) (mul_pos hPowPos hScalePos3)
  have hPointZero : Q.D.point2 Q.D.c₀ = ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) := by
    unfold SphereCapData.point2; rw [Q.D.ul_base_zero, _root_.smul_zero, map_zero]
  have hh : Real.log (1 + NumberField.house ((Q.D.ul Q.D.c₀ : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [Q.D.ul_base_zero, h0, add_zero, Real.log_one]; positivity
  obtain ⟨V₀, hV0Mem, hpr, hx⟩ := Q.zeroWitness Q.D.c₀
  have hOpposite3 : Filtration2.IsOpposite (S.stepFiber Q.D.transfer16.X) (S.reduce2 Q.firstPoint) := ZetaTheory.ImportedHeightTransferSite.isOpposite_reduce S Q.hQuantDX Q.hQuantXB Q.hOppDX
  have hkx := ZetaTheory.ImportedHeightTransferSite.reduce_preserves_cancel_gram_box S Q.hQuantDX Q.hQuantXB Q.hOppDX Q.hCancelDX
  have hku := ZetaTheory.ImportedHeightTransferSite.reduce_preserves_cancel_gram_box S Q.hQuantDX Q.hQuantXB Q.hOppDX Q.hCancelDXU
  have h1 : (s : ℝ) * (Q.D.baseWeightMass + Q.eps3) / θ - combinedOffset2 Q ≤
      ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (θ⁻¹ • (s • S.stepFiber Q.D.transfer16.X)) Q.frobeniusIteratedFiltration := by
    have he : θ⁻¹ • (s • S.stepFiber Q.D.transfer16.X) = powNN • (scaleFactor3 • S.stepFiber Q.D.transfer16.X) := by
      rw [smul_smul, smul_smul, hs, ← mul_assoc, inv_mul_cancel₀ hThetaPos.ne', one_mul]
    rw [he, hPowCoe, (Q.local_pairing_frobenius_scaling _ _).1, up_zero]
    have hc : (scaleFactor3 : ℝ) * Q.D.baseWeightMass - Q.D.o ≤
        ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (scaleFactor3 • S.stepFiber Q.D.transfer16.X) Q.D.projectiveFiltration :=
      Q.D.extension_zero scaleFactor3 (by rw [hLoCoe])
    have hScaleEq : (s : ℝ) * (Q.D.baseWeightMass + Q.eps3) / θ = ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.lo * (Q.D.baseWeightMass + Q.eps3)) := by
      rw [div_eq_iff hThetaNeZero, hs, NNReal.coe_mul, NNReal.coe_mul, hPowCast, hLoCoe]; ring
    rw [hScaleEq]
    rw [hLoCoe] at hc
    have h5 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b)
    have h6 : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * (g.β * (norm2 (S.reduce2 (Q.xs Q.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) :=
      mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by linarith) (by linarith [normOf_nonneg (S.reduce2 (Q.xs Q.D.c₀))])) hTNegEightNonneg)
    unfold combinedOffset2
    linarith
  have hEpsDiv : ε / (1 - θ) = powNN * betaNN := by
    rw [hε]; exact mul_div_cancel_left₀ _ (tsub_pos_of_lt hThetaLtOne).ne'
  have h2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * norm2 (S.reduce2 (Q.xs Q.D.c₀)) ^ 2 - combinedOffset2 Q ≤
      ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) ((ε / (1 - θ)) • S.reduce2 (Q.xs Q.D.c₀)) Q.frobeniusIteratedFiltration := by
    rw [hEpsDiv, NNReal.coe_mul, hPowCast, hBetaCoe, mul_smul, hPowCoe, (Q.local_pairing_frobenius_scaling _ _).1, up_zero]
    have hc := Q.D.sq_norm_lower_bound_local_pairing_at_model (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh Q.D.c₀ rfl V₀ hV0Mem hpr (Q.xs Q.D.c₀) hx betaNN
      (by rw [hBetaCoe]; exact Q.D.transfer16.betaLower)
    rw [hPointZero, hBetaCoe] at hc
    have h5 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b)
    have h6 : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * (Q.D.o + Q.D.lo * Q.eps3) :=
      mul_nonneg (by linarith) (add_nonneg hONonneg (mul_nonneg hLoPos.le Q.hThetaZeroNonneg))
    unfold combinedOffset2
    linarith
  have h3 : pairing2 (s • S.stepFiber Q.D.transfer16.X) (S.reduce2 (Q.xs Q.D.c₀)) ≤ (s : ℝ) * (Q.D.baseWeightMass + Q.eps3) := by
    rw [inner_smul_left2, inner_comm, hkx.2.1]
    exact mul_le_mul_of_nonneg_left Q.hGramDX s.2
  have h4 : dist (Q.frobeniusIteratedFiltration.eval2 ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P))) (S.reduce2 (Q.xs Q.D.c₀)) ≤ Q.D.hThirdOpposite := by
    rw [iteratedCoord_genericFiber, up_zero, ← hPointZero]
    exact Q.D.dist_generic_fiber_reduce_le_approx_error (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh Q.D.c₀ rfl V₀ hV0Mem hpr _ hx
  have hContract := ZeroEstimates.Field.LowerBound.auxiliary_structure_of_components (p.1.P : ℕ) ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) θ ε hThetaPos hThetaLtOne hε0
    h1 h2 h3 h4
  have hLowerBound : (ε : ℝ) * norm2 (S.reduce2 (Q.xs Q.D.c₀)) ^ 2 - totalOffset Q ≤
      ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (s • S.stepFiber Q.D.transfer16.X ⊞₂ ε • S.reduce2 (Q.xs Q.D.c₀)) Q.frobeniusIteratedFiltration -
        ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (s • S.stepFiber Q.D.transfer16.X) Q.frobeniusIteratedFiltration := by
    have hle : (ε : ℝ) * norm2 (S.reduce2 (Q.xs Q.D.c₀)) ^ 2 - totalOffset Q ≤
        (ε : ℝ) * norm2 (S.reduce2 (Q.xs Q.D.c₀)) ^ 2 - combinedOffset2 Q - norm2 (s • S.stepFiber Q.D.transfer16.X) * Q.D.hThirdOpposite := by
      rw [normOf_smul]
      unfold totalOffset
      rw [← hSEq]
      linarith
    exact hle.trans hContract
  have hζ : norm2 Q.frobeniusIteratedFiltration ^ 2 ≤ norm2 (S.reduce2 (Q.xs Q.D.c₀)) ^ 2 + normalizedErrorTerm Q := by
    rw [(Q.iterated_coords_norm_and_gram_eq (S.reduce2 Q.u')).1]
    unfold normalizedErrorTerm
    exact Q.D.norm_sq_le_of_good_combined_point (Q.D.ul Q.D.c₀) (Q.D.off Q.D.c₀) hh V₀ hV0Mem hpr _ hx
  obtain ⟨t, ht⟩ : ∃ u : ℝ≥0, u = s / primePowerScale := ⟨_, rfl⟩
  have hst : s = primePowerScale * t := by rw [ht, mul_div_assoc', eq_div_iff hPowPrimePos.ne', mul_comm]
  have htc : ((p.1.P : ℕ) : ℝ) ^ Q.b' * (t : ℝ) = (s : ℝ) := by rw [hst, NNReal.coe_mul, hPowPrimeCast]
  have hSExp : (s : ℝ) = Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo) := hSEq
  have hHiLeT : Q.E.hi ≤ t := by
    have h := hb
    rw [← hSExp, ← htc] at h
    exact le_of_mul_le_mul_left h (by linarith)
  have hOneLeT : (1 : ℝ) ≤ t := le_trans (hOneLeBeta.trans (Q.E.lamLower.trans Q.E.lo_le)) hHiLeT
  have hTLeS : (t : ℝ) ≤ s := by
    rw [← htc]; exact le_mul_of_one_le_left t.2 hOneLePow
  have hSLe : (s : ℝ) ≤ g.β * Q.coords4 := by
    rw [hSExp]
    have hExpLeOne : Real.exp (-g.η) ≤ 1 := by
      have h := Real.exp_le_exp.mpr (show -g.η ≤ 0 by linarith); rwa [Real.exp_zero] at h
    have ha : ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.hi :=
      mul_le_mul_of_nonneg_left Q.D.lo_le (by linarith)
    have hc : 0 ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.lo := mul_nonneg (by linarith) hLoPos.le
    have hd := mul_le_of_le_one_left hc hExpLeOne
    linarith [Q.hHiScale.1]
  have hZT : Q.coords4 ≤ sc.T ^ 2 := by
    have h := Q.hScaleLeT
    have h' : sc.T ^ ((1 : ℝ) / 10) ≤ sc.T ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_two] at h'
    linarith
  have htT : (t : ℝ) ≤ g.β * sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left hZT (by linarith : (0 : ℝ) ≤ g.β)
    linarith
  have hcz : (t : ℝ) * Q.E.hDigitSumMem - Q.E.o ≤
      ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (t • S.stepFiber Q.D.transfer16.X) Q.E.projectiveFiltration - Q.E.projectiveFiltration.degree4 := by
    have h := Q.E.local_pairing_sub_degree_lower_bound t (by exact_mod_cast hOneLeT) hHiLeT htT
    rw [Q.X_eq] at h
    exact h
  have hPowBound : ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.hDigitSumMem - Q.E.o) ≤
      ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (s • S.stepFiber Q.D.transfer16.X) Q.secondIteratedCoord - Q.secondIteratedCoord.degree4 := by
    rw [hst, mul_smul, hPowPrimeCoe, (Q.local_pairing_frobenius_scaling _ _).2, up_zero, Q.degree_frobenius_scaling.2]
    have := mul_le_mul_of_nonneg_left hcz (by linarith : (0 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Q.b')
    linarith
  obtain ⟨V₁, hV₁, hV1Prop, hx₁⟩ := Q.witness12 Q.v₁
  have hRewritten := hV1Prop
  rw [← Q.hCoeffEq23] at hRewritten
  have hInftyDist : dist (Q.secondIteratedCoord.eval2 OnePoint.infty) (S.reduce2 Q.u') ≤ secondErrorScale Q := by
    rw [shiftedCoord_genericFiber, up_infty]
    exact Q.E.dist_generic_fiber_infty_le2 (fun q hq => Q.E.endomorphism_orders_infty_le Q.v₁ V₁ hV₁ hRewritten (Q.us Q.v₁) hx₁ Q.eps3
      Q.hThetaZeroNonneg Q.hGramS q hq) Q.u' Q.offset12
  have hβ' : -((s : ℝ) * (Q.E.hDigitSumMem + Q.eps3)) ≤ pairing2 (S.reduce2 Q.u') (s • S.reduce2 Q.firstPoint) := by
    have hsum := (hOpposite3.compatible_iff_inner_add_eq_zero (S.reduce2 Q.u')).1 hku.1
    have hip : pairing2 (S.reduce2 Q.u') (S.stepFiber Q.D.transfer16.X) ≤ Q.E.hDigitSumMem + Q.eps3 := by rw [hku.2.1]; exact Q.hGramUDX
    have h7 : pairing2 (S.reduce2 Q.u') (S.reduce2 Q.firstPoint) = -pairing2 (S.reduce2 Q.u') (S.stepFiber Q.D.transfer16.X) :=
      eq_neg_of_add_eq_zero_right hsum
    rw [inner_smul_right2, h7, mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hip s.2
  have hSwap := ZeroEstimates.Field.LowerBound.swap (p.1.P : ℕ) ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) OnePoint.infty ε
    (hOpposite3.smul s) (Filtration2.IsOpposite.compatible_smul_pair hOpposite3 hkx.1 s) hLowerBound hζ Q.iterated_coords_have_finite_degree.2 hPowBound hInftyDist hβ'
  have key : (ε : ℝ) * pairing2 Q.frobeniusIteratedFiltration Q.secondIteratedCoord ≤ (ε : ℝ) * pairing2 (S.reduce2 Q.u') (S.reduce2 (Q.xs Q.D.c₀)) +
      (s : ℝ) * (Q.E.hDigitSumMem + Q.eps3) - ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.hDigitSumMem - Q.E.o) +
      secondErrorScale Q * (norm2 (s • S.stepFiber Q.D.transfer16.X) + (ε : ℝ) * norm2 (S.reduce2 (Q.xs Q.D.c₀))) +
      norm2 Q.secondIteratedCoord * √((ε : ℝ) ^ 2 * normalizedErrorTerm Q + 2 * (ε : ℝ) * totalOffset Q) := hSwap
  rw [normOf_smul, inner_comm (S.reduce2 Q.u')] at key
  rw [← hEpsEq, ← hSEq]
  have hSMulEq : (s : ℝ) * Q.E.hDigitSumMem = ((p.1.P : ℕ) : ℝ) ^ Q.b' * ((t : ℝ) * Q.E.hDigitSumMem) := by rw [← htc]; ring
  linarith

end CapPairGramEstimates

end ZetaTheory.SmallDigitFold
