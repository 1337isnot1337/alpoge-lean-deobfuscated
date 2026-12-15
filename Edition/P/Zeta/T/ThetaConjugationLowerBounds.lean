/- Reading edition
Expresses the theta conjugation of a zero-mass choice through the diagonal equalizer,
bounds the equalizer for rational points, and combines logarithmic rescaling estimates
into a lower bound under split supports.
-/

module

public import P.Zeta.H.HeightTransferEqualizerBounds
public import P.Zeta.B.BasicPointPerturbation
import P.ZeroEstimates.F.FiltrationHeightAndDiscretization
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.PrimeCoordinates.T.TowerInterpolationAndScaleEstimates

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ThetaConjugationEstimates

variable {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt}

theorem log_prime_weight_nonneg (h : LocalExpansionData L) (p : Place2 L) : 0 ≤ h.logPrimeWeight p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

theorem double_lower_threshold_nonneg (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p) (s : Finset (Place2 L)) : 0 ≤ doubleLowerThreshold S s :=
  Finset.sum_nonneg fun p _ => mul_nonneg (log_prime_weight_nonneg h p) (S p).residue_count_nonneg

theorem theta_conjugation_centered {S : ∀ p : Place2 L, ImportedHeightTransferSite h c p} (ν : ZeroMassChoice S) (y : h.W.M.F) : ν.weightedLocalRemainder y.center2 = ν.weightedLocalRemainder y := by
  have hCenteredHeightEq : h.integratedScore y.center2 = h.integratedScore y := Discretization.height_translate h.toExt (-y.mean2) y
  have hs : ∑ p ∈ ν.supp, h.logPrimeWeight p * ((S p).off y.center2 + (S p).b y.center2 (ν.n p)) =
      ∑ p ∈ ν.supp, h.logPrimeWeight p * ((S p).off y + (S p).b y (ν.n p)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have e := (S p).stageFactor.busemann_smul_shift 1 (-y.mean2) y (ν.n p)
    rw [one_smul, NNReal.coe_one, one_mul] at e
    have e' : (S p).b y.center2 (ν.n p) = (S p).b y (ν.n p) := e
    rw [← (S p).off_eq_off_centered y, e']
  simp only [ZeroMassChoice.weightedLocalRemainder]
  rw [hCenteredHeightEq, hs]

theorem theta_conjugation_eq_equalizer_sub {S : ∀ p : Place2 L, ImportedHeightTransferSite h c p} (ν : ZeroMassChoice S) (y : h.W.M.F) :
    ν.weightedLocalRemainder y = heightMinusLocalOffsets S ν.supp y - ∑ p ∈ ν.supp, h.logPrimeWeight p * (S p).b y (ν.n p) := by
  simp only [ZeroMassChoice.weightedLocalRemainder, heightMinusLocalOffsets, mul_add, Finset.sum_add_distrib]
  ring

open Classical in
theorem theta_conjugation_of_split_support {S : ∀ p : Place2 L, ImportedHeightTransferSite h c p} (ν nuPrime : ZeroMassChoice S) {cn restPlaces : Finset (Place2 L)} (hd : Disjoint cn restPlaces)
    (hQ : nuPrime.supp = cn ∪ restPlaces) (hAgree2 : ∀ p ∈ restPlaces, nuPrime.n p = ν.n p) (hComparison5 : ∀ p ∈ cn, nuPrime.n p = ImportedChain.o)
    (y : h.W.M.F) : nuPrime.weightedLocalRemainder y = heightMinusLocalOffsets S (cn ∪ restPlaces) y - ∑ p ∈ restPlaces, h.logPrimeWeight p * (S p).b y (ν.n p) := by
  rw [theta_conjugation_eq_equalizer_sub nuPrime y, hQ, Finset.sum_union hd]
  have e1 : ∑ p ∈ cn, h.logPrimeWeight p * (S p).b y (nuPrime.n p) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [hComparison5 p hp, show (S p).b y ImportedChain.o = 0 from (S p).stageFactor.busemann_origin y, mul_zero]
  have e2 : ∑ p ∈ restPlaces, h.logPrimeWeight p * (S p).b y (nuPrime.n p) = ∑ p ∈ restPlaces, h.logPrimeWeight p * (S p).b y (ν.n p) :=
    Finset.sum_congr rfl fun p hp => by rw [hAgree2 p hp]
  rw [e1, e2, zero_add]

theorem equalizer_le_of_isRat (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p) (s : Finset (Place2 L)) {y : h.W.M.F} {R B δ₀ : ℝ}
    (hy : h.IsRat y R B) (hp : norm2 (fixedProj y) ≤ δ₀) : heightMinusLocalOffsets S s y ≤ B + δ₀ * doubleLowerThreshold S s := by
  have key : ∀ p ∈ s, -(h.logPrimeWeight p * (S p).off y) ≤ h.logPrimeWeight p * (δ₀ * (S p).len) := by
    intro p _
    have e := (S p).neg_norm_fixed_proj_mul_count_le_offset y hy.mean
    have e2 : norm2 (fixedProj y) * (S p).len ≤ δ₀ * (S p).len := mul_le_mul_of_nonneg_right hp (S p).residue_count_nonneg
    have hNegOffLe : -(S p).off y ≤ δ₀ * (S p).len := by linarith
    calc -(h.logPrimeWeight p * (S p).off y) = h.logPrimeWeight p * (-(S p).off y) := by ring
      _ ≤ h.logPrimeWeight p * (δ₀ * (S p).len) := mul_le_mul_of_nonneg_left hNegOffLe (log_prime_weight_nonneg h p)
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_neg_distrib] at hsum
  have ht : δ₀ * doubleLowerThreshold S s = ∑ p ∈ s, h.logPrimeWeight p * (δ₀ * (S p).len) := by
    unfold doubleLowerThreshold
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  unfold heightMinusLocalOffsets
  linarith [hy.ht]

theorem log_ratio_rescale_bound {R R' δ₀ A : ℝ} (hR : 1 ≤ R) (hδ₀ : 0 < δ₀) (hDeltaSmall2 : 20 * δ₀ ≤ 1) (hA : 1 ≤ A) (hR1 : 1 ≤ R')
    (hR' : R' ≤ 3 * R) :
    R' * Real.log (2 * R' / (δ₀ / A)) ≤ 6 * (R * Real.log (R * A / δ₀) ^ 2) := by
  have hRA : 1 ≤ R * A := by nlinarith
  have hX : 20 ≤ R * A / δ₀ := by
    rw [le_div_iff₀ hδ₀]
    nlinarith
  have hRADivDeltaPos : 0 < R * A / δ₀ := by linarith
  have e : 2 * R' / (δ₀ / A) = 2 * R' * A / δ₀ := by
    field_simp
  have h1 : 2 * R' / (δ₀ / A) ≤ 6 * (R * A / δ₀) := by
    rw [e, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith) hδ₀.le
  have hOneLeScaledRatio : 1 ≤ 2 * R' / (δ₀ / A) := by
    rw [e, le_div_iff₀ hδ₀]
    nlinarith
  have hpos : 0 < 2 * R' / (δ₀ / A) := by linarith
  have hLogRatioUpper : Real.log (2 * R' / (δ₀ / A)) ≤ Real.log 6 + Real.log (R * A / δ₀) := by
    rw [← Real.log_mul (by norm_num) hRADivDeltaPos.ne']
    exact Real.log_le_log hpos h1
  have hLogSixLeLogRatio : Real.log 6 ≤ Real.log (R * A / δ₀) := Real.log_le_log (by norm_num) (by linarith)
  have hOneLeLogRatio : 1 ≤ Real.log (R * A / δ₀) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (R * A / δ₀) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hLogNonneg : 0 ≤ Real.log (2 * R' / (δ₀ / A)) := Real.log_nonneg hOneLeScaledRatio
  calc R' * Real.log (2 * R' / (δ₀ / A)) ≤ (3 * R) * (2 * Real.log (R * A / δ₀)) :=
        mul_le_mul hR' (by linarith) hLogNonneg (by linarith)
    _ = 6 * (R * Real.log (R * A / δ₀)) := by ring
    _ ≤ 6 * (R * Real.log (R * A / δ₀) ^ 2) := by
        have hq : Real.log (R * A / δ₀) ≤ Real.log (R * A / δ₀) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ R)
        linarith

theorem log_sq_rescale_bound {R R₂ δ₀ Θ W : ℝ} (hR : 1 ≤ R) (hδ₀ : 0 < δ₀) (hDeltaSmall2 : 20 * δ₀ ≤ 1) (hΘ : 0 ≤ Θ)
    (hW : 0 ≤ W) (hR1 : 1 ≤ R₂) (hR₂ : R₂ ≤ 6 * R) :
    R₂ * Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ 6 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by
  have hpos : 0 < 2 * R₂ * (1 + Θ) := by positivity
  have hle : 2 * R₂ * (1 + Θ) ≤ R * (1 + Θ + W) / δ₀ := by
    rw [le_div_iff₀ hδ₀]
    calc 2 * R₂ * (1 + Θ) * δ₀ = R₂ * ((1 + Θ) * (2 * δ₀)) := by ring
      _ ≤ (6 * R) * ((1 + Θ) * (2 * δ₀)) := mul_le_mul_of_nonneg_right hR₂ (by positivity)
      _ = R * (1 + Θ) * (12 * δ₀) := by ring
      _ ≤ R * (1 + Θ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ R * (1 + Θ + W) := by nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * R₂ * (1 + Θ)) := Real.log_nonneg (by nlinarith)
  have hLogScaledRadiusLe : Real.log (2 * R₂ * (1 + Θ)) ≤ Real.log (R * (1 + Θ + W) / δ₀) := Real.log_le_log hpos hle
  have hsq : Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ Real.log (R * (1 + Θ + W) / δ₀) ^ 2 := by nlinarith
  calc R₂ * Real.log (2 * R₂ * (1 + Θ)) ^ 2 ≤ (6 * R) * Real.log (R * (1 + Θ + W) / δ₀) ^ 2 :=
        mul_le_mul hR₂ hsq (sq_nonneg _) (by linarith)
    _ = 6 * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by ring

end ThetaConjugationEstimates

open Classical in
theorem ImportedHeightTransferSite.exists_theta_conjugation_lower_bound : ∃ C : ℝ, 0 < C ∧ ∀ (h : LocalExpansionData L) (supportedSet : ℝ) (m0 : ℕ), BoxEstimates h supportedSet m0 →
    ∀ (c : PermutingSymmetry h.toExt) (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p) (ν nuPrime : ZeroMassChoice S) (cn restPlaces : Finset (Place2 L)),
    Disjoint cn restPlaces → ν.supp = cn ∪ restPlaces → nuPrime.supp = cn ∪ restPlaces → (∀ p ∈ restPlaces, nuPrime.n p = ν.n p) →
    (∀ p ∈ cn, nuPrime.n p = ImportedChain.o) →
    ∀ (yp hChainAux y₂ : h.W.M.F) (R B₁ B₂ B₃ δ₀ W : ℝ), 1 ≤ R → h.IsRat yp R B₁ → h.IsRat hChainAux R B₂ →
    h.IsRat y₂ R B₃ → norm2 (fixedProj yp) ≤ δ₀ → norm2 (fixedProj hChainAux) ≤ δ₀ → norm2 (fixedProj y₂) ≤ δ₀ → 0 < δ₀ →
    20 * δ₀ * (1 + doubleLowerThreshold S (cn ∪ restPlaces)) ≤ 1 → 0 ≤ W →
    ∑ p ∈ cn ∪ restPlaces, h.logPrimeWeight p * dist (ν.n p) ImportedChain.o ≤ W →
    ∃ p₁ p₂ : h.W.M.F, p₁.mean2 = 0 ∧ p₂.mean2 = 0 ∧
      dist p₁ (yp ⊞₂ hChainAux) ≤ 8 * (δ₀ / (1 + doubleLowerThreshold S (cn ∪ restPlaces) + W)) ∧
      dist p₂ (p₁ ⊞₂ y₂) ≤ 8 * (δ₀ / (1 + doubleLowerThreshold S (cn ∪ restPlaces) + W)) ∧
      ν.weightedLocalRemainder p₁ ≤ B₁ + B₂ - ∑ p ∈ cn ∪ restPlaces, h.logPrimeWeight p * ((S p).b yp (ν.n p) + (S p).b hChainAux (ν.n p)) +
          (C * supportedSet * R * Real.log (R * (1 + doubleLowerThreshold S (cn ∪ restPlaces) + W) / δ₀) ^ 2 + 10) ∧
      nuPrime.weightedLocalRemainder p₁ = ν.weightedLocalRemainder p₁ + ∑ p ∈ cn, h.logPrimeWeight p * (S p).b p₁ (ν.n p) ∧
      -(C * supportedSet * R * Real.log (R * (1 + doubleLowerThreshold S (cn ∪ restPlaces) + W) / δ₀) ^ 2 + 10) ≤
        nuPrime.weightedLocalRemainder p₁ + B₃ - ∑ p ∈ restPlaces, h.logPrimeWeight p * (S p).b y₂ (ν.n p) +
          ∑ p ∈ restPlaces, h.logPrimeWeight p * (S p).b p₂ (ν.n p) := by
  obtain ⟨transferConst, hCF, hTransferBound⟩ := ImportedHeightTransferSite.exists_diagonal_equalizer_bounds (L := L)
  refine ⟨6 * transferConst + 12, by positivity, ?_⟩
  intro h supportedSet m0 hL c S ν nuPrime cn restPlaces hdisj hSNeNu hSAux hAgree2 hComparison5 yp hChainAux y₂ R B₁ B₂ B₃ δ₀ W hR hyp hyA hy₂ hpp hPAux hp2
    hδ₀ hCoeffLeC hW hSumBound6
  have hm := Discretization.mass_eq_one h.toExt
  have hLNonneg : 0 ≤ supportedSet := by linarith [hL.hundred]
  have hΘ : 0 ≤ doubleLowerThreshold S (cn ∪ restPlaces) := ThetaConjugationEstimates.double_lower_threshold_nonneg S _
  obtain ⟨Θ, hThetaDef⟩ : ∃ Θ, Θ = doubleLowerThreshold S (cn ∪ restPlaces) := ⟨_, rfl⟩
  rw [← hThetaDef] at hCoeffLeC hΘ ⊢
  have hA : 1 ≤ 1 + Θ + W := by linarith
  obtain ⟨δ, hDeltaDef⟩ : ∃ δ, δ = δ₀ / (1 + Θ + W) := ⟨_, rfl⟩
  rw [← hDeltaDef]
  have hDeltaPos : 0 < δ := by rw [hDeltaDef]; exact div_pos hδ₀ (by linarith)
  have hDeltaMulEq : δ * (1 + Θ + W) = δ₀ := by rw [hDeltaDef]; exact div_mul_cancel₀ δ₀ (by linarith)
  have hDeltaLeDeltaZero : δ ≤ δ₀ := by rw [hDeltaDef]; exact div_le_self hδ₀.le hA
  have hDeltaSmall2 : 20 * δ₀ ≤ 1 := by nlinarith
  have hDeltaZeroThetaLeTwentieth : δ₀ * Θ ≤ 1 / 20 := by nlinarith
  have h4 : ∀ x : ℝ, x ≤ W → 4 * δ * (Θ + x) ≤ 4 * δ₀ := by
    intro x hx
    nlinarith [mul_le_mul_of_nonneg_left hx hDeltaPos.le]
  have hℓ : 0 ≤ supportedSet * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2) := by positivity
  have hTransferTermNonneg : 0 ≤ transferConst * (supportedSet * (R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2)) := by positivity
  obtain ⟨ya, hYaCondition, hYaM, -, ad, am, ap, hYaLast⟩ := ImportedHeightTransferSite.exists_basic_perturbation S hyp hDeltaPos
  obtain ⟨yb, hYbCondition, bM, -, hYbD, hYbMoment, bp, hYbLast⟩ := ImportedHeightTransferSite.exists_basic_perturbation S hyA hDeltaPos
  have hHeightTransfer := ImportedHeightTransferSite.zeroMassChoice_boxAdd_le ν hL.box hDeltaPos (by linarith only [hR, hDeltaPos] : δ ≤ R + 2 * δ) hYaCondition hYbCondition hYaM bM
  have hJointMomentBound : |(ya ⊞₂ yb).mean2| ≤ 4 * δ := by
    have am' := abs_le.1 am
    have hAbsBounds := abs_le.1 hYbMoment
    rw [Filtration2.degree_box]
    exact abs_le.2 ⟨by linarith only [am'.1, hAbsBounds.1], by linarith only [am'.2, hAbsBounds.2]⟩
  have bounded_theta_pair_relation : dist (ya ⊞₂ yb).center2 (ya ⊞₂ yb) = |(ya ⊞₂ yb).mean2| := LevelStepLifting.dist_centered_eq_abs_first_moment hm _
  have d1 : dist (ya ⊞₂ yb).center2 (yp ⊞₂ hChainAux) ≤ 8 * δ := by
    have t1 := dist_triangle (ya ⊞₂ yb).center2 (ya ⊞₂ yb) (yp ⊞₂ hChainAux)
    have t2 := dist_box_eq_of_compatible ya yb yp hChainAux
    linarith only [t1, t2, bounded_theta_pair_relation, hJointMomentBound, ad, hYbD]
  have hSumEstimate5 := ThetaConjugationEstimates.theta_conjugation_centered ν (ya ⊞₂ yb)
  have hNuWeights := hYaLast ν
  have hNuDiagonal := hYbLast ν
  rw [hSNeNu, ← hThetaDef] at hNuWeights hNuDiagonal
  have hypEstimate := ThetaConjugationEstimates.theta_conjugation_eq_equalizer_sub ν yp
  have hyAuxEstimate := ThetaConjugationEstimates.theta_conjugation_eq_equalizer_sub ν hChainAux
  rw [hSNeNu] at hypEstimate hyAuxEstimate
  have Hyp := ThetaConjugationEstimates.equalizer_le_of_isRat S (cn ∪ restPlaces) hyp hpp
  have hUnionEstimate := ThetaConjugationEstimates.equalizer_le_of_isRat S (cn ∪ restPlaces) hyA hPAux
  rw [← hThetaDef] at Hyp hUnionEstimate
  have hsplit : ∑ p ∈ cn ∪ restPlaces, h.logPrimeWeight p * ((S p).b yp (ν.n p) + (S p).b hChainAux (ν.n p)) =
      ∑ p ∈ cn ∪ restPlaces, h.logPrimeWeight p * (S p).b yp (ν.n p) + ∑ p ∈ cn ∪ restPlaces, h.logPrimeWeight p * (S p).b hChainAux (ν.n p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => mul_add _ _ _
  have hLogRadiusBound := ThetaConjugationEstimates.log_ratio_rescale_bound (R' := R + 2 * δ) hR hδ₀ hDeltaSmall2 hA (by linarith only [hR, hDeltaPos])
    (by linarith only [hR, hDeltaLeDeltaZero, hDeltaSmall2])
  rw [← hDeltaDef] at hLogRadiusBound
  have hScaledLogRadiusBound := mul_le_mul_of_nonneg_left hLogRadiusBound hLNonneg
  have hCenteredThetaBound : ν.weightedLocalRemainder (ya ⊞₂ yb).center2 ≤ B₁ + B₂ -
      ∑ p ∈ cn ∪ restPlaces, h.logPrimeWeight p * ((S p).b yp (ν.n p) + (S p).b hChainAux (ν.n p)) +
        ((6 * transferConst + 12) * supportedSet * R * Real.log (R * (1 + Θ + W) / δ₀) ^ 2 + 10) := by
    have t := h4 _ hSumBound6
    linarith only [hSumEstimate5, hHeightTransfer, hNuWeights, hNuDiagonal, t, hypEstimate, hyAuxEstimate, Hyp, hUnionEstimate, hsplit, hScaledLogRadiusBound, hDeltaZeroThetaLeTwentieth, hDeltaSmall2, hℓ, hTransferTermNonneg]
  have r1 : h.IsRat (ya ⊞₂ yb).center2 (2 * R + 8 * δ) (h.integratedScore (ya ⊞₂ yb)) :=
    Discretization.mono (Discretization.center2 (Discretization.is_finite_basic_box h.toExt hYaCondition hYbCondition) (IsBoundedBy.box ⟨hYaM.2.1, hYaM.2.2⟩ ⟨bM.2.1, bM.2.2⟩))
      (by linarith only [hJointMomentBound]) le_rfl
  have r2 : h.IsRat y₂ (2 * R + 8 * δ) B₃ := Discretization.mono hy₂ (by linarith only [hR, hDeltaPos]) le_rfl
  obtain ⟨q, hQCondition, hQM, -, hQD, hQMoment, qp, hQLast⟩ := ImportedHeightTransferSite.exists_basic_perturbation S r1 hDeltaPos
  obtain ⟨z, hZCondition, hZM, -, hZD, hZMoment, zp, hZLast⟩ := ImportedHeightTransferSite.exists_basic_perturbation S r2 hDeltaPos
  have hExtendedHeightTransfer := ImportedHeightTransferSite.zeroMassChoice_boxAdd_le nuPrime hL.box hDeltaPos (by linarith only [hR, hDeltaPos] : δ ≤ 2 * R + 8 * δ + 2 * δ) hQCondition hZCondition hQM hZM
  have hFirstMomentSum : |(q ⊞₂ z).mean2| ≤ 4 * δ := by
    have ratMatrix_mulVec_cast2 := abs_le.1 hQMoment
    have exists_nonvanishing_denominators := abs_le.1 hZMoment
    rw [Filtration2.degree_box]
    exact abs_le.2 ⟨by linarith only [ratMatrix_mulVec_cast2.1, exists_nonvanishing_denominators.1], by linarith only [ratMatrix_mulVec_cast2.2, exists_nonvanishing_denominators.2]⟩
  have scaled_theta_pairs_complexity : dist (q ⊞₂ z).center2 (q ⊞₂ z) = |(q ⊞₂ z).mean2| := LevelStepLifting.dist_centered_eq_abs_first_moment hm _
  have d2 : dist (q ⊞₂ z).center2 ((ya ⊞₂ yb).center2 ⊞₂ y₂) ≤ 8 * δ := by
    have t1 := dist_triangle (q ⊞₂ z).center2 (q ⊞₂ z) ((ya ⊞₂ yb).center2 ⊞₂ y₂)
    have t2 := dist_box_eq_of_compatible q z (ya ⊞₂ yb).center2 y₂
    linarith only [t1, t2, scaled_theta_pairs_complexity, hFirstMomentSum, hQD, hZD]
  have hCenteredQZIsRat : h.IsRat (q ⊞₂ z).center2 (4 * R + 24 * δ) (h.integratedScore (q ⊞₂ z)) :=
    Discretization.mono (Discretization.center2 (Discretization.is_finite_basic_box h.toExt hQCondition hZCondition) (IsBoundedBy.box ⟨hQM.2.1, hQM.2.2⟩ ⟨hZM.2.1, hZM.2.2⟩))
      (by linarith only [hFirstMomentSum]) le_rfl
  have hpr : norm2 (fixedProj (q ⊞₂ z).center2) ≤ 19 * δ₀ := by
    have e1 := EquivariantPartitions.norm_global_proj_le_add_dist (q ⊞₂ z).center2 (q ⊞₂ z)
    have e2 := LocalExpansionData.norm_proj_add_le h q z
    have hNegOffLe := EquivariantPartitions.norm_global_proj_le_add_dist (ya ⊞₂ yb).center2 (ya ⊞₂ yb)
    have hHeightAddBound := LocalExpansionData.norm_proj_add_le h ya yb
    linarith only [e1, e2, hNegOffLe, hHeightAddBound, bounded_theta_pair_relation, scaled_theta_pairs_complexity, hJointMomentBound, hFirstMomentSum, qp, zp, ap, bp, hpp, hPAux, hp2, hDeltaLeDeltaZero]
  have hfl : norm2 (fixedProj (q ⊞₂ z).center2) * (1 + doubleLowerThreshold S (cn ∪ restPlaces)) ≤ 1 := by
    rw [← hThetaDef]
    have t := mul_le_mul_of_nonneg_right hpr (by linarith only [hΘ] : (0 : ℝ) ≤ 1 + Θ)
    linarith only [t, hCoeffLeC]
  have fl := (hTransferBound h supportedSet m0 hL c S (cn ∪ restPlaces) (q ⊞₂ z).center2 (4 * R + 24 * δ) _ hCenteredQZIsRat (by linarith only [hR, hDeltaPos]) hfl).1
  rw [← hThetaDef] at fl
  have hF := ThetaConjugationEstimates.log_sq_rescale_bound (R₂ := 4 * R + 24 * δ) (W := W) hR hδ₀ hDeltaSmall2 hΘ hW
    (by linarith only [hR, hDeltaPos]) (by linarith only [hR, hDeltaLeDeltaZero, hDeltaSmall2])
  have hF' := mul_le_mul_of_nonneg_left hF (by positivity : (0 : ℝ) ≤ transferConst * supportedSet)
  have hLogLargerRadiusBound := ThetaConjugationEstimates.log_ratio_rescale_bound (R' := 2 * R + 8 * δ + 2 * δ) hR hδ₀ hDeltaSmall2 hA
    (by linarith only [hR, hDeltaPos]) (by linarith only [hR, hDeltaLeDeltaZero, hDeltaSmall2])
  rw [← hDeltaDef] at hLogLargerRadiusBound
  have hScaledLargerRadiusBound := mul_le_mul_of_nonneg_left hLogLargerRadiusBound hLNonneg
  have hWeightedDistSumLeW : ∑ p ∈ cn ∪ restPlaces, h.logPrimeWeight p * dist (nuPrime.n p) ImportedChain.o ≤ W := by
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) hSumBound6
    rcases Finset.mem_union.1 hp with hp | hp
    · rw [hComparison5 p hp, dist_self, mul_zero]
      exact mul_nonneg (ThetaConjugationEstimates.log_prime_weight_nonneg h p) dist_nonneg
    · rw [hAgree2 p hp]
  have hWeights := hQLast nuPrime
  have hDiagonalSum := hZLast nuPrime
  rw [hSAux, ← hThetaDef] at hWeights hDiagonalSum
  have hqzEstimate := ThetaConjugationEstimates.theta_conjugation_centered nuPrime (q ⊞₂ z)
  have QuarticDoublingAndModelBound := ThetaConjugationEstimates.theta_conjugation_of_split_support ν nuPrime hdisj hSAux hAgree2 hComparison5 (q ⊞₂ z).center2
  have hyTwoComparison := ThetaConjugationEstimates.theta_conjugation_of_split_support ν nuPrime hdisj hSAux hAgree2 hComparison5 y₂
  have hUnionEstimateTwo := ThetaConjugationEstimates.equalizer_le_of_isRat S (cn ∪ restPlaces) hy₂ hp2
  rw [← hThetaDef] at hUnionEstimateTwo
  have heightComparison3 := ThetaConjugationEstimates.theta_conjugation_of_split_support ν nuPrime hdisj hSAux hAgree2 hComparison5 (ya ⊞₂ yb).center2
  have hCenteredEstimate := ThetaConjugationEstimates.theta_conjugation_eq_equalizer_sub ν (ya ⊞₂ yb).center2
  rw [hSNeNu, Finset.sum_union hdisj] at hCenteredEstimate
  refine ⟨(ya ⊞₂ yb).center2, (q ⊞₂ z).center2, Filtration2.degree_truncation hm _, Filtration2.degree_truncation hm _, d1, d2, hCenteredThetaBound, ?_, ?_⟩
  · rw [heightComparison3, hCenteredEstimate]
    ring
  · have t := h4 _ hWeightedDistSumLeW
    linarith only [fl, hF', QuarticDoublingAndModelBound, hqzEstimate, hExtendedHeightTransfer, hWeights, hDiagonalSum, t, hyTwoComparison, hUnionEstimateTwo, hScaledLargerRadiusBound, hℓ, hTransferTermNonneg, hDeltaZeroThetaLeTwentieth, hDeltaSmall2]

end ZetaTheory
